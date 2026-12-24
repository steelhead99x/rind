#!/usr/bin/env python3
"""Test that nightly.yml and weekly.yml run every suite they should with the
permissions it needs, which verdicts a batch records, the version preview, and
where the fuzzers find their last corpus."""

import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

from test_prove_nightly import ROOT, evaluate, parsed

NIGHTLY, WEEKLY = (parsed(f".github/workflows/{name}.yml") for name in ("nightly", "weekly"))
LOCAL = "./.github/workflows/"
# The jobs that call a suite, by ID, which is also the suite's file name.
GATING = {id for id, job in NIGHTLY["jobs"].items() if job.get("uses", "").startswith(LOCAL)} - {"coverage"}
# Quest's own, from scripts/nightly/batch.ts.
MARKER = re.compile(
    r"(?:^| / )quest-v1 (schedule|callback) ([\w-]+) (root|[a-f0-9]{40})\.\.([a-f0-9]{40}) (green|red) (\d+)$"
)
BASE, HEAD = "a" * 40, "b" * 40


def suite(name):
    return parsed(f"{LOCAL[2:]}{name}.yml")


def run(args, stubs, env, cwd=ROOT):
    """Run a script with each stub first on PATH."""
    with tempfile.TemporaryDirectory() as directory:
        for name, text in stubs.items():
            path = Path(directory) / name
            path.write_text("#!/usr/bin/env bash\nset -euo pipefail\n" + text)
            path.chmod(0o755)
        env = {**os.environ, "PATH": f"{directory}{os.pathsep}{os.environ['PATH']}", **env}
        return subprocess.run([str(a) for a in args], cwd=cwd, env=env, capture_output=True, text=True)


class Callers(unittest.TestCase):
    def test_batch(self):
        listed = json.loads(re.search(r"'(\[\"build\".*\])'", NIGHTLY["jobs"]["batch"]["with"]["suites"])[1])
        self.assertEqual(listed, sorted(GATING))
        self.assertEqual(NIGHTLY["on"]["workflow_dispatch"]["inputs"]["suite"]["options"], ["all", *listed])
        for id in listed:
            job = NIGHTLY["jobs"][id]
            self.assertEqual((job["uses"], job["needs"]), (f"{LOCAL}{id}.yml", "batch"))
            self.assertEqual(job["with"]["ref"], "${{ needs.batch.outputs.head }}")
            for pending in listed:
                outputs = {"needs.batch.outputs.pending": json.dumps([pending])}
                self.assertEqual(evaluate(job["if"], outputs), pending == id)
        # A signal-only suite must neither record a verdict nor hold promotion.
        self.assertEqual(set(NIGHTLY["jobs"]["verdicts"]["needs"]), {"batch", *listed})
        self.assertEqual(NIGHTLY["jobs"]["checkpoint"]["needs"], "verdicts")
        self.assertEqual(NIGHTLY["jobs"]["promote"]["needs"], ["batch", "checkpoint"])
        batch, promote = (NIGHTLY["jobs"][id]["uses"].split("@") for id in ("batch", "promote"))
        self.assertEqual(batch[1], promote[1])

    def test_only_schedules_record_and_promote(self):
        done = {"needs.batch.result": "success", "needs.verdicts.result": "success",
                "needs.verdicts.outputs.markers": '["x"]'}
        for event in ("schedule", "workflow_dispatch"):
            for id in ("verdicts", "promote"):
                self.assertEqual(evaluate(NIGHTLY["jobs"][id]["if"], {**done, "github.event_name": event}), event == "schedule")

    def test_each_weekly_cron_starts_one_suite(self):
        jobs = WEEKLY["jobs"]
        started = [
            [id for id, job in jobs.items() if evaluate(job["if"], {"github.event.schedule": s["cron"]})]
            for s in WEEKLY["on"]["schedule"]
        ]
        self.assertEqual(sorted(started), [[id] for id in sorted(jobs)])
        self.assertEqual(WEEKLY["on"]["workflow_dispatch"]["inputs"]["suite"]["options"], sorted(jobs))
        for id, job in jobs.items():
            self.assertEqual(job["uses"], f"{LOCAL}{id}.yml")
            self.assertEqual([i for i, j in jobs.items() if evaluate(j["if"], {"inputs.suite": id})], [id])
        self.assertEqual((jobs["prove"]["with"]["mode"], NIGHTLY["jobs"]["prove"]["with"]["mode"]), ("full", "push"))

    def test_suites_run_only_when_called_or_dispatched(self):
        for name in GATING | {"coverage"} | WEEKLY["jobs"].keys():
            triggers = suite(name)["on"].keys()
            self.assertEqual(triggers - {"push"}, {"workflow_call", "workflow_dispatch"}, name)
            self.assertTrue("push" not in triggers or name == "prove", name)

    def test_callers_grant_what_each_suite_asks(self):
        # GitHub fails the whole run before it starts otherwise.
        levels = {None: 0, "none": 0, "read": 1, "write": 2}
        for caller in (NIGHTLY, WEEKLY):
            for id, job in caller["jobs"].items():
                if not job.get("uses", "").startswith(LOCAL):
                    continue
                granted, called = job.get("permissions", caller["permissions"]), suite(id)
                asked = {}
                for inner in called["jobs"].values():
                    for scope, level in inner.get("permissions", called["permissions"]).items():
                        asked[scope] = max(asked.get(scope), level, key=levels.get)
                self.assertEqual(granted, asked, id)

    def test_callers_never_share_a_suites_group(self):
        # A called workflow in its caller's group would cancel or wait on it.
        for name in (GATING | {"coverage"} | WEEKLY["jobs"].keys()) - {"prove"}:
            self.assertTrue(suite(name)["concurrency"]["group"].startswith(name + "-${{ github.workflow }}-"), name)


class Verdicts(unittest.TestCase):
    def markers(self, jobs, results, ranges=None):
        """The markers for jobs of (name, conclusion, failed step)."""
        listed = [
            {"name": name, "conclusion": conclusion, "completed_at": f"2026-01-01T00:00:0{i}Z",
             "steps": [{"name": "Set up job", "conclusion": "success"}]
             + ([{"name": failed, "conclusion": "failure"}] if failed else [])}
            for i, (name, conclusion, failed) in enumerate(jobs)
        ]
        ranges = ranges or {s: {"base": BASE, "head": HEAD} for s in results}
        needs = {"batch": {"result": "success", "outputs": {"ranges": json.dumps(ranges)}},
                 **{s: {"result": r, "outputs": {}} for s, r in results.items()}}
        result = run(
            ["sh/nightly-verdicts.sh"], {"gh": '[[ "$*" == *"/runs/7/attempts/2/jobs?"* ]]\njq -c "${*: -1}" <<<"$FAKE_JOBS"\n'},
            {"NEEDS": json.dumps(needs), "GH_TOKEN": "x", "GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "7",
             "GITHUB_RUN_ATTEMPT": "2", "FAKE_JOBS": json.dumps({"jobs": listed})},
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        markers = json.loads(result.stdout)
        self.assertTrue(all(MARKER.search(m) for m in markers), markers)
        return {m[2]: (m[3], m[4], m[5], int(m[6])) for m in map(MARKER.search, markers)}

    def test_verdicts(self):
        got = self.markers(
            [("build / linux", "success", None), ("build / mac", "success", None), ("build / select", "skipped", None),
             ("lints / clippy", "failure", "clippy"), ("lints / powerset", "failure", "Run ./.github/actions/nix"),
             ("kani / kani", "failure", "Dev shell"), ("check / Check", "cancelled", None),
             ("prove / lean", "failure", "Run ./.github/actions/prove"), ("prove-x / lean", "success", None),
             ("coverage / native", "failure", "Coverage")],
            {"build": "success", "lints": "failure", "kani": "failure", "check": "cancelled", "prove": "failure",
             "regenerate": "success", "sanitizers": "skipped"},
        )
        ms = 1767225600000
        self.assertEqual(got, {
            "build": (BASE, HEAD, "green", ms + 1000), "lints": (BASE, HEAD, "red", ms + 4000),
            # `regenerate` passed in an earlier attempt, which recorded it.
            "prove": (BASE, HEAD, "red", ms + 7000),
        })

    def test_first_batch(self):
        got = self.markers([("kani / kani", "success", None)], {"kani": "success"}, {"kani": {"base": "root", "head": HEAD}})
        self.assertEqual(got["kani"][:3], ("root", HEAD, "green"))
        self.assertEqual(self.markers([], {}, {}), {})

    def test_setup_steps(self):
        script = (ROOT / "sh/nightly-verdicts.sh").read_text()
        setup = re.compile(re.search(r"^setup='(.*)'$", script, re.M)[1])
        # The `run:` steps that test nothing. Any other failing turns its suite red.
        commands = {"Allow user namespaces", "Boot a simulator", "Dev shell", "Install cross", "Install musl-gcc",
                    "Install qemu-user's binfmt handlers", "Let i686 run natively", "Reject inherited mbx shim"}
        found = set()
        for name in GATING:
            for job in suite(name)["jobs"].values():
                for step in job["steps"]:
                    uses = step.get("uses", "")
                    # The name GitHub gives a step without one.
                    shown = step.get("name") or "Run " + (uses or step["run"].splitlines()[0])
                    if uses:
                        self.assertEqual(bool(setup.search(shown)), uses != "./.github/actions/prove", f"{name}: {shown}")
                    elif setup.search(shown):
                        found.add(shown)
        self.assertEqual(found, commands)


class Preview(unittest.TestCase):
    def test_preview(self):
        # Each crate's last tags and next version.
        crates = {"rind": (["0.9.0", "0.10.0"], "0.11.0"), "rind-a": (["1.4.0"], "1.5.0"), "rind-b": (["1.4.0"], "2.0.0"),
                  "rind-c": (["0.0.1"], "0.0.2"), "rind-new": ([], "0.1.0"), "rind-same": (["0.3.1"], "0.3.1")}
        packages = [{"name": n, "version": v, "publish": None} for n, (_, v) in crates.items()]
        packages.append({"name": "rind-tests", "version": "0.0.0", "publish": []})
        with tempfile.TemporaryDirectory() as directory:
            git = lambda *a: subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false",
                 "-c", "tag.gpgSign=false", *a], cwd=directory, check=True, capture_output=True, text=True).stdout.strip()
            git("init", "-q")
            (Path(directory) / "Cargo.toml").write_text("main")
            git("add", ".")
            git("commit", "-qm", "main")
            main = git("rev-parse", "HEAD")
            git("commit", "-qm", "later", "--allow-empty")
            for name, (tags, _) in crates.items():
                for tag in tags:
                    git("tag", f"{name}-v{tag}")
            stubs = {
                # Its output must not reach Quest, nor its edits this checkout.
                "release-plz": '[[ $(git rev-parse HEAD) == "$MAIN" ]]\necho noise\necho bumped >Cargo.toml\n',
                "cargo": '[[ $(<Cargo.toml) == bumped ]]\necho "$FAKE_METADATA"\n',
            }
            env = {"IN_RIND_DEV_SHELL": "1", "MAIN": main, "FAKE_METADATA": json.dumps({"packages": packages})}
            result = run([ROOT / "sh/release-preview.sh", main, BASE, "rind-v0.10.0 (#1)"], stubs, env, directory)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), [
                {"name": n, "version": v, "breaking": n in ("rind", "rind-b", "rind-c")} for n, (_, v) in crates.items()
            ])
            self.assertEqual(git("status", "--porcelain"), "")
            # Quest must see a failed dry run, not an empty preview.
            result = run([ROOT / "sh/release-preview.sh", main], {**stubs, "release-plz": "exit 1\n"}, env, directory)
            self.assertEqual((result.returncode, result.stdout), (1, ""))


class Corpus(unittest.TestCase):
    gh = r"""
case "$*" in
api\ repos/o/r\ *) body='{"id": 1}' ;;
*/workflows/weekly.yml/runs*) [[ -z "${FAIL:-}" ]]; body=$WEEKLY ;;
*/workflows/fuzz.yml/runs*) body=$FUZZ ;;
*/artifacts*) run=${2%/artifacts*}
    body=$(jq -n --argjson expired "$([[ ${run##*/} == 5 ]] && echo true || echo false)" \
        --argjson has "$([[ ${run##*/} == [1-5] ]] && echo true || echo false)" \
        '{artifacts: (if $has then [{expired: $expired}] else [] end)}') ;;
run\ download\ *) echo "$3" >"${*: -1}/corpus"; exit ;;
*) echo "unexpected $*" >&2; exit 96 ;;
esac
jq -r "${*: -1}" <<<"$body"
"""

    def restored(self, weekly, fuzz, **env):
        """The run whose corpus was restored, of runs (ID, day, event, repository)."""
        listed = lambda runs: json.dumps({"workflow_runs": [
            {"id": id, "created_at": f"2026-01-0{day}T00:00:00Z", "event": event, "head_repository": {"id": repo}}
            for id, day, event, repo in runs]})
        with tempfile.TemporaryDirectory() as directory:
            env = {"GITHUB_REPOSITORY": "o/r", "GH_TOKEN": "x", "WEEKLY": listed(weekly), "FUZZ": listed(fuzz), **env}
            result = run(["sh/fuzz-corpus.sh", "corpus-x", directory], {"gh": self.gh}, env)
            corpus = Path(directory) / "corpus"
            return result.returncode, corpus.read_text().strip() if corpus.exists() else None

    def test_newest_trusted_run(self):
        schedule = ("schedule", 1)
        # Run 9 ran another suite, 5's corpus expired, and 4 came from a fork.
        weekly = [(9, 9, *schedule), (5, 8, *schedule), (4, 7, "schedule", 2), (2, 5, *schedule)]
        self.assertEqual(self.restored(weekly, [(1, 4, *schedule)]), (0, "2"))
        self.assertEqual(self.restored(weekly, [(3, 6, "workflow_dispatch", 1), (1, 4, *schedule)]), (0, "3"))
        self.assertEqual(self.restored(weekly, [(3, 6, "push", 1)]), (0, "2"))
        self.assertEqual(self.restored([], []), (0, None))

    def test_unreadable_history_fails(self):
        status, corpus = self.restored([], [(1, 4, "schedule", 1)], FAIL="1")
        self.assertNotEqual(status, 0)
        self.assertIsNone(corpus)


if __name__ == "__main__":
    unittest.main()
