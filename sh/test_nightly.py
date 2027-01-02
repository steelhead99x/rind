#!/usr/bin/env python3
"""Test that nightly.yml and weekly.yml run every suite they should with the
permissions it needs, which verdicts a batch records, the version preview, and
where the fuzzers find their last corpus."""

import itertools
import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

try:
    from test_prove_nightly import ROOT, evaluate, parsed
except ModuleNotFoundError:
    from sh.test_prove_nightly import ROOT, evaluate, parsed

NIGHTLY, WEEKLY = (parsed(f".github/workflows/{name}.yml") for name in ("nightly", "weekly"))
LOCAL = "./.github/workflows/"
# The jobs that call a suite, by ID, which is also the suite's file name.
GATING = {id for id, job in NIGHTLY["jobs"].items() if job.get("uses", "").startswith(LOCAL)}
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
    def test_proof_trigger_ownership_is_single_and_explicit(self):
        prove = suite("prove")
        self.assertEqual(set(prove["on"]), {"workflow_call", "workflow_dispatch", "push"})
        # Every scheduled owner calls the same workflow exactly once, with its
        # own cache policy. Direct pushes remain the release-only owner.
        self.assertEqual(NIGHTLY["jobs"]["prove"]["uses"], f"{LOCAL}prove.yml")
        self.assertEqual(NIGHTLY["jobs"]["prove"]["with"]["mode"], "push")
        self.assertEqual(WEEKLY["jobs"]["prove"]["uses"], f"{LOCAL}prove.yml")
        self.assertEqual(WEEKLY["jobs"]["prove"]["with"]["mode"], "full")
        self.assertEqual(prove["on"]["push"]["branches"], ["main"])
        self.assertEqual(set(prove["on"]["workflow_dispatch"]["inputs"]), {"jobs", "all"})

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

    def test_the_two_schedules_split_every_leg(self):
        def legs(name, tier):
            """Each step a tier runs, by job and matrix row, but for those that only realize the dev shell."""
            # As called, where no `jobs` input has `select` narrow the run.
            ctx, found = {"inputs.tier": tier, "inputs.called": True, "needs.select.result": "skipped"}, set()
            value = lambda v: evaluate(v, ctx) if isinstance(v, str) and v.startswith("${{") else v
            for id, job in suite(name)["jobs"].items():
                if "if" in job and not evaluate(job["if"], {**ctx, **{f"needs.{n}.result": "success" for n in job.get("needs", []) if n != "select"}}):
                    continue
                matrix = {k: value(v) for k, v in job.get("strategy", {}).get("matrix", {}).items()}
                exclude = matrix.pop("exclude", [])
                include, axes = matrix.pop("include", []), {k: [value(v) for v in vs] for k, vs in matrix.items()}
                rows = [dict(zip(axes, row)) for row in itertools.product(*axes.values())] if axes or not include else []
                rows = [row for row in rows if not any(all(row[k] == v for k, v in out.items()) for out in exclude)]
                for extra in include:
                    # As GitHub does: it extends the rows whose axes it agrees with, or is a row itself.
                    same = [r for r in rows if axes and all(r[k] == extra.get(k, r[k]) for k in axes)]
                    for row in same:
                        row.update(extra)
                    rows += [] if same else [dict(extra)]
                for row in rows:
                    at = {**ctx, **{f"matrix.{k}": v for k, v in row.items()}}
                    ran = [s.get("name") for s in job["steps"] if "run" in s and not s["run"].startswith("sh/export-dev-shell.sh") and ("if" not in s or evaluate(s["if"], at))]
                    self.assertTrue(ran, (name, id, row))
                    found |= {(id, *sorted(map(str, row.values())), step) for step in ran}
            return found

        for name in ("build", "ctgrind", "sanitizers"):
            on = suite(name)["on"]
            for trigger in ("workflow_call", "workflow_dispatch"):
                self.assertEqual(on[trigger]["inputs"]["tier"]["default"], "full", name)
            nightly_tier = NIGHTLY["jobs"][name]["with"]["tier"]
            self.assertEqual(evaluate(nightly_tier, {"github.event_name": "schedule"}), "nightly")
            self.assertEqual(evaluate(nightly_tier, {"github.event_name": "workflow_dispatch"}), "full")
            self.assertEqual(WEEKLY["jobs"][name]["with"]["tier"], "weekly")
            full, nightly, weekly = (legs(name, tier) for tier in ("full", "nightly", "weekly"))
            self.assertEqual(nightly | weekly, full, name)
            self.assertEqual(nightly & weekly, set(), name)
            if name == "build":
                self.assertEqual({leg[-1] for leg in weekly if leg[0] == "i686-windows"},
                                 {"Run tests (debug)", "Run doc tests (debug)", "Run tests (release)"})
                for runner in ("windows-latest", "windows-11-arm", "macos-latest"):
                    self.assertTrue(any(runner in leg for leg in nightly), runner)
            if name == "ctgrind":
                self.assertEqual(nightly, {
                    ("build", "ubuntu-latest", "ctgrind tests"), ("build", "ubuntu-24.04-arm", "ctgrind tests"),
                    ("binsec", "x86_64", "ct-binsec"), ("binsec", "aarch64", "ct-binsec"),
                })

    def test_a_dispatch_names_any_tiers_jobs(self):
        # `jobs` picks a job, and its rows, whatever the tier.
        jobs = suite("ctgrind")["jobs"]
        for tier in ("full", "nightly", "weekly"):
            ctx = {"inputs.tier": tier, "needs.select.result": "success", "needs.select.outputs.jobs": '["build", "binsec", "armv6"]'}
            self.assertEqual({id for id, job in jobs.items() if id != "select" and evaluate(job["if"], ctx)}, {"build", "binsec", "armv6"})
            for excluded in ({}, {"binsec": [{"backend": "x86_64"}]}):
                rows = evaluate(jobs["binsec"]["strategy"]["matrix"]["exclude"], {**ctx, "needs.select.outputs.exclude": json.dumps(excluded)})
                self.assertEqual(rows, excluded.get("binsec", []))

    def test_every_job_checks_out_the_callers_commit(self):
        for id, job in suite("ctgrind")["jobs"].items():
            for s in job["steps"]:
                if id != "select" and s.get("uses", "").startswith("actions/checkout@"):
                    self.assertEqual(s["with"].get("ref"), "${{ inputs.ref }}", id)

    def test_check_duplicates(self):
        # Keep each skipped PR command in the corresponding unscoped task.
        check = next(s["run"] for s in suite("check")["jobs"]["check"]["steps"] if s.get("name") == "Check")
        covered = {"wasm-fixture": "wasm", "drop-listings": "drop-listings-full"}
        self.assertEqual(set(re.findall(r"--skip ([\w-]+)", check)), covered.keys() | {"prove-bytes"})
        # prove.yml, which the nightly run also calls, runs that one.
        self.assertIn("prove", NIGHTLY["jobs"])
        self.assertTrue(any("admin/prove bytes" in s.get("run", "") for s in suite("prove")["jobs"]["bytes"]["steps"]))

        def commands(name):
            script = """
                set -eu
                run() { printf '%q ' "$@"; echo; }
                link_target() { :; }
                sh/crates.sh() { echo '-p adapter'; }
                source "sh/tasks/$1.sh"
                task "$2" "$1"
            """
            mode = "task" if name == "wasm-fixture" else "check"
            return subprocess.check_output(["bash", "-c", script, "bash", name, mode], cwd=ROOT, text=True).splitlines()

        for short, full in covered.items():
            subset = commands(short)
            self.assertTrue(subset)
            self.assertEqual(subset, commands(full)[:len(subset)])

    def test_check_cache_report(self):
        report = next(s["run"] for s in suite("check")["jobs"]["check"]["steps"] if s.get("name") == "Cache report")
        with tempfile.TemporaryDirectory() as directory:
            summary = Path(directory) / "summary"
            env = {"RUNNER_TEMP": directory, "GITHUB_STEP_SUMMARY": str(summary)}
            (Path(directory) / "nix.log").touch()
            (Path(directory) / "quest.log").write_text(
                "rs | mbx[cache]: object cache: 7 hits, 12 misses, 125 not looked up; 0 B downloaded\n"
                "cross | mbx[cache]: object cache: 0 hits, 11 misses, 405 not looked up, 144 bypassed; 0 B downloaded\n"
                "wasm | mbx[cache]: 1 hits, 2 misses, 130 prefetched, 3 bypassed; 0 B downloaded\n"
                "quest: cached (hit) format\nquest: ran rs:rind (1.0s)\n"
            )
            result = run(["bash", "-ec", report], {"mbx": "exit 1"}, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("| mbx (3 logged sessions) | 8 compilations hit | 25 missed, 530 unconsulted, 147 bypassed |", summary.read_text())
            self.assertIn("| quest task cache | 1 units hit | 1 units ran |", summary.read_text())

    def test_suites_run_only_when_called_or_dispatched(self):
        for name in GATING | WEEKLY["jobs"].keys():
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
        for name in (GATING | WEEKLY["jobs"].keys()) - {"prove"}:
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
             ("extra / linux", "failure", "Dev shell"), ("check / Check", "cancelled", None),
             ("prove / lean", "failure", "Run ./.github/actions/prove"), ("prove-x / lean", "success", None),
             ("unlisted / linux", "failure", "Test")],
            {"build": "success", "lints": "failure", "extra": "failure", "check": "cancelled", "prove": "failure",
             "regenerate": "success", "sanitizers": "skipped"},
        )
        ms = 1767225600000
        self.assertEqual(got, {
            "build": (BASE, HEAD, "green", ms + 1000), "lints": (BASE, HEAD, "red", ms + 4000),
            # `regenerate` passed in an earlier attempt, which recorded it.
            "prove": (BASE, HEAD, "red", ms + 7000),
        })

    def test_check_setup_is_inconclusive(self):
        # The jobs API reports the composite step, not the steps inside it.
        failed = {"check": "failure"}
        self.assertEqual(self.markers([("check / Check", "failure", "Run ./.github/actions/slot-mbx")], failed), {})
        self.assertEqual(self.markers([("check / Check", "failure", "Check")], failed)["check"][2], "red")

    def test_a_proof_out_of_time_is_inconclusive(self):
        failed = {"prove": "failure"}
        self.assertEqual(self.markers([("prove / lean", "failure", "Out of time")], failed), {})
        # Unless a proof did fail.
        other = [("prove / lean", "failure", "Out of time"), ("prove / cosim", "failure", "Cosimulate")]
        self.assertEqual(self.markers(other, failed)["prove"][2], "red")

    def test_first_batch(self):
        got = self.markers([("extra / linux", "success", None)], {"extra": "success"}, {"extra": {"base": "root", "head": HEAD}})
        self.assertEqual(got["extra"][:3], ("root", HEAD, "green"))
        self.assertEqual(self.markers([], {}, {}), {})

    def test_setup_steps(self):
        script = (ROOT / "sh/nightly-verdicts.sh").read_text()
        setup = re.compile(re.search(r"^setup='(.*)'$", script, re.M)[1])
        # The `run:` steps that test nothing. Any other failing turns its suite red.
        commands = {"Boot a simulator", "Dev shell", "Install bubblewrap", "Install musl-gcc",
                    "Install the armhf linker and runtime",
                    "Install the armhf toolchain", "Let i686 run natively", "Out of time", "Restore the Lake artifact cache"}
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
        '{artifacts: (if $has then [{name: "corpus-x", expired: $expired}] else [] end)}') ;;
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
            result = run(["sh/fuzz-corpus.sh", "corpus", directory, "x"], {"gh": self.gh}, env)
            corpus = Path(directory) / "x/corpus"
            return result.returncode, corpus.read_text().strip() if corpus.exists() else None

    def test_newest_trusted_run(self):
        schedule = ("schedule", 1)
        # Run 9 ran another suite, 5's corpus expired, and 4 came from a fork.
        weekly = [(9, 9, *schedule), (5, 8, *schedule), (4, 7, "schedule", 2), (2, 5, *schedule)]
        self.assertEqual(self.restored(weekly, [(1, 4, *schedule)]), (0, "2"))
        self.assertEqual(self.restored(weekly, [(3, 6, "workflow_dispatch", 1), (1, 4, *schedule)]), (0, "3"))
        self.assertEqual(self.restored(weekly, [(3, 6, "push", 1)]), (0, "2"))
        self.assertEqual(self.restored([], []), (0, None))

    def test_filtered_portable_batches_and_old_corpora(self):
        gh = r"""
case "$*" in
api\ repos/o/r\ *) echo 1 ;;
*/workflows/weekly.yml/runs*) jq -nc 'range(1;4) | {id: ., created_at: .}' ;;
*/workflows/fuzz.yml/runs*) ;;
*/runs/3/artifacts*) echo fuzz-portable-corpus-batch ;;
*/runs/2/artifacts*) echo fuzz-portable-corpus-batch ;;
*/runs/1/artifacts*) printf 'fuzz-portable-corpus-%s\n' sha2 xwing sign ;;
run\ download\ *)
    dir=${*: -1}
    case "$3" in
    3) mkdir -p "$dir/kx"; echo new >"$dir/kx/input" ;;
    2) mkdir -p "$dir/kx" "$dir/keys"; echo old >"$dir/kx/input"; echo saved >"$dir/keys/input" ;;
    1) mkdir -p "$dir"; echo "$7" >"$dir/input" ;;
    esac ;;
*) exit 96 ;;
esac
"""
        with tempfile.TemporaryDirectory() as directory:
            result = run(["sh/fuzz-corpus.sh", "fuzz-portable-corpus", directory, "keys", "kx", "symmetric_kdf"],
                         {"gh": gh}, {"GITHUB_REPOSITORY": "o/r"})
            self.assertEqual(result.returncode, 0, result.stderr)
            root = Path(directory)
            self.assertEqual({str(p.relative_to(root)): p.read_bytes() for p in root.rglob("*") if p.is_file()}, {
                "kx/input": b"new\n", "keys/input": b"saved\n",
                "symmetric_kdf/sha2-input": b"\x00fuzz-portable-corpus-sha2\n",
                "symmetric_kdf/xwing-input": b"\x0bfuzz-portable-corpus-xwing\n",
            })

    def test_portable_replay_and_mutation(self):
        targets = ["keys", "verify", "sign", "hpke", "oaep", "kem", "kx", "rustls", "dimpl", "str0m",
                   "aws_lc_rs", "jsonwebtoken", "object_store", "rcgen", "ring", "symmetric_kdf"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            binaries = root / "inputs/fuzz-targets-portable"
            binaries.mkdir(parents=True)
            for target in targets:
                (root / "inputs" / f"fuzz-corpus-{target}").mkdir()
                (root / "fuzz/corpus-portable" / target).mkdir(parents=True)
                binary = binaries / target
                binary.write_text("""#!/usr/bin/env bash
echo "${0##*/} $1 ${*: -2}" >>calls
[[ ${0##*/} != hpke ]]
""")
            # One failure must fail the batch without skipping later targets.
            result = run([ROOT / "sh/fuzz-batch.sh", "portable", *targets], {}, {}, directory)
            self.assertEqual(result.returncode, 1, result.stderr)
            calls = (root / "calls").read_text().splitlines()
            self.assertEqual([c for c in calls if "-runs=0" in c], [
                f"{t} -runs=0 fuzz/corpus-portable/{t} inputs/fuzz-corpus-{t}" for t in targets])
            arithmetic = ["verify", "sign", "kem", "kx", "symmetric_kdf"]
            self.assertEqual([c for c in calls if "-max_total_time" in c], [
                f"{t} -max_total_time=180 fuzz/corpus-portable/{t} inputs/fuzz-corpus-{t}" for t in arithmetic])
            self.assertEqual([c for c in calls if "-merge=1" in c], [
                f"{t} -merge=1 minimized fuzz/corpus-portable/{t}" for t in arithmetic])

    def test_portable_limb32_replay_uses_dedicated_artifact(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            binaries = root / "inputs/fuzz-targets-portable-limb32"
            binaries.mkdir(parents=True)
            (root / "inputs/fuzz-corpus-kx").mkdir()
            (root / "fuzz/corpus-portable/kx").mkdir(parents=True)
            binary = binaries / "kx"
            binary.write_text("#!/usr/bin/env bash\nprintf '%s %s\\n' \"$0\" \"$*\" >>calls\n")
            binary.chmod(0o755)

            result = run([ROOT / "sh/fuzz-batch.sh", "portable-limb32", "kx"], {}, {}, directory)
            self.assertEqual(result.returncode, 0, result.stderr)
            calls = (root / "calls").read_text().splitlines()
            self.assertEqual(len(calls), 1)
            call = calls[0]
            self.assertIn("inputs/fuzz-targets-portable-limb32/kx", call)
            self.assertIn("-runs=0", call)
            self.assertIn("fuzz/corpus-portable/kx", call)
            self.assertIn("inputs/fuzz-corpus-kx", call)
            self.assertNotIn("-max_total_time=180", call)
    def test_unreadable_history_fails(self):
        status, corpus = self.restored([], [(1, 4, "schedule", 1)], FAIL="1")
        self.assertNotEqual(status, 0)
        self.assertIsNone(corpus)


class FuzzWorkflow(unittest.TestCase):
    def test_portable_limb32_build_and_replay_are_wired(self):
        workflow = suite("fuzz")
        rows = workflow["jobs"]["build"]["strategy"]["matrix"]["include"]
        limb32 = next(row for row in rows if row["arch"] == "portable-limb32")
        self.assertEqual(limb32["target"], "x86_64-unknown-linux-gnu")
        build = next(step for step in workflow["jobs"]["build"]["steps"] if step.get("name") == "Build fuzz targets")
        self.assertIn("rind_limb=\\\"32\\\"", build["run"])
        self.assertIn("fuzz-targets-${{ matrix.arch }}", workflow["jobs"]["build"]["steps"][-1]["with"]["name"])
        replay = workflow["jobs"]["fuzz-portable-limb32"]
        self.assertIn("fuzz-targets-portable-limb32", replay["steps"][1]["with"]["pattern"])
        self.assertIn("fuzz-batch.sh portable-limb32", replay["steps"][3]["run"])


if __name__ == "__main__":
    unittest.main()
