#!/usr/bin/env python3
"""Test which of prove.yml's jobs each mode and event runs, where they may trust
a cached verdict, which runs may cancel another's jobs, and that only a run with
Lean opens sh/release-proved.sh's gate."""

import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ".github/workflows/prove.yml"


def parsed(path):
    return json.loads(subprocess.check_output(["yq", "-o=json", ".", str(ROOT / path)], text=True))


PROVE = parsed(WORKFLOW)
JOBS = PROVE["jobs"]
ACTION = parsed(".github/actions/prove/action.yml")["runs"]["steps"]
TOKEN = re.compile(r"\s*('(?:[^']|'')*'|&&|\|\||[!=]=|[!(),]|[\w.-]+)")


def evaluate(expression, context):
    """A workflow expression's value, for the operators and functions these use."""
    expression = expression.strip().removeprefix("${{").removesuffix("}}").strip()
    tokens, end = [], 0
    while end < len(expression):
        match = TOKEN.match(expression, end)
        assert match, f"cannot read {expression[end:]!r}"
        tokens.append(match[1])
        end = match.end()
    python = {"&&": " and ", "||": " or ", "!": " not ", "==": "==", "!=": "!=", "(": "(", ")": ")", ",": ","}
    functions = {
        "cancelled": lambda: False,
        "fromJSON": json.loads,
        "contains": lambda items, item: item in items,
        "startsWith": str.startswith,
        "hashFiles": lambda path: context.get(f"hashFiles {path}", ""),
    }
    text = "".join(
        python.get(t) or (repr(t[1:-1]) if t[0] == "'" else t if t in functions else f"get({t!r})") for t in tokens
    )
    # `not` binds looser than `==` in Python, so only a negation of an operand is safe.
    assert not re.search(r"not get\('[^']*'\)[!=]=", text), text
    return eval(text, {"get": lambda name: context.get(name, ""), **functions})


def context(event, ref="refs/heads/main", jobs="", release=False, mode="", runner=""):
    selected = jobs.split()
    return {
        "github.event_name": event, "github.ref": ref, "github.ref_type": "branch",
        "github.repository": "kixel-ai/rind", "github.run_id": 1,
        "inputs.jobs": jobs, "inputs.mode": mode, "inputs.runner": runner,
        "needs.select.outputs.jobs": json.dumps(selected) if selected else "",
        "needs.select.outputs.release": str(release).lower() if event == "push" and not mode else "",
        "needs.spec-server-build.result": "success",
    }


def ran(ctx):
    return {job for job, spec in JOBS.items() if "if" not in spec or evaluate(spec["if"], ctx)}


def groups(ctx):
    """Each job's concurrency group, by job, for the jobs that have one."""
    render = lambda m: str(evaluate(m[0], ctx))
    return {j: re.sub(r"\$\{\{.*?\}\}", render, JOBS[j]["concurrency"]) for j in ran(ctx) if "concurrency" in JOBS[j]}


def step(steps, name):
    return next(s for s in steps if s.get("name") == name)


class Jobs(unittest.TestCase):
    # nightly.yml's and weekly.yml's calls, whose event is their own.
    night = context("schedule", mode="push")
    week = context("schedule", mode="full")
    # A call for a release candidate, on a branch.
    strict = context("push", "refs/heads/candidate", mode="strict")
    dispatch = context("workflow_dispatch")
    push = context("push")
    release = context("push", release=True)
    every = (night, week, strict, dispatch, push, release)

    def test_triggers(self):
        self.assertEqual(PROVE["on"].keys(), {"workflow_call", "workflow_dispatch", "push"})
        self.assertTrue(PROVE["on"]["workflow_call"]["inputs"]["mode"]["required"])

    def test_jobs(self):
        everything = JOBS.keys() - {"select"}
        cached = {j for j in JOBS if j.startswith("hol-light-")} | {"bytes", "keys", "cosim"}
        self.assertEqual(ran(self.night), cached | {"lean"})
        for ctx in (self.week, self.strict, self.dispatch):
            self.assertEqual(ran(ctx), everything)
        self.assertEqual(ran(self.push), cached | {"select"})
        self.assertEqual(ran(self.release), cached | {"select", "lean"})
        self.assertEqual(ran(context("workflow_dispatch", "refs/heads/x", "lean cosim")), {"select", "lean", "cosim"})

    def test_every_job_checks_out_the_callers_commit(self):
        for job, spec in JOBS.items():
            for s in spec["steps"]:
                if job != "select" and s.get("uses", "").startswith("actions/checkout@"):
                    self.assertEqual(s["with"]["ref"], "${{ inputs.ref }}", job)

    def test_only_ordinary_pushes_replace_each_other(self):
        later = {**self.push, "github.run_id": 2}
        self.assertEqual(groups(self.push), groups(later))
        self.assertEqual(groups(self.push).keys(), ran(self.push) - {"select"})
        self.assertEqual(len(set(groups(self.push).values())), len(groups(self.push)))
        unknown = {**self.push, "needs.select.outputs.release": ""}
        others = (self.night, self.week, self.strict, self.dispatch, self.release, unknown)
        for ctx in others:
            for other in (*others, self.push):
                self.assertFalse(set(groups(ctx).values()) & set(groups({**other, "github.run_id": 2}).values()))
        # A group with no `cancel-in-progress` replaces only a job still waiting.
        self.assertFalse([j for j, spec in JOBS.items() if not isinstance(spec.get("concurrency", ""), str)])

    def test_replaced_keys_check_nothing(self):
        hol = {j for j in JOBS if j.startswith("hol-light-")}
        self.assertEqual(ran({**self.push, "needs.keys.result": "failure"}) & hol, hol)
        self.assertEqual(ran({**self.push, "needs.keys.result": "cancelled"}) & hol, set())

    def test_keys_match_their_jobs_runners(self):
        # `admin/prove key` hashes the dev shell, which differs by architecture.
        hol = {j for j in JOBS if j.startswith("hol-light-")}
        fork = {**self.push, "github.repository": "o/r"}
        branch = context("workflow_dispatch", "refs/heads/x")
        for ctx, runner in [
            (self.push, ["self-hosted", "public-async-arm64"]), (self.week, ["self-hosted", "public-async-arm64"]),
            (branch, "ubuntu-24.04"), (fork, "ubuntu-24.04"), (self.strict, "ubuntu-24.04"),
            ({**self.strict, "inputs.runner": "async"}, ["self-hosted", "public-async-arm64"]),
            ({**self.week, "inputs.runner": "hosted"}, "ubuntu-24.04"),
        ]:
            for job in {"keys", "bytes"} | hol:
                self.assertEqual(evaluate(JOBS[job]["runs-on"], ctx), runner, job)

    def test_release_output(self):
        run = next(s for s in JOBS["select"]["steps"] if s.get("id") == "release")["run"]
        for commits, expected in [
            (["a"], "release=false\n"), (["a", "plz", "b"], "release=true\n"), (["a", "missing"], None), ([], None),
        ]:
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "gh").write_text(PULLS)
                (root / "gh").chmod(0o755)
                (root / "event").write_text(json.dumps({"commits": [{"id": c} for c in commits]}))
                env = {**os.environ, "PATH": f"{root}{os.pathsep}{os.environ['PATH']}", "GITHUB_REPOSITORY": "o/r",
                       "GITHUB_EVENT_PATH": str(root / "event"), "GITHUB_OUTPUT": str(root / "output")}
                # The shell GitHub runs a step's `run:` with.
                result = subprocess.run(["bash", "-e", "-c", run], env=env, capture_output=True, text=True)
                output = (root / "output").read_text() if (root / "output").exists() else ""
                self.assertEqual((result.returncode == 0, output), (expected is not None, expected or ""), result.stderr)

    def test_cached_verdicts(self):
        lookups = {
            "lean": step(JOBS["lean"]["steps"], "Key"), "cosim": step(JOBS["cosim"]["steps"], "Key"),
            "hol-light": step(JOBS["keys"]["steps"], "Keys"), "bytes": step(JOBS["bytes"]["steps"], "Restore bytes result"),
        }
        restore = {
            check: next(s for s in JOBS[job]["steps"] if s.get("uses") == "./.github/actions/prove")["with"]["restore"]
            for check, job in {"lean": "lean", "hol-light x86_64": "hol-light-x86_64"}.items()
        }
        statements = step(JOBS["bytes"]["steps"], "Restore the HOL Light statements")
        branch = context("workflow_dispatch", "refs/heads/x")
        for ctx, looks_up, restores in [
            (self.night, True, True), (self.push, True, True), (self.release, True, True), (self.strict, True, False),
            (self.week, False, False), (self.dispatch, False, False), (branch, False, False),
        ]:
            for check, lookup in lookups.items():
                self.assertEqual(bool(evaluate(lookup["if"], {**ctx, "steps.key.outputs.key": "k"})), looks_up, (check, ctx))
            # A branch's dispatch may reuse main's statements, whose keys pin their inputs.
            self.assertEqual(bool(evaluate(statements["if"], ctx)), restores or ctx is branch, ctx)
            for check, expression in restore.items():
                inputs = {**ctx, "inputs.check": check, "inputs.key": "key" if looks_up else "",
                          "inputs.restore": str(bool(evaluate(expression, ctx))).lower()}
                self.assertEqual(bool(evaluate(step(ACTION, "Look up")["if"], inputs)), looks_up, ctx)
                inputs |= {"steps.cache.outcome": "success" if looks_up else "skipped"}
                self.assertEqual(bool(evaluate(step(ACTION, "Prefix")["if"], inputs)), restores, (check, ctx))
                # A verdict for exactly this key is the only thing that skips the check.
                self.assertTrue(evaluate(step(ACTION, "Check")["if"], inputs))
                self.assertFalse(evaluate(step(ACTION, "Check")["if"], {**inputs, "steps.cache.outputs.cache-hit": "true"}))
        lookup = step(ACTION, "Look up")["with"]
        self.assertEqual((lookup["key"], lookup.get("restore-keys")), ("${{ inputs.key }}", None))

    def test_main_uploads_every_lean_summary(self):
        steps = JOBS["lean"]["steps"]
        names = [s.get("name") or s.get("uses", "").split("@")[0] for s in steps]
        clear, check, upload = map(names.index, (
            "Clear the previous Lean summary", "./.github/actions/prove", "actions/upload-artifact"))
        self.assertTrue(clear < check < upload)
        condition, inputs = steps[upload]["if"], steps[upload]["with"]
        # Without a status function, a replay that found a different verdict would skip it.
        self.assertIn("!cancelled()", condition)
        self.assertEqual(inputs["name"], "lean-proofs")
        written = f"hashFiles {inputs['path']}"
        for ctx in self.every:
            main = ctx["github.ref"] == "refs/heads/main"
            self.assertEqual(bool(evaluate(condition, {**ctx, written: "a"})), main)
            self.assertFalse(evaluate(condition, ctx))

    def test_only_main_saves(self):
        save = step(JOBS["bytes"]["steps"], "Save bytes result")["if"]
        for ctx in self.every:
            main = ctx["github.ref"] == "refs/heads/main"
            self.assertEqual(bool(evaluate(save, {**ctx, "steps.key.outputs.key": "k"})), main)
            self.assertEqual(bool(evaluate(step(ACTION, "Passed")["if"], ctx)), main)


# A commit's pull requests, for `select`'s step: `plz` landed a release PR, and
# `missing` answers with an error.
PULLS = r"""#!/usr/bin/env bash
case $2 in
*/missing/*) exit 1 ;;
*/plz/*) echo release-plz-1 ;;
*) echo quest/other ;;
esac
"""

GH = r"""#!/usr/bin/env bash
filter=${*: -1}
case $2 in
*/pulls) echo '[{"head":{"ref":"release-plz-1"}}]' ;;
*/runs/*) echo "$FAKE_JOBS" ;;
*/workflows/prove.yml/runs?*) echo '{"workflow_runs":[{"id":1,"event":"push","status":"completed","conclusion":"success","html_url":"run"}]}' ;;
esac | jq -r "$filter"
"""


class Gate(unittest.TestCase):
    def passes(self, *names):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "bin").mkdir()
            (root / "bin/gh").write_text(GH)
            (root / "bin/gh").chmod(0o755)
            (root / ".github/workflows").mkdir(parents=True)
            (root / WORKFLOW).write_text((ROOT / WORKFLOW).read_text())
            env = {**os.environ, "PATH": f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}", "GH_TOKEN": "x", "GH_REPO": "o/r",
                   "FAKE_JOBS": json.dumps({"jobs": [{"name": n, "conclusion": "success"} for n in names]})}
            for args in (["init", "-q"], ["add", "."], ["commit", "-qm", "release"]):
                subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false",
                                *args], cwd=root, check=True)
            result = subprocess.run(["bash", ROOT / "sh/release-proved.sh"], cwd=root, env=env, capture_output=True, text=True)
            self.assertIn("passed" if result.returncode == 0 else "did not pass with lean", result.stderr)
            return result.returncode == 0

    def test_only_a_run_with_lean_counts(self):
        self.assertFalse(self.passes("bytes", "cosim"))
        self.assertTrue(self.passes("bytes", "lean"))


if __name__ == "__main__":
    unittest.main()
