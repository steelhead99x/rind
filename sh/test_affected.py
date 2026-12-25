#!/usr/bin/env python3
"""Test sh/affected.py's selections, and hold each workflow's push `paths:`,
which YAML cannot import, to quest.toml's map."""

import json
import re
import subprocess
import unittest
from pathlib import Path

from affected import glob, load, matcher, selector

MANIFEST = load()
TASKS = MANIFEST["tests"]

# The admin files only one of prove.yml's push paths and the tasks that check
# the proofs offline names. Anything else belongs in both.
PROVE_ONLY = matcher([
    # Tests and fixtures only a full proof run executes.
    "admin/test-*", "admin/spec-tests/list-core-models.lean",
])
TASKS_ONLY = matcher([
    # The offline checks' own tests and tools.
    "admin/*-test", "admin/audit-scope", "admin/bench-report",
    # What the maintainer compares each foundation with, which no proof reads.
    "admin/foundation-sources.toml", "admin/foundation_sources.py",
    # nanoda.yml's kernel, which no push runs.
    "admin/external-kernels",
    # Importers of code whose output prove.yml checks instead.
    "admin/import-aws-lc", "admin/import-boringssl", "admin/import-openssl", "admin/import-sail",
    # Manifests and ignore rules the ledger only lists.
    "admin/**/Cargo.toml", "admin/**/.gitignore",
])


def output(*command):
    return subprocess.check_output(command, text=True, encoding="utf-8")


def push_paths(workflow):
    return json.loads(output("yq", "-o=json", ".on.push.paths", str(workflow)))


def workflow_paths(name):
    return push_paths(f".github/workflows/{name}.yml")


def filtered(patterns, path):
    """GitHub's filter: the last pattern to match decides."""
    hit = False
    for pattern in patterns:
        if re.fullmatch(glob(pattern.removeprefix("!")), path, re.S):
            hit = not pattern.startswith("!")
    return hit


class Selection(unittest.TestCase):
    def check(self, name, reached, missed):
        reaches = selector(MANIFEST, name)
        for path in reached:
            self.assertTrue(reaches(path), f"{path} does not reach {name}")
        for path in missed:
            self.assertFalse(reaches(path), f"{path} reaches {name}")

    def test_patterns(self):
        for pattern, reached, missed in [
            ("a/", ["a/b", "a/b/c"], ["ab", "b/a/c"]),
            ("a*/**", ["ab/c", "ab/c/d"], ["b/a/c"]),
            ("a/*.rs", ["a/b.rs"], ["a/b/c.rs", "a/b_rs"]),
            ("a/**/*.rs", ["a/b.rs", "a/b/c/d.rs"], ["a/b.r"]),
            ("**/a", ["a", "b/c/a", "b/a/c"], ["ba"]),
            ("a?", ["ab"], ["a", "a/"]),
        ]:
            for path in reached + missed:
                self.assertEqual(matcher([pattern])(path), path in reached, (pattern, path))

    def test_ledger(self):
        # Every hand-model quote input, but not ordinary documentation.
        self.check("ledger", [
            "rind/src/high/digest.rs", "proofs/Rind/X86_64/Digest.lean", "proofs/ledger/x86_64.md",
            "proofs/docs/ledger.md", "admin/check-hand-model-quotes", "admin/check-quote.sh",
        ], ["docs/architecture.md", "rind-tests/tests/api.rs"])

    def test_self_tests(self):
        # A diff reaching none of what a self-test reads skips it, and one
        # reaching what it reads beside its script does not.
        proof, rust = "proofs/Rind/X86_64/Digest.lean", "rind/src/low/x86_64/mont_exp.rs"
        self.check("bench", ["quest/README.md", proof], [])
        self.check("bench-test", [
            "quest/m3/README.md", "benchmarks/verified.toml", "proofs/Rind/X86_64/Axioms.lean",
            "proofs/Rind/Aarch64/Generated/S2nBignum.lean", rust, ".github/workflows/bench.yml",
        ], ["quest/README.md", proof])
        self.check("ledger-test", [proof, rust, "admin/lean_source.py"], ["quest/README.md", "admin/memory-budget"])
        self.check("prove-test", ["admin/memory-budget", "sh/prove.sh", "proofs/hol-light/objects.txt"], [proof, rust])

    def test_drop_listings(self):
        # What decides the release drop code, or the proofs' copy of it, but not the theorems on it.
        self.check("drop-listings", [
            "rind/src/high/aead.rs", "Cargo.lock", "flake.lock", "admin/drop-glue.rs", "admin/drop-listings",
            "proofs/Rind/Drop/Aarch64Listing.lean", "proofs/verified-garbage/RindIsa/Drop.lean",
        ], ["rind-tests/tests/zeroing.rs", "proofs/Rind/Drop/Aarch64Code.lean", "docs/architecture.md"])

    def test_esp32s3_poly1305(self):
        # A toolchain or dependency bump waits for the weekly workflow.
        self.check("esp32s3-poly1305", [
            "rind/src/low/generic/poly1305_32.rs", "rind/src/low/generic/mul16.rs", "rind/src/low/vartime_planted.rs",
            "rind/build.rs", "rind/Cargo.toml", "admin/esp32s3-poly1305",
        ], ["Cargo.lock", "flake.nix", "flake.lock"])

    def test_structure_source(self):
        # Every source file the passes read, in any layer or none, and their script.
        self.check("structure-source", [
            "rind/src/lib.rs", "rind/src/low/x86_64/cpu.rs", "rind/src/high/hash.rs", "admin/structure",
        ], ["rind-tests/tests/api.rs", "docs/architecture.md"])

    def test_local(self):
        self.check("rs", [
            "rind/src/lib.rs", "thirdparty/vectors/README.md", "clippy.toml", ".rustfmt.toml", "flake.lock",
            "admin/wrapper-abi/src/main.rs",
        ], ["admin/prove", "docs/platforms.md", "proofs/README.md"])
        # Outside every member, but not every crate's.
        self.check("workspace", ["Cargo.lock", "flake.nix"], ["admin/wrapper-abi/src/main.rs", "README.md"])
        self.check("all", ["sh/affected.py", "sh/dispatch.sh", "justfile"], ["quest.toml", "sh/pins.sh"])
        for name in ("quest", "shell"):
            self.check(name, ["quest.toml"], [])

    def test_exclude(self):
        manifest = {"tests": {"a": {"paths": ["a/"], "exclude": ["a/*.md"]}}}
        self.assertEqual([selector(manifest, "a")(path) for path in ("a/b", "a/b.md")], [True, False])

    def test_unknown(self):
        with self.assertRaises(SystemExit):
            selector(MANIFEST, "nothing")


class Agreement(unittest.TestCase):
    def test_rust_tasks(self):
        # rs-extended is the rest of rs, for the same crates.
        for key in ("paths", "unit_inputs"):
            self.assertEqual(TASKS["rs"][key], TASKS["rs-extended"][key])

    def test_every_filter_is_checked(self):
        named = {path.stem for path in Path(".github/workflows").glob("*.yml") if push_paths(path)}
        self.assertEqual(named, {"site-deploy", "nix-cache", "release", "prove"},
                         "compare a new push filter with quest.toml here")

    def test_site(self):
        # The deploy's push filter names only the prose the site quotes, and its schedule picks up the other inputs.
        lines = Path("site/inputs.txt").read_text(encoding="utf-8").splitlines()
        listed = {line for line in lines if line and not line.startswith("#")}
        self.assertEqual(set(TASKS["site"]["paths"]), listed | {
            "site/", "sh/site.sh", "flake.nix", "flake.lock", ".github/actions/nix/"})
        prose = {"README.md", "docs/migrating/guide.md"}
        self.assertLessEqual(prose, listed)
        self.assertEqual(set(workflow_paths("site-deploy")), prose | {
            "site/**", ".github/workflows/site-deploy.yml"})

    def test_nix_cache(self):
        # What the shells it publishes evaluate from, and what names them.
        self.assertEqual(set(workflow_paths("nix-cache")), set(MANIFEST["repo"]["shell"]) | {
            "flake.nix", "flake.lock", "quest.toml", "proofs/lean-toolchain",
            ".github/workflows/nix-cache.yml", ".github/actions/nix/**"})

    def test_release(self):
        packages = json.loads(output("cargo", "metadata", "--format-version", "1", "--no-deps", "--locked"))["packages"]
        manifests = [Path(p["manifest_path"]).relative_to(Path.cwd()).as_posix() for p in packages if p["publish"] != []]
        self.assertTrue(manifests)
        for manifest in manifests:
            self.assertTrue(filtered(workflow_paths("release"), manifest), f"release.yml ignores {manifest}")

    def test_prove(self):
        paths = workflow_paths("prove")
        tasks = [selector(MANIFEST, name) for name in ("bench", "bench-test", "ledger", "ledger-test", "prove-test", "drops")]
        files = output("git", "ls-files", "--cached", "--others", "--exclude-standard", "admin").splitlines()
        self.assertTrue(files)
        for path in files:
            pushed, tested = filtered(paths, path), any(reaches(path) for reaches in tasks)
            if pushed and not tested:
                self.assertTrue(PROVE_ONLY(path), f"prove.yml's paths name {path}, but quest.toml's proof tasks do not")
            if tested and not pushed:
                self.assertTrue(TASKS_ONLY(path), f"quest.toml's proof tasks name {path}, but prove.yml's paths do not")


if __name__ == "__main__":
    unittest.main()
