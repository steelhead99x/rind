"""`admin/prove hol-light`: rind's own HOL Light proofs and its s2n-bignum fork proofs."""

from __future__ import annotations

import os
import re
import shutil
import sys
from pathlib import Path

from prove_lib import hol, hol_batch, host
from prove_lib.hol import BASE, FORK, Catalog
from prove_lib.host import OUT, ROOT, Failed, capture, python, run, say, status_of
from prove_lib.keys import Job

DIR = OUT / "hol-light"
PASSED = OUT / "keys"

INPUTS = ("admin/prove-fork-dependents", "admin/hol-axioms", "admin/hol-axioms.ml", "admin/hol-axioms-x86.ml",
          "admin/s2n_fork.py", "admin/verified.py")


def job(arch, catalog):
    """What the key of each of the target's units covers beside its own files."""
    return Job(f"hol-light-{arch}", "hol_light", INPUTS, "\n".join([BASE[arch], *catalog.lines, ""]))


def main(options):
    """Check each target's proofs, as s2n-bignum's `tools/proof_batch` checks its
    own.

    A unit, a proof file no other proof file loads, with every proof file it
    loads, compiles into a plugin on top of the target's base file, which loads
    once in a worker that forks a child for each unit, which fails on an error or
    an axiom beyond HOL Light's. The child runs in a directory holding only the
    files its proofs declare they read, as `Target.sandbox` describes, so the
    unit's key, which hashes them, is complete. Units start in `objects.txt`'s
    order, which lists the slowest first, after the upstream ones. For each unit
    that passes, the run writes its key to `.tmp/prove/keys/hol-light-<arch>.d/`,
    and `--fast` skips a unit whose file there holds its current key, as the
    prove workflow restores them from main's last pass. The fork's own proofs are
    one more unit, `s2n-bignum`. Given proofs, it checks only the units holding
    them and writes no target key.
    """
    host.hold("hol-light")
    host.hold("scratch")
    host.fresh(DIR)
    hol.generated(DIR)
    targets = [Target(arch, options) for arch in ([options.arch] if options.arch else hol.ARCHES)]
    for target in targets:
        target.prepare()
    host.release("scratch")
    for target in targets:
        target.plan()
        if not options.key_only:
            target.check()
    if options.key_only:
        return
    host.release("hol-light")


class Target:
    """One architecture's proofs."""

    def __init__(self, arch, options):
        self.arch, self.options = arch, options
        self.catalog = Catalog(arch)
        self.generated = DIR / "generated" / arch
        self.objects = DIR / arch
        self.keys = {}
        self.job = job(arch, self.catalog)
        statements = Path(f"proofs/hol-light/{arch}/statements.json")
        # What a unit that emits statements is compared with.
        self.snapshot = [str(statements), "admin/hol-axioms"] if statements.is_file() else []

    def prepare(self):
        self.generated.mkdir()
        run(["admin/hol-axioms", "rind-program", DIR / "generated", self.arch])
        self.stems = [proof.stem for proof in self.catalog.proofs]
        self.catalog.write_objects(self.objects)

    def plan(self):
        """Split the proofs into units, and give each its directory and key."""
        self.batch("plan", self.stems)
        lines = [line.split() for line in (DIR / f"{self.arch}-units.txt").read_text().splitlines()]
        self.units = {unit: [unit, *others] for unit, *others in lines}
        self.emitting = {unit for unit, members in self.units.items()
                         if any((self.generated / f"{name}.ml").is_file() for name in members)}
        for unit, members in self.units.items():
            program, directory = DIR / f"{self.arch}-units/{unit}.ml", DIR / f"{self.arch}-run/{unit}"
            self.sandbox(directory, members)
            inputs = self.snapshot if unit in self.emitting else []
            self.keys[unit] = self.job.key(f"hol-light-{self.arch}-{unit}", [program, directory, *inputs])
        self.keys["s2n-bignum"] = self.job.key(f"hol-light-{self.arch}-s2n-bignum")
        known = {name for members in self.units.values() for name in members}
        for name in self.options.proofs:
            if name not in known:
                raise Failed(f"no {self.arch} proof {name} in objects.txt", 2)
        if not self.options.proofs:
            self.job.save([DIR / f"{self.arch}-units", self.objects, self.generated, *self.snapshot], self.options)

    def sandbox(self, directory, members):
        """Make `directory/<arch>` hold the files `prepare` wrote that the proofs
        `members` read, and nothing else, for a unit's child to run in: a `proof`
        line's file, and each file a `reads` line for the proof names. A proof that reads
        a file it does not declare fails, so a unit's key, which hashes this
        directory, holds everything its result depends on."""
        dest = directory / self.arch
        dest.mkdir(parents=True)
        declared = []
        for proof in self.catalog.proofs:
            if proof.stem in members and not proof.file.endswith(".ml"):
                declared.append(proof.file)
        for name in members:
            declared += self.catalog.reads.get(name, [])
        for name in declared:
            shutil.copy(self.objects / name, dest)

    def batch(self, mode, names):
        """Run `hol_batch` on `names`: `plan`'s proof files, or `run`'s units.
        Returns the exit status of `run`."""
        jobs = host.count("RIND_PROVE_HOL_JOBS", lambda: host.jobs_fitting(3, 2))
        # `-B`, since bytecode beside the modules it imports from the fork would
        # name this checkout's mtimes, which every key hashes.
        command = [sys.executable, "-B", hol_batch.__file__, mode, DIR, self.arch, *names, jobs]
        environment = dict(os.environ, RIND_PROVE_HOL_BASE=str(ROOT / FORK / BASE[self.arch]),
                           HOLLIGHT_LOAD_PATH=f"{ROOT / DIR}/generated:{ROOT}/proofs/hol-light:{ROOT / FORK}")
        if mode == "plan":
            run(command, env=environment)
            return 0
        return status_of(command, env=environment)

    def verdict(self, unit):
        return PASSED / f"hol-light-{self.arch}.d" / unit

    def due(self, unit):
        """Whether to check `unit`: always, unless `--fast` and it passed under its
        current key, which `passed` wrote. Drops any other verdict for it."""
        verdict = self.verdict(unit)
        if self.options.fast and verdict.is_file() and verdict.read_text().strip() == self.keys[unit]:
            say(f"{self.arch}'s {unit} passed under its key before, so this run skips it")
            return False
        verdict.unlink(missing_ok=True)
        return True

    def passed(self, unit):
        """Record that `unit` passed under its current key."""
        self.verdict(unit).write_text(f"{self.keys[unit]}\n")

    def check(self):
        """Check the units that are due."""
        verdicts = self.verdict("")
        verdicts.mkdir(parents=True, exist_ok=True)
        for entry in verdicts.iterdir():
            if entry.name not in self.keys:
                entry.unlink()
        proofs = self.options.proofs
        # The fork's proofs first, since they take minutes and the suite hours.
        if not proofs and self.due("s2n-bignum"):
            self.fork()
            self.passed("s2n-bignum")
        wanted = [unit for unit, members in self.units.items() if not proofs or set(proofs) & set(members)]
        due = [unit for unit in wanted if self.due(unit)]
        if not due:
            run(["admin/hol-axioms", "rind-snapshot", DIR, self.arch])
            return
        status = self.batch("run", due)
        if status == 3:
            # A canary passed, so no unit's pass counts.
            raise Failed(status=status)
        done = [unit for unit in due if (DIR / f"{self.arch}-batch/logs/{unit}.log").is_file()]
        emitted = [unit for unit in done if unit in self.emitting]
        for unit in done:
            if unit not in emitted:
                self.passed(unit)
        # Only units that emit statements depend on the snapshot comparison.
        run(["admin/hol-axioms", "rind-snapshot", DIR, self.arch, *emitted])
        for unit in emitted:
            self.passed(unit)
        if status:
            raise Failed(status=status)

    def fork(self):
        """Check each of s2n-bignum's routine proofs that rind's fork changes, or
        whose routine it changes, as its `RIND.md` lists them, since upstream's CI
        checks only upstream's, and the proofs that compose those routines'
        theorems, as `admin/prove-fork-dependents` finds them.

        It builds and runs them as upstream's Makefile does, in a copy of the fork
        whose tools start with `env bash`, since NixOS has no `/bin/bash`. A
        changed proof with no routine of its name, such as the model's own files,
        runs nothing; a changed routine with no proof fails.
        """
        sub, syntax = ("x86", "x86|x86_att") if self.arch == "x86_64" else ("arm", "arm")
        targets = []
        for file in hol.changed_in_fork():
            if proof := re.fullmatch(rf"{sub}/proofs/(.*)\.ml", file):
                targets += sorted(str(source.relative_to(FORK / sub)) for source in (FORK / sub).glob(f"*/{proof[1]}.S"))
            elif routine := re.fullmatch(rf"(?:{syntax})/(.+)/([^/]+)\.S", file):
                proof = FORK / sub / f"proofs/{routine[2]}.ml"
                if not proof.is_file():
                    raise Failed(f"{FORK}/RIND.md lists {file}, but {proof} does not exist")
                targets.append(f"{routine[1]}/{routine[2]}.S")
        if not targets:
            return
        # Each routine whose proof composes a changed one's theorem reruns too.
        objects = capture(["admin/prove-fork-dependents", "--objects", FORK, sub, *targets]).splitlines()
        targets = capture(["admin/prove-fork-dependents", FORK, sub, *targets]).splitlines()
        copy = DIR / f"s2n-bignum-{self.arch}"
        # Without outputs of an in-tree make, which would let make skip a proof.
        shutil.copytree(FORK, copy, symlinks=True, ignore=shutil.ignore_patterns("*.correct", "*.native", "*.o", "*.obj"))
        for tool in (copy / "tools").glob("*.sh"):
            text = tool.read_text()
            if text.startswith("#!/bin/bash\n"):
                tool.write_text(text.replace("#!/bin/bash", "#!/usr/bin/env bash", 1))
        # A proof reads the object code of each proof it loads, which its
        # Makefile rule builds only for the prerequisites it lists. x86's proofs
        # read each routine's Windows object too.
        kinds = [".o", ".obj"] if sub == "x86" else [".o"]
        for built in ([name.removesuffix(".S") + kind for kind in kinds for name in objects],
                      [name.removesuffix(".S") + ".correct" for name in targets]):
            run(["make", "-C", copy / sub, f"HOLLIGHT={hol.home()}/hol.sh", *built])
