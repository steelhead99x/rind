"""`admin/prove lean`: the Lean proofs in `proofs/` of rind's Rust.

A run first translates the Rust to Lean with Charon and Aeneas, into
`Rind/<Target>/{Types,Funs}.lean` under `proofs/.generated/`, which holds every
Lean file no one writes by hand. Each target's translation is its own namespace,
but they share global names, so no Lean module imports both. Then it builds the
proofs, replays them through a fresh kernel, audits what they rest on, and checks
the verdicts in `benchmarks/lean-proofs`.
"""

from __future__ import annotations

import os
import platform
import re
import shutil
import sys
from pathlib import Path

from prove_lib import cache, extract, host, isa, lake, quotes, replay, tables
from prove_lib.host import GENERATED, OUT, ROOT, Failed, capture, python, run, say, status_of
from prove_lib.keys import Job, write
from prove_lib.lake import PROOFS

DEPENDENCIES = "admin/lean_dependencies.py"
MODULE = re.compile(r"[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*")
AXIOMS = OUT / "assembly-axioms"
NORMALIZED = OUT / "lean-normalized"
REUSE = OUT / "lean-reuse"
KRAKEN = "Foundations/Isa/X86_64.lean"
HOL = [ROOT / f"admin/test-hol-axioms{suffix}.lean" for suffix in ("", "-aarch64")]
VG = [ROOT / "admin/test-vg-programs.lean", ROOT / "admin/vg-contracts.lean"]

# What the key hashes beside `isa.INPUTS` and the generated files `key` adds.
INPUTS = (
    "admin/lean-copies", "admin/lean_copies.py", "admin/lean-modules", "admin/spec-tests/check-core-models",
    "admin/spec-tests/list-core-models.lean", "admin/kernel-replay.lean", "admin/kernel-replay-cache.py",
    "admin/kernel-replay-cache-test", "admin/kernel-replay-fixtures", "admin/panic-guard", "admin/panic-guard.lean", "admin/panic-guard-fixture.lean", "admin/check-bv-lrat", "admin/check-bv-lrat.lean",
    "admin/test-lean-dependencies", "admin/git_env.py", "admin/test-lean-cache", "admin/lean_cache.py",
    DEPENDENCIES, "admin/lean_foundations.py", "admin/lean_axioms.py", "admin/lean_source.py",
    "admin/olean-audit-fixtures", "admin/simd-vectors.rs", "admin/avx512-vectors.rs",
    "admin/check-quote.sh", "admin/proof-quotes-hand-models", "admin/assembly-wrapper-bindings", "admin/kraken-objects",
    "admin/test-vg-programs.lean", "admin/vg-contracts.lean", "admin/vg-bridges", "admin/vg-binding", "admin/test-vg-binding",
    "admin/import-vg", "admin/import-vg-models", "admin/vg-unused.toml", "rind/src/low/aarch64", "rind/src/low/x86_64",
    "admin/test-hol-axioms.lean", "admin/test-hol-axioms-aarch64.lean", "admin/proof-quotes",
)


def job():
    """What the key of the whole check covers beside the files it translated."""
    return Job("lean", "lean", [*isa.INPUTS, *INPUTS], dev_shell="prove")


def main(options):
    lean = Lean(options)
    if lean.check_sources():
        lean.prove()


def hold_lean_host_after_deps():
    """Resolve Lake dependencies before waiting for a Lean host slot, which only
    building them takes.

    Release Lake before waiting for the slot, then take it again so heavy Lean
    phases retain the established slot-then-Lake lock order.
    """
    lake.lean_deps()
    host.release("lake")
    host.hold_lean_host()
    host.hold("lake")


class Lean:
    """One run. `modules` holds the modules a scoped run builds, empty for the whole
    check. For `--changed`, `admin/lean-modules` also picks the full run's steps to
    run, the modules those read, the changed files that decide what counts as
    proven, and what to name as left to main's nightly run."""

    def __init__(self, options, full_verdicts=False):
        self.options, self.full_verdicts = options, full_verdicts
        self.changed = options.changed
        self.modules = list(options.modules)
        self.checks, self.builds, self.policy, self.refresh, self.left = [], [], [], [], []
        # What this host cannot run of the checks, which the run names at its end
        # and fails for, so a partial run never passes as the whole one.
        self.skipped = []
        self.vectors = False
        self.certificates = None
        self.inputs = ""
        # The whole check's key, which `finish` writes once everything passed.
        self.passing = ""

    def due(self, step):
        """Whether this run includes the full run's step `step`, a key of CHECKS in
        `admin/lean-modules`."""
        return not self.modules or step in self.checks

    def due_verdicts(self):
        """A delta run still computes theorem evidence, but only for the replay
        groups reachable from its affected modules. Full runs retain the complete
        graph."""
        return self.due("verdicts-full") or self.due("verdicts-delta")

    # ------------------------------------------------------------ before proving

    def check_sources(self):
        """Run what needs no translation, and return whether anything is left."""
        # Before anything slow: a broken marker or rule fails here, in under a second.
        run(["admin/lean-copies"])
        if self.changed and not self.select():
            return False
        for module in self.modules:
            if not MODULE.fullmatch(module):
                raise Failed(f"{module} is not a Lean module name, such as Rind.X86_64.AesGcm", 2)
        if self.modules and os.environ.get("PROVE_TRANSLATE_ONLY"):
            raise Failed("PROVE_TRANSLATE_ONLY requires a whole lean run", 2)
        if self.due_verdicts():
            self.inputs = capture(["python3", DEPENDENCIES, "--inputs"])
        quotes.main()
        self.witnesses = capture(["python3", "admin/lean-modules", "--witnesses"], text=False)
        self.find_skipped()
        return True

    def select(self):
        """Read what the diff since `changed` reaches."""
        kinds = {"module": self.modules, "check": self.checks, "build": self.builds, "policy": self.policy,
                 "refresh": self.refresh, "left": self.left}
        for line in capture(["python3", "admin/lean-modules", "--changed", self.changed]).splitlines():
            kind, _, value = line.partition(" ")
            if kind not in kinds:
                raise Failed(f"admin/lean-modules printed '{line}'")
            kinds[kind].append(value)
        if self.full_verdicts:
            self.checks = ["verdicts-full" if check == "verdicts-delta" else check for check in self.checks]
        if not self.modules:
            say(f"no Lean modules affected since {self.changed}")
            self.report_left()
            return False
        say(f"affected Lean modules since {self.changed}: {' '.join(self.modules)}")
        say(f"the full run's steps they reach: {' '.join(self.checks) or 'none'}")
        if self.due_verdicts():
            run(["python3", DEPENDENCIES, "--committed"])
        return True

    def report_left(self):
        for step in self.left:
            say(f"left to main's nightly run: {step}")

    def find_skipped(self):
        """Decided before any translation, so a key this host cannot compute fails
        at once. `--changed` counts only what its diff reaches. The intrinsic vectors
        run x86_64's instructions on this CPU, and need AVX2."""
        host_name = platform.system(), platform.machine()
        if self.due("vectors"):
            cpu = Path("/proc/cpuinfo")
            self.vectors = host_name[1] == "x86_64" and cpu.is_file() and "avx2" in cpu.read_text().split()
            if not self.vectors:
                self.skipped.append("the intrinsic vectors (admin/simd-vectors.rs needs an x86_64 CPU with AVX2)")
        if self.changed and host_name != ("Linux", "x86_64") and (self.due("kraken") or self.due("isa")):
            self.skipped.append("the Kraken encoding and release-listing checks (need Linux on x86_64)")
        if self.options.key_only:
            if self.skipped:
                raise Failed(f"no key for a host that cannot run {' '.join(self.skipped)}")
        elif not self.modules or self.options.replay or self.changed or self.modules == ["ArmPilot"]:
            self.certificates = replay.Certificates()

    # ------------------------------------------------------------------- proving

    def prove(self, then=None):
        """Translate, build and check the proofs, calling `then` once they are."""
        options, explicit = self.options, self.modules if not self.changed else []
        if explicit == ["ArmPilot"] and not options.replay:
            host.hold_lean_host()
            host.hold("lake")
            self.arm_pilot()
            return
        # The VG listing and proofs import generated P-256 tables. The key needs
        # them too, so its proof input hash includes the same files as the build.
        run(["admin/import-vg-models", "--tables"])
        # Before the proofs, which take far longer. `bytes` checks it for a full run.
        if self.changed and self.due("apple"):
            say("comparing the Apple build's proven routines with the Linux build's")
            host.hold("scratch")
            run(["admin/apple-bytes", "check"])
            host.release("scratch")
        # Parallel workers inherit this lock. If only the parent receives a hard
        # kill, a retry in this checkout still waits for their last writes.
        host.hold("lean")
        # The standalone ELF check rewrites the listings a full run hashes after
        # releasing the scratch lock. Keep both under the same Lean lock.
        if explicit == ["RindIsa.Rust"] and not options.replay:
            hold_lean_host_after_deps()
            isa.rind_isa()
            isa.drop_code()
            return
        reused = reusable() if options.reuse else ""
        if options.reuse and not reused:
            say("no key lean run of this checkout to reuse, so translating again")
        if reused:
            say(f"reusing what the run that computed {reused} translated")
        else:
            translate(self.modules, self.builds, self.due("verdicts-full"))
        if os.environ.get("PROVE_TRANSLATE_ONLY"):
            return
        sha1 = self.sha1_routines()
        if explicit:
            self.prove_modules(sha1)
            return
        if not reused:
            if self.vectors:
                write_vectors()
            if self.due("isa"):
                host.hold("lake")
                isa.rind_isa()
                host.release("lake")
        if not self.skipped and not self.changed:
            self.key(reused)
        if options.key_only:
            return
        if os.environ.get("PROVE_REFRESH_SUMMARY") and options.only == "lean" and not self.changed:
            self.refresh_summary()
            return
        self.prove_all(sha1, then)

    def arm_pilot(self):
        replay.arm_pilot(self.options, self.certificates)
        if self.certificates.missed:
            raise Failed(f"not run on this host: {replay.Certificates.SKIPPED}")

    def sha1_routines(self):
        """The aarch64 SHA-1 routines whose release words the run checks."""
        if not self.modules:
            return ["nohw", "hw"]
        # Both routines' release words are in the shared layout module.
        found = [routine for routine in ("nohw", "hw")
                 if any(module == "Rind.Aarch64.Sha1Layout" or module.startswith(f"Rind.Aarch64.Sha1{routine.capitalize()}")
                        for module in self.modules)]
        # `rind_isa` builds the same.
        if found and not self.due("isa"):
            host.hold("scratch")
            isa.build_aarch64_asm()
            host.release("scratch")
        return found

    def build(self, sha1, libraries=()):
        """Build the modules in scope, or every default target, and check the SHA-1
        routines among them."""
        drivers = [f"Sha1{routine.capitalize()}Check.lean" for routine in sha1]
        if self.due("isa"):
            drivers.extend(["DropCheck.lean", "DropPaths.lean"])
        if self.due("kraken") or "Rind.X86_64.Kraken" in self.modules:
            drivers.append(KRAKEN)
        if self.due("hol"):
            drivers.extend(HOL)
        if self.due("vg"):
            drivers.extend(VG)
        if self.due("fixtures"):
            drivers.append(replay.FIXTURES / "LocalWitness.lean")
        if self.vectors:
            drivers.append(ROOT / OUT / "SimdVectors.lean")
        roots = [*(f"{library}:modules" for library in libraries), *self.modules]
        if self.changed:
            # What the panic guard's fixture imports and, where the guard or its
            # manifest changed, every module whose theorems it must read again.
            roots += ["Rind.PanicFree", *(self.builds if self.due("panic") else [])]
        closure = lake.build_proofs(roots, drivers)
        for routine in sha1:
            words = ROOT / OUT / f"sha1-{routine}.bin"
            read = [words, f"{words}.relocs", f"{words}.data"] if routine == "hw" else [words]
            lake.lean(["--run", f"Sha1{routine.capitalize()}Check.lean", *read])
        return closure

    def prove_modules(self, sha1):
        """Build only the modules the caller named, and replay them if asked. Only a
        full run writes a key or summary."""
        hold_lean_host_after_deps()
        modules = self.build(sha1)
        if "Rind.X86_64.Kraken" in self.modules:
            kraken_bytes()
        if not self.options.replay:
            say("scoped build complete (partial Lean check)")
            return
        # Scoped replay is deliberately independent of the full-run allowlist.
        # Keep the exact local closure as the single manifest for both checks.
        directory = host.fresh(ROOT / OUT / "scoped-replay")
        say("scoped replay modules (exact local closure):")
        print("".join(f"  {module}\n" for module in modules), end="", file=sys.stderr, flush=True)
        (directory / "allowed").write_text("")
        say("scoped replay status: running")
        replay.replay_modules(directory, modules, "replay", [f"--allowed-axioms={directory / 'allowed'}", "--check-unused"],
                              self.options, jobs=replay.workers())
        say("scoped replay status: passed")
        say("scoped bv_decide LRAT check: running")
        self.certificates.check(ROOT / OUT / "scoped-bv-lrat", directory / "modules", allow_empty=True)
        if self.certificates.missed:
            raise Failed(f"not run on this host: {replay.Certificates.SKIPPED}")
        say("scoped bv_decide LRAT check: passed")

    def prove_all(self, sha1, then):
        """The whole check, or for `--changed` the steps `due` selects, over the
        modules in scope."""
        hold_lean_host_after_deps()
        if self.due("pilot"):
            replay.arm_pilot(self.options, self.certificates)
        say("building Lean proofs")
        # A verdict can depend on a theorem anywhere in the default libraries.
        libraries = lake.default_libraries() if self.changed and self.due("verdicts-full") else []
        closure = self.build(sha1, libraries)
        directory = host.fresh(ROOT / OUT / ("changed-replay" if self.changed else "kernel-replay"))
        replayed = directory / "modules"
        replay.write_lines(replayed, closure)
        if self.changed:
            # Attribute verdict changes only to the original diff, even though
            # every imported proof must pass replay, LRAT and the compiled audit.
            replay.write_lines(directory / "affected", sorted(self.modules))
        if self.due("isa"):
            isa.drop_code()
        if self.due("kraken"):
            kraken_bytes()
        run([ROOT / "admin/spec-tests/check-core-models", "placement", replayed], cwd=PROOFS)
        if self.due("axioms"):
            assembly_axioms()
        self.post_build_checks()
        # Before the replay, which is slow and must pass too, since a manifest that
        # is out of date fails the run either way.
        self.panic_guard(replayed, directory / "affected" if self.changed else "--all")
        say("replaying Lean declarations")
        if self.changed:
            if self.due("fixtures"):
                replay.replay_fixtures()
            replay.replay_graphs(directory, closure, self.options, delta=not self.due("verdicts-full"))
        else:
            replay.kernel_replay(directory, closure, self.options)
        say("checking bv_decide's LRAT certificates with cake_lpr")
        self.certificates.check(ROOT / OUT / "bv-lrat", replayed, allow_empty=bool(self.changed))
        say("auditing compiled .olean files for compiler overrides")
        if self.due("fixtures"):
            replay.olean_audit_fixtures()
        witnesses = ROOT / OUT / "witnesses"
        witnesses.write_bytes(self.witnesses)
        lake.lean(["-j", host.jobs_fitting(1, 2, 8), "--run", ROOT / "admin/olean-audit.lean", ROOT / "admin/tcb-allowlist",
                   "--witnesses", witnesses, *([] if self.changed else ["--all-witnesses"]), f"@{replayed}"], proofs=True)
        if self.check_verdicts(directory / "affected" if self.changed else replayed) == "rerun":
            # Another target owns a dependent theorem. Rebuild once with all
            # statements, retaining the original diff for verdict attribution.
            for name in ("lake", "lean"):
                host.release(name)
            host.release_lean_host()
            again = Lean(self.options, full_verdicts=True)
            if again.check_sources():
                again.prove(then)
            return
        self.finish(then)

    def panic_guard(self, replayed, affected):
        """Compare `proofs/panic-guard.toml` with what the `replayed` proofs say of
        the Rust that may panic, and drop a claim that `affected` no longer makes."""
        say("checking the proofs behind each expect of a panic lint")
        python("admin/panic-guard", "proofs", replayed, affected)

    def post_build_checks(self):
        checks = []
        if self.due("vg"):
            checks.append(vg_bridges)
        if self.due("hol"):
            # Aeneas emits same-named instances in both targets' Types modules.
            say("checking that a stronger statement does not follow from a generated axiom")
            for driver in HOL:
                checks.append(lambda driver=driver: lake.lean(["-j", 1, driver]))
        if self.vectors:
            say("checking x86_64 SIMD vectors")
            checks.append(lambda: lake.lean(["-j", 1, ROOT / OUT / "SimdVectors.lean"]))
        if not checks:
            return
        lake.check_each(checks, lambda check: check())

    # ------------------------------------------------------------------ verdicts

    def check_verdicts(self, replayed):
        """Check that `benchmarks/lean-proofs` holds the verdicts these proofs
        reach. A stale summary fails the run at its end, after the spec tests still
        run. Returns `rerun` where a delta run cannot decide them."""
        self.stale = False
        # Eight workers peaked at 15.6 GiB in all.
        command = ["python3", DEPENDENCIES, f"--workers={host.jobs_fitting(2, 4, 8)}"]
        if self.certificates.missed:
            certain = False
        else:
            certain = bool(self.changed) or not self.skipped
        if certain and not self.changed:
            graphs = OUT / "kernel-replay/dependencies"
            (OUT / "kernel-replay/receipt").write_text(host.files_hash([NORMALIZED, graphs]))
            self.stale = bool(status_of([*command, graphs, self.inputs]))
        elif certain and self.due_verdicts():
            # The change answers for a verdict it can reach, or for every one where it
            # changes what decides them. Kept graphs show why one changed (`--reach`).
            graphs, delta = OUT / "changed-replay/dependencies", not self.due("verdicts-full")
            reached = [] if self.policy else [replayed, *self.refresh]
            status = status_of([*command, *(["--delta"] if delta else []), "--changed", graphs, self.inputs, *reached])
            if status == 3 and delta:
                return "rerun"
            self.stale = bool(status)
        elif self.due_verdicts():
            self.skipped.append("the verdicts in benchmarks/lean-proofs (they need every other check listed here)")
        return None

    def finish(self, then):
        host.release("lake")
        host.release_lean_host()
        if then:
            then()
        if self.certificates.missed:
            self.skipped.append(replay.Certificates.SKIPPED)
        for check in self.skipped:
            say(f"not run on this host: {check}")
        if self.skipped:
            raise Failed()
        if self.changed:
            self.report_left()
        if self.stale:
            raise Failed("the affected proofs pass, but benchmarks/lean-proofs or a mark does not match them, as said above"
                         if self.changed else "")
        if self.passing:
            write("lean", self.passing, self.options)
        if self.changed:
            host.remove(OUT / "changed-replay")
            say("the affected proofs pass (partial Lean check)")

    def refresh_summary(self):
        """Write the summary again from the last complete replay in this checkout,
        where nothing it covered has changed."""
        replayed = OUT / "kernel-replay"
        checked = replayed / "checked"
        if (self.skipped or shutil.which("cake_lpr") is None or not checked.is_file()
                or host.files_hash([NORMALIZED, replayed / "dependencies"]) != checked.read_text()):
            raise Failed("no matching local replay, run admin/prove lean")
        run(["python3", DEPENDENCIES, f"--workers={host.jobs_fitting(2, 4, 8)}", "--strict-inputs", replayed / "dependencies", self.inputs])

    # ----------------------------------------------------------------------- key

    def key(self, reused):
        """Compute the whole check's key, and with `key` write it and what
        `--reuse-key` needs to trust it. A check leaves it to `finish`.

        The key hashes what the run translated, not the Rust it came from, so an
        edit to the Rust that changes no translation keeps it. `proofs/` pins the
        toolchain and Mathlib. A host that skipped the vectors has no key to save.
        """
        roots = OUT / "lean-roots"
        roots.write_text(capture(["python3", DEPENDENCIES, "--roots"]) + "\n")
        words = [OUT / name for name in ("sha1-nohw.bin", "sha1-hw.bin", "sha1-hw.bin.relocs", "sha1-hw.bin.data")]
        listed = [OUT / "rind-isa" / name for name in ("got", "aarch64.code", "x86_64.code", "release")]
        paths = [roots, *words, *proof_files(), OUT / "SimdVectors.lean", *listed, AXIOMS]
        NORMALIZED.write_text(job().key("lean", paths) + "\n")
        # Keep the normalized translation key independent of the offline source
        # fingerprint. Reuse only the last complete replay in this checkout. The CI
        # pass includes offline freshness, even on a normalized cache hit.
        inputs = OUT / "lean-inputs"
        inputs.write_text(capture(["python3", DEPENDENCIES, "--pass-inputs"]) + "\n")
        key = "lean-" + host.sha256(host.files_hash([NORMALIZED, "benchmarks/lean-proofs", inputs]))
        if self.options.key_only:
            write("lean", key, self.options)
        else:
            self.passing = key
            (OUT / "keys/lean").unlink(missing_ok=True)
        if reused and key != reused:
            raise Failed(f"what {reused} covered changed since, so its key is now {key}; rerun without --reuse-key")
        # Only once: the check writes its logs among the files the key hashes.
        REUSE.unlink(missing_ok=True)
        if self.options.key_only:
            REUSE.write_text(f"{key} {checkout_state()}\n")


def proof_files():
    """The files under proofs/ that the key hashes: all but the prose that
    `PROOF_DOCS` in admin/lean_dependencies.py names."""
    return [path for path in host.files_under(["proofs"])
            if path != "proofs/README.md" and not re.fullmatch(r"proofs/docs/[^/]*\.md", path)]


def checkout_state():
    """A hash of every file of the checkout Git does not ignore."""
    tree = capture(["git", "rev-parse", "HEAD^{tree}"], text=False)
    diff = capture(["git", "diff", "--no-ext-diff", "--no-textconv", "--binary", "HEAD"], text=False)
    new = capture(["git", "ls-files", "-z", "--others", "--exclude-standard"]).split("\0")
    return host.sha256(f"{host.sha256(tree)} {host.sha256(diff)}\n" + host.files_hash(sorted(filter(None, new))))


def reusable():
    """The key that `key lean` computed of this checkout as it is now, or nothing.

    `key lean` records its key and `checkout_state()` once it has computed the key,
    so `lean --reuse-key` can check the translations, vectors and release code that
    run left rather than make them again. The key hashes all of those, and the run
    computes it again from the files it checks, which fails it if they changed. But
    the key leaves out the Rust they come from, so this compares every file of the
    checkout Git does not ignore. Anything else starts over. Outside `keys`, which
    CI restores from another run."""
    if not REUSE.is_file():
        return ""
    key, _, state = REUSE.read_text().strip().partition(" ")
    return key if key.startswith("lean-") and state == checkout_state() else ""


# ------------------------------------------------------------------ translation

def translate(modules=(), builds=(), full=True):
    """Write every generated file that the proofs import, or for `modules` only the
    families that `admin/lean-translations` selects from their imports."""
    families = capture(["admin/lean-copies", "--families"]).splitlines()
    if modules:
        # It refuses a module that does not exist.
        selected = capture(["admin/lean-translations", *modules, *builds]).splitlines()
        # Full verdicts read every pinned theorem and need every translation.
        families = families if full else selected
        say(f"building {' '.join(modules)}, translating {' '.join(families) or 'nothing'}")
    REUSE.unlink(missing_ok=True)
    host.fresh(AXIOMS)
    for target in ("Aarch64", "X86_64"):
        (AXIOMS / target).mkdir()
    run([ROOT / "admin/assembly-wrapper-bindings", "--emit", Path("..") / AXIOMS], cwd=PROOFS)
    if not modules:
        run(["admin/proof-quotes", "hand-models"])
    extract.translate(families)
    # Copy each target's proofs that `proofs/copies.toml` makes from another's.
    run(["admin/lean-copies", "--write"])
    tables.write()
    tables.check(families)
    # Check the files written by the translation and copy steps before Lake runs.
    python("admin/lean-modules")


def write_vectors():
    """Test each hand model of a CPU intrinsic, a `core.core_arch` definition but its
    vector types' own, against the instruction: `admin/simd-vectors.rs` runs each one
    on this CPU and writes checks that the models compute the same, which Lean checks
    once the proofs build. `proofs/Rind/X86_64/Avx512Vectors.lean` holds what
    `admin/avx512-vectors.rs` printed on a CPU with AVX-512, VAES, and VPCLMULQDQ,
    which this checks is still what it prints where this CPU has them; no CI runner
    is sure to. Fail on a model none tests, so a new one cannot go untested."""
    committed = PROOFS / "Rind/X86_64/Avx512Vectors.lean"
    for name, output in (("simd-vectors", "SimdVectors.lean"), ("avx512-vectors", "Avx512Vectors.lean")):
        run(["rustc", "--edition", "2024", "-O", "-o", OUT / name, f"admin/{name}.rs"])
        with open(OUT / output, "wb") as file:
            status = status_of([OUT / name], stdout=file)
        # It detects the CPU's features itself, and exits 2 without them.
        if name == "avx512-vectors" and status == 2:
            say(f"this CPU lacks AVX-512, so {committed} is checked against the models but not rerun")
        elif status:
            raise Failed(f"{name} exited {status}", status)
        elif name == "avx512-vectors":
            host.compare(OUT / output, committed, (name, str(committed)))
    tested = (OUT / "SimdVectors.lean").read_text() + committed.read_text()
    models = {model for directory in (PROOFS / "Rind", GENERATED) for path in directory.rglob("*.lean")
              for model in re.findall(r"^def (core\.core_arch\.[^ \n]+)", path.read_text(), re.M)}
    if untested := sorted(model for model in models if not re.search(r"\.__m|_t\.Insts\.", model) and f" {model} " not in tested):
        raise Failed(f"no vectors test these intrinsic models: {' '.join(untested)}")


# ------------------------------------------------------- checks of the built proofs

def kraken_bytes():
    """Check the Kraken encodings of `Foundations/Isa/X86_64.lean`."""
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        say("skipped Kraken encoding and rejection checks (require Linux x86_64)")
        return
    lake.build([f"+{m}" for m in lake.checker_imports([KRAKEN])])
    lake.lean(["--run", KRAKEN])


# The Lean and HOL Light generators share the Generated directories. The header
# names which generator owns each file, including obsolete ones.
OWNED = re.compile(r"module\n-- Generated by admin/assembly-wrapper-bindings from Rust operands\.\n")


def assembly_axioms():
    """Compare the committed call tables with those the Rust operands give, written
    before the key was."""
    for target in ("Aarch64", "X86_64"):
        committed, snapshot = PROOFS / "Rind" / target / "Generated", AXIOMS / "committed" / target
        snapshot.mkdir(parents=True)
        for path in committed.rglob("*.lean"):
            if OWNED.match(path.read_text()):
                host.install(path, snapshot / path.relative_to(committed))
        run(["diff", "-ru", snapshot, AXIOMS / target])


def vg_bridges():
    say("checking VG program bindings")
    programs, contracts_driver = VG
    lake.lean(["-j", 1, programs])
    say("regenerating VG bridges from checked contracts")
    contracts, bridges = ROOT / OUT / "vg-contracts.jsonl", ROOT / OUT / "vg-bridges"
    host.remove(bridges)
    with open(contracts, "wb") as file:
        lake.lean(["-j", 1, contracts_driver], stdout=file)
    with open(contracts, "rb") as file:
        run([ROOT / "admin/vg-bridges", bridges, "--check"], cwd=PROOFS, stdin=file)
