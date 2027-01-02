"""The checks of compiled Lean that no elaborator can fool: a replay through a
fresh kernel, cake_lpr on `bv_decide`'s certificates, and the audit's fixtures."""

from __future__ import annotations

import os
import platform
import shutil
import sys

from prove_lib import host, lake
from prove_lib.host import OUT, ROOT, Failed, run, say
from prove_lib.lake import PROOFS, VG

REPLAY = ROOT / "admin/kernel-replay.lean"
CACHE = ROOT / "admin/kernel-replay-cache.py"
DEPENDENCIES = ROOT / "admin/lean_dependencies.py"
FIXTURES = ROOT / "admin/kernel-replay-fixtures"


def write_lines(path, lines):
    path.write_text("".join(f"{line}\n" for line in lines))


# The GiB that a replay with one worker fits in.
ONE_WORKER = 11


def workers():
    """How many modules of `Rind` a replay checks at once.

    Through `lean -j`, since `lean --run` ignores `LEAN_NUM_THREADS` and would
    otherwise run one per CPU. Replaying every module peaked at 16.3 GiB of
    anonymous memory with four workers and 17.7 with six, beside 11 of mapped
    .olean files that the kernel can drop. So one fits in `ONE_WORKER`, and each
    further one takes at most 3 more.
    """
    return host.count("LEAN_NUM_THREADS", lambda: host.jobs_fitting(3, ONE_WORKER - 3, 4))


def replay_modules(directory, modules, mode, extra, options, *, jobs, cwd=PROOFS):
    """Replay the modules that `directory/modules` lists.

    With a verdict directory it skips what has a marker there, but for the axiom
    audit, and marks each other module once the kernel accepts it and all it
    imports, so a run that stops or fails later keeps those.
    """
    manifest = directory / "modules"
    write_lines(manifest, modules)
    hits, markers = directory / "hits", directory / "markers"
    for path in (hits, markers):
        path.write_text("")
    if options.verdict_dir:
        run([*lake.environment(cwd, proofs=True), "python3", CACHE, options.verdict_dir, markers, manifest, hits, mode], cwd=cwd)
    lake.lean(["-j", jobs, "--run", REPLAY, f"--workers={jobs}", f"--skip-replay={hits}", f"--markers={markers}", *extra, f"@{manifest}"],
              cwd=cwd, proofs=True)
    if options.verdict_dir:
        run([sys.executable, CACHE, "--evict", options.verdict_dir], cwd=cwd)


def kernel_replay(directory, modules, options):
    """Replay the declarations of the modules the proofs build from this repository
    through a fresh copy of Lean's kernel, as `admin/kernel-replay.lean` describes.
    Check the axiom allowlist and record dependencies from the declarations
    the kernel accepted.

    Those modules are the default targets' (`Rind`'s), and those of `proofs/`'s
    other libraries and of the packages it requires by path (verified-garbage's)
    that they import; upstream's are left to upstream's CI. First it checks the
    replay rejects `proofs/KernelReplayFixture.lean`'s theorem that no kernel
    checked, so a replay that checks nothing fails too.
    """
    replay_fixtures()
    if (budget := host.memory_gib()) < ONE_WORKER:
        say(f"the kernel replay may take {ONE_WORKER} GiB with one worker, more than this run's {budget} GiB live budget "
            f"(admin/memory-budget --live, capped at {host.count('RIND_PROVE_MAX_MEMORY_GIB', 32)} GiB); it runs anyway and may be killed")
    replay_graphs(directory, modules, options)


def replay_graphs(directory, modules, options, delta=False):
    """Replay `modules`, all of the default libraries' among them, and write what
    each declaration rests on to `directory/dependencies`, for
    `admin/lean_dependencies.py`, only once every group has passed."""
    pending = directory / "pending"
    pending.mkdir()
    # In the order that `admin/kernel-replay.lean` reads them. Only the full graph
    # can reject unused allowlist entries.
    extra = ["--allowed-axioms=allowed-axioms.jsonl", *([] if delta else ["--check-unused"]), f"--dependencies={pending}"]
    roots_path = directory / "roots"
    with open(roots_path, "wb") as file:
        run([sys.executable, DEPENDENCIES, "--roots"], cwd=PROOFS, stdout=file)
    extra.append(f"--roots={roots_path}")
    extra.append("--required-witnesses=required-witnesses.txt")
    replay_modules(directory, modules, "replay", extra, options, jobs=workers())
    pending.rename(directory / "dependencies")


# ------------------------------------------------------------------- fixtures

# In two waves, since the second imports the first's.
WAVES = (("KernelReplayFixture", "AuditFixture", "SorryFixture", "CleanFixture", "MutualDep", "BvDep"),
         ("BothFixture", "ImportFixture", "MutualFixture", "BvFixture"))
# What the replay must reject: the modules it replays and its reason. A stale
# allowlist entry fails too.
REJECTED = {
    "KernelReplayFixture": (["KernelReplayFixture"], "the kernel rejects a declaration of KernelReplayFixture:"),
    "AuditFixture": (["AuditFixture"], "unpermitted axiom unpinned"),
    "SorryFixture": (["SorryFixture"], "unpermitted axiom sorryAx"),
    "BothFixture": (["SorryFixture", "CleanFixture", "BothFixture"], "unpermitted axiom sorryAx"),
    "ImportFixture": (["ImportFixture", "CleanFixture"], "unpermitted axiom sorryAx"),
    "MutualFixture": (["MutualFixture"], "unpermitted axiom sorryAx"),
    "BvFixture": (["BvFixture"], "unpermitted axiom byBv._native.bv_decide.ax_"),
    "CleanFixture": (["--check-unused", "CleanFixture"], "unused allowed axioms: [unpinned]"),
}
# And what it must accept. The same exact list must pass when used and, for
# CleanFixture, fail when stale. Only a replayed module's certificate reaches
# admin/check-bv-lrat, so BvFixture fails alone.
ACCEPTED = {"accepts-pinned": ("unpinned", ["--check-unused", "AuditFixture"]),
            "accepts-replayed-bv": ("allowed", ["BvDep", "BvFixture"])}
SUITES = ("test-lean-cache", "test-lean-dependencies", "kernel-replay-cache-test")


def replay_fixtures():
    """Check that the replay rejects each fixture for its reason, and that its own
    tests pass. The fixtures stay outside proofs/ so the source ledger never sees
    their axioms."""
    directory = host.fresh(ROOT / OUT / "replay-fixtures")
    (directory / "allowed").write_text("")
    (directory / "unpinned").write_text('["unpinned"]\n')
    for source in [PROOFS / "KernelReplayFixture.lean", *FIXTURES.glob("*.lean")]:
        shutil.copy(source, directory)
    for wave in WAVES:
        fixture_wave(directory, wave, compile_fixture)
    # The long tests last.
    fixture_wave(directory, [*REJECTED, *ACCEPTED, *SUITES], check_fixture)


def fixture_wave(directory, names, check):
    """Run `check` on every fixture at once, as many as fit in memory, each into a
    log of its own, and fail if any did, after its log. Each loads Lean's own
    library and Std at most."""
    def logged(name):
        with open(directory / f"{check.__name__}.{name}.log", "w") as log:
            check(directory, name, log)

    errors = host.together(host.jobs_fitting(2, 2, 8), [lambda name=name: logged(name) for name in names], keep_going=True)
    failed = [(name, error) for name, error in zip(names, errors, strict=True) if error]
    for name, error in failed:
        print((directory / f"{check.__name__}.{name}.log").read_text(errors="replace"), end="", file=sys.stderr)
        say(f"{check.__name__} failed on {name}: {error}")
    if failed:
        raise Failed()


def fixture_lean(directory, args, log, **options):
    return host.status_of(["lake", "env", "lean", *args], cwd=PROOFS, env=dict(os.environ, LEAN_PATH=str(directory)),
                          **{"stdout": log, "stderr": log, **options})


def compile_fixture(directory, name, log):
    if fixture_lean(directory, [f"--root={directory}", "-o", directory / f"{name}.olean", directory / f"{name}.lean"], log):
        raise Failed("it does not compile")


def check_fixture(directory, name, log):
    if name in SUITES:
        run([sys.executable, ROOT / "admin" / name], cwd=PROOFS, stdout=log, stderr=log)
        return
    allowed, args = ACCEPTED[name] if name in ACCEPTED else ("unpinned" if name == "CleanFixture" else "allowed", REJECTED[name][0])
    command = ["--run", REPLAY, f"--allowed-axioms={directory / allowed}", *args]
    if name in ACCEPTED:
        if fixture_lean(directory, command, log):
            raise Failed("replay rejected it")
        return
    rejected, message = directory / f"{name}.rejected", f"kernel-replay: {REJECTED[name][1]}"
    with open(rejected, "wb") as errors:
        status = fixture_lean(directory, command, log, stderr=errors)
    text = rejected.read_text(errors="replace")
    if not status or message not in text:
        log.write(text)
        raise Failed(f"replay failed to reject it for {message}")


# Every diagnostic is required, so one rejection cannot mask an unrelated
# missing check.
OLEAN_REJECTED = (
    "ImplementedBy: implemented_by slow", "TrustCompiler: trusted uses Lean.trustCompiler",
    "Module: implemented_by slow", "Module: csimp useFast", "Module: extern external",
    "Module: specialized is not a theorem", "Module: export exported", "Module: init state", "Module: partial loop",
    "Module: missing hypothesis witness for rind.test.contract",
    "LocalWitness: required witness rind.test.contract must be imported, not declared locally",
    "olean-audit: witness owner OleanAuditFixture.Absent was not replayed",
    "Module: helper._unsafe_rec is reserved", "Module: impostor._unsafe_rec is reserved",
    "Module: unsafe Fake.ctorIdx._impl",
    "Module: nativeOne._native.native_decide.ax_", "Module: nativeTwo._native.decide.ax_",
)


def olean_audit_fixtures():
    """Exercise the audit on both legacy files and real three-part modules."""
    directory = host.fresh(ROOT / OUT / "olean-audit-fixtures")
    source, library = ROOT / "admin/olean-audit-fixtures", "OleanAuditFixture"
    (directory / library).mkdir()
    for name in ("Pinned", "ImplementedBy", "TrustCompiler", "Module"):
        run(["lake", "env", "lean", f"--root={source}", "-o", directory / library / f"{name}.olean",
             source / library / f"{name}.lean"], cwd=PROOFS)
    run(["lake", "env", "lean", f"--root={FIXTURES}", "-o", directory / "LocalWitness.olean",
         FIXTURES / "LocalWitness.lean"], cwd=PROOFS)
    audit = ["--run", ROOT / "admin/olean-audit.lean", source / "allowlist"]
    witnesses = directory / "witnesses"
    write_lines(witnesses, [f"{owner} rind.test.contract" for owner in (f"{library}.Module", "LocalWitness", f"{library}.Absent")])
    audit.extend(["--witnesses", witnesses])
    if status := fixture_lean(directory, [*audit, f"{library}.Pinned"], None):
        raise Failed("the scoped .olean audit rejected the pinned fixture", status)
    replayed = directory / "replayed"
    write_lines(replayed, [f"{library}.ImplementedBy", f"{library}.TrustCompiler", f"{library}.Module", "LocalWitness"])
    rejected = directory / "rejected"
    with open(rejected, "wb") as errors:
        status = fixture_lean(directory, [*audit, "--all-witnesses", f"@{replayed}"], None, stderr=errors)
    if not status:
        raise Failed("the .olean audit accepted the negative fixtures")
    text = rejected.read_text(errors="replace")
    if missing := [want for want in OLEAN_REJECTED if want not in text]:
        print(text, end="", file=sys.stderr)
        raise Failed(f"the .olean audit did not report {missing[0]}")


# --------------------------------------------------------------- certificates

class Certificates:
    """cake_lpr's check of `bv_decide`'s LRAT certificates.

    Linux has cake_lpr in the prove and vg shells, so a run that needs it fails at
    once without it; elsewhere the run names the check as not run at its end.
    """

    SKIPPED = "the bv_decide LRAT certificates (flake.nix builds cake_lpr only for Linux)"

    def __init__(self):
        self.absent = shutil.which("cake_lpr") is None
        # Whether a check that was due did not run.
        self.missed = False
        if self.absent and platform.system() == "Linux":
            raise Failed("no cake_lpr on PATH; run in the flake's prove or vg shell, which pin it")

    def check(self, directory, manifest, cwd=PROOFS, allow_empty=False):
        """Check the certificate behind each `bv_decide` axiom of the modules the
        file `manifest` names, in `directory`, from the Lake workspace that built
        them, as `admin/check-bv-lrat` describes.

        Each extraction imports one module's closure, as the replay's environment
        does (2.2 GiB with Mathlib), and bit-blasts its obligations, so until a run
        measures them, run as many as fit at 3 GiB each past a 3 GiB base. The same
        cap then bounds the cake_lpr runs, whose heap and stack
        `admin/check-bv-lrat` limits to 3 GiB together. With `allow_empty`, as for
        a scoped replay, the modules may have no certificates.
        """
        if self.absent:
            # A scoped run misses nothing where its modules hold no certificate.
            if allow_empty and not lake.lean(["--run", ROOT / "admin/check-bv-lrat.lean", "--scan", f"@{manifest}"],
                                             cwd=cwd, capture=True, proofs=True):
                return
            self.missed = True
            say(f"no cake_lpr on this host, so {self.SKIPPED} are not checked")
            return
        run([ROOT / "admin/check-bv-lrat", *(["--proofs"] if cwd == PROOFS else []),
             *(["--allow-empty"] if allow_empty else []), "-j", host.jobs_fitting(3, 3, 4),
             directory, manifest], cwd=cwd)


# ------------------------------------------------------------- the Arm pilot

def arm_pilot(options, certificates):
    """Replay the pilot proofs outside the root Lake default, whose generated
    polynomial fold GHASH imports, and check their bv_decide certificates."""
    # ArmPilot is a standalone Sail slice without Mathlib or MlDsaRoutines, so
    # it fits comfortably at 2 GiB/worker past a 2 GiB base (keeping full 4-core
    # parallelism on 16 GiB hosted runners while capping high-core hosts at 4).
    jobs = host.count("LEAN_NUM_THREADS", lambda: host.jobs_fitting(2, 2, 4))
    lake.build(["ArmPilot"], cwd=VG,
               env=dict(os.environ, LEAN_NUM_THREADS=str(host.count("RIND_PROVE_BUILD_THREADS", jobs))))
    directory = host.fresh(ROOT / OUT / "arm-pilot")
    allowed = directory / "allowed"
    allowed.write_text("")
    modules = [*lake.query(["+ArmPilot.Axioms:transImports"], "--text", cwd=VG), "ArmPilot.Axioms"]
    replay_modules(directory, modules, "total", ["--total", f"--allowed-axioms={allowed}"], options, jobs=jobs, cwd=VG)
    certificates.check(ROOT / OUT / "arm-pilot-bv-lrat", directory / "modules", cwd=VG)
