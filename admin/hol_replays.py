"""The upstream HOL Light proofs the benchmark report's ✓ marks rest on, and the
committed evidence that `admin/prove hol-light` ran them.

Usage: admin/hol_replays.py program <dir> <arch>
       admin/hol_replays.py check <dir> <arch> <unit>...
       admin/hol_replays.py record <dir> <evidence.json>...

`admin/hol-axioms` restates upstream's theorems as Lean axioms after loading
their proof files with `prove` admitting every goal, so it reads statements
and proves none. For each of those axioms a ✓ in `benchmarks/verified.toml`
reaches, `admin/prove hol-light` runs upstream's proof itself. `program` writes
one HOL Light program per proof file, `<dir>/<arch>/upstream_<proof>.ml`, with
the evidence its pass gives beside it, and prints their names. `check`, given
the run's directory and the ones that passed, translates the theorems they
proved to Lean and fails unless each is the committed axiom. `record`, given
the evidence of every one that has passed on this checkout, this run or
before, fails unless `benchmarks/hol-replays.json` holds it, and writes a copy
that does to `<dir>`.

That file holds, for each axiom, its proof file and theorems and two digests:
- `inputs`: the files of rind's s2n-bignum fork the proof loads, the source and
  headers of the objects it asserts the bytes of, and flake.nix's HOL Light.
  The rest of the dev shell is in `admin/prove`'s key for the run alone, so a
  new compiler reruns the proofs on main without making every record stale.
- `statement`: the committed Lean axiom, without its comment.

`admin/bench-report` calls `refusals`, which needs neither HOL Light nor Lean:
it refuses a ✓ reaching an axiom whose record is missing or no longer matches
the checkout. The axioms a theorem reaches are those its `#print axioms` guard
or `#bv_axioms` pin in `proofs/Rind/<Arch>/Axioms.lean` lists, which
`admin/prove lean` checks.
"""

import functools
import hashlib
import importlib.machinery
import importlib.util
import json
from pathlib import Path
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
FORK = ROOT / "thirdparty/s2n-bignum"
RECORDS = ROOT / "benchmarks/hol-replays.json"
# Lean checks the message only where `#guard_msgs` precedes the command.
GUARD = re.compile(
    r"/-- info: '(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms) -/\n"
    r"#guard_msgs in\n#print axioms \S+$", re.M)
# `#bv_axioms` prints nothing, so the full name of the theorem it checks comes
# from the witness it requires, whose guard prints it.
PIN = re.compile(r"^#bv_axioms (\S+)(.*(?:\n[ \t]+\S.*)*)", re.M)
WITNESS = re.compile(r"^/-- info: \S+\s+witnesses\s+([^\s;]+)", re.M)
OBJECT = re.compile(r'"((?:arm|x86)/[A-Za-z0-9_/]+)\.(?:o|obj)"')


class Mismatch(Exception):
    pass


@functools.cache
def generator():
    """`admin/hol-axioms`, which has no .py name to import it by."""
    loader = importlib.machinery.SourceFileLoader("hol_axioms", str(ROOT / "admin/hol-axioms"))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader("hol_axioms", loader))
    sys.modules["hol_axioms"] = module
    loader.exec_module(module)
    return module


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def full_theorems(entries):
    """Each Lean theorem a rind ✓ rests on, with the first entry naming it."""
    found = {}
    for i, entry in enumerate(entries, 1):
        if entry["library"] == "rind" and entry.get("status", "full") == "full":
            for theorem in entry["theorems"]:
                found.setdefault(theorem, i)
    return found


@functools.cache
def guards():
    """The axioms each pinned Lean theorem reaches, by the names its pin uses."""
    found = {}
    for path in sorted((ROOT / "proofs/Rind").glob("*/Axioms.lean")):
        # A pin inside a block comment checks nothing.
        text = re.sub(r"/-(?!-).*?-/", "", path.read_text(encoding="utf-8"), flags=re.S)
        for theorem, axioms in GUARD.findall(text):
            found.setdefault(theorem, set()).update(re.findall(r"[^\s,]+", axioms))
        witnessed = set(WITNESS.findall(text))
        for name, axioms in PIN.findall(text):
            # Lean refuses a name that fits two open namespaces, so it is the
            # least nested one.
            fits = [w for w in witnessed if f".{w}".endswith(f".{name}")]
            fits = [w for w in fits if w.count(".") == min(f.count(".") for f in fits)]
            if len(fits) == 1:
                found.setdefault(fits[0], set()).update(axioms.split())
    return found


@functools.cache
def generated_axioms():
    """Each axiom `admin/hol-axioms` generates, by its full Lean name."""
    hol = generator()
    return {f"rind.{hol.entry_arch(e)}.{e['name']}": e for e in hol.manifest()["axiom"]}


def reached(theorem):
    """The generated HOL Light axioms a Lean theorem reaches. A pin gives a name
    in full or relative to its own target's namespace, or to any where the
    theorem names no target with such axioms."""
    if theorem not in guards():
        raise Mismatch(f"{theorem} has no `#print axioms` guard or `#bv_axioms` pin in proofs/Rind/<Arch>/Axioms.lean")
    target = theorem.split(".")[1]
    elsewhere = target not in {name.split(".")[1] for name in generated_axioms()}
    return {name for name in generated_axioms() for printed in guards()[theorem]
            if name == printed or name.endswith(f".{printed}") and (elsewhere or name.split(".")[1] == target)}


def proof_files(proof):
    """The files under the fork that replaying `proof` reads: each it loads, its
    target's base included, and the source of each object they name."""
    hol = generator()
    base = f"{proof.split('/')[0]}/proofs/base.ml"
    if not (FORK / proof).is_file():
        raise Mismatch(f"{proof} is not in thirdparty/s2n-bignum, the only proofs admin/prove hol-light replays")
    loaded = hol.proof_closure(base).keys() | hol.proof_closure(proof).keys()
    sources = {f"{obj}.S" for f in loaded for obj in OBJECT.findall((FORK / f).read_text(encoding="utf-8"))}
    headers = {p.relative_to(FORK).as_posix() for p in (FORK / "include").glob("_internal_*.h")}
    return loaded | sources | headers


@functools.cache
def hol_light():
    """flake.nix's definition of the HOL Light the proofs run in."""
    found = re.findall(r"^ +hol-light-pkg = .*?^ +\}\);$", (ROOT / "flake.nix").read_text(encoding="utf-8"), re.M | re.S)
    if len(found) != 1:
        raise Mismatch("flake.nix has no single hol-light-pkg")
    return found[0]


def axiom_text(text, name):
    """The axiom `name` in a generated file's text, without its comment."""
    blocks = [re.sub(r"/--.*?-/\n", "", block, flags=re.S) for block in text.split("\n\n")]
    found = [block.strip() for block in blocks if re.search(rf"^axiom {re.escape(name)} ", block, re.M)]
    if len(found) != 1:
        raise Mismatch(f"the generated file declares axiom {name} {len(found)} times")
    return found[0]


def generated_file(entry):
    hol = generator()
    return f"{hol.ARCH[hol.entry_arch(entry)][0]}/Generated/{entry.get('module', 'S2nBignum')}.lean"


def record(entry):
    """What the committed evidence must say of a generated axiom."""
    inputs = [hol_light(), *((f, sha256((FORK / f).read_bytes())) for f in sorted(proof_files(entry["file"])))]
    committed = (ROOT / "proofs/Rind" / generated_file(entry)).read_text(encoding="utf-8")
    return {
        "proof": entry["file"],
        "theorems": [entry[k] for k in ("theorem", "core") if k in entry],
        "inputs": sha256(json.dumps(inputs).encode()),
        "statement": sha256(axiom_text(committed, entry["name"]).encode()),
    }


def refusals(entries, records=None):
    """Why each ✓ among `verified.toml`'s entries that rests on an unreplayed
    HOL Light axiom is refused. Rind's own HOL Light theorems never have a
    record: their specs are unaudited, so none can carry a ✓."""
    if records is None:
        records = json.loads(RECORDS.read_text(encoding="utf-8"))
    out, needed = [], set()
    for theorem, i in full_theorems(entries).items():
        try:
            names = reached(theorem)
        except Mismatch as e:
            out.append(f"entry {i}: {e}")
            continue
        for name in sorted(names - needed):
            needed.add(name)
            entry = generated_axioms()[name]
            why = None
            if name not in records:
                why = "has no record of its HOL Light proof running here"
            else:
                try:
                    expected = record(entry)
                except (Mismatch, OSError) as e:
                    why = f"cannot be checked: {e}"
                else:
                    wrong = [k for k in expected.keys() | records[name].keys() if records[name].get(k) != expected.get(k)]
                    if wrong:
                        why = f"has a stale replay record (its {', '.join(sorted(wrong))} changed)"
            if why:
                arch, unit = name.split(".")[1], unit_name(entry["file"])
                out.append(f"entry {i}: {theorem} reaches {name}, which {why}. Run `sh/subshell.sh hol-light -- "
                           f"admin/prove hol-light {arch} {unit}`, or mark the entry assumed with a note")
    # A leftover would vouch for a proof nothing reruns.
    out += [f"{RECORDS.relative_to(ROOT)}: no ✓ reaches {name}, so delete its record" for name in sorted(records.keys() - needed)]
    return out


def unit_name(proof):
    return f"upstream_{Path(proof).stem}"


def units(arch):
    """The upstream proofs under a ✓ on `arch`, each with its axioms' names and
    manifest entries."""
    with (ROOT / "benchmarks/verified.toml").open("rb") as f:
        theorems = full_theorems(tomllib.load(f)["verified"])
    found = {}
    for name in sorted(set().union(*map(reached, theorems))):
        entry = generated_axioms()[name]
        if name.split(".")[1] == arch and not entry.get("rind"):
            found.setdefault(unit_name(entry["file"]), {})[name] = entry
    return found


def program(dir, arch):
    """Write each replay: the target's base, which its proofs share, the
    statement printer, before the proof can shadow what it calls, then upstream's
    proof with nothing stubbed, and the prints `admin/hol-axioms` translates."""
    hol = generator()
    for unit, axioms in units(arch).items():
        proof, = {e["file"] for e in axioms.values()}
        proof_files(proof)
        lines = [f'needs "{proof.split("/")[0]}/proofs/base.ml";;', 'needs "hol-axioms.ml";;']
        if arch == "x86_64":
            lines.append('needs "hol-axioms-x86.ml";;')
        lines += [f'rind_axiom_arch := "{arch}";;', f'loadt "{proof}";;']
        lines += hol.statement_lines(arch, proof, axioms.values()) + hol.definition_lines(hol.manifest(), arch)
        path = Path(dir, arch, f"{unit}.ml")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(lines) + "\n")
        path.with_suffix(".json").write_text(dump({name: record(entry) for name, entry in axioms.items()}))
        print(unit)


def dump(records):
    return json.dumps(records, indent=2, sort_keys=True) + "\n"


def check(dir, arch, passed):
    """Compare what each proof that passed proved with the committed axioms."""
    hol = generator()
    for unit in passed:
        axioms = units(arch)[unit]
        proof, = {e["file"] for e in axioms.values()}
        # `inline_load.ml` heads each file it loads with a comment of its path.
        # The digest must miss none, whatever form the load took.
        inlined = Path(dir, f"{arch}-units", f"{unit}.ml").read_text(encoding="utf-8", errors="surrogateescape")
        # Resolved, as FORK is, since the load path may name a symlink.
        marks = (Path(mark).resolve() for mark in re.findall(r"^\(\* (/\S+) \*\)$", inlined, re.M))
        loaded = {mark.relative_to(FORK).as_posix() for mark in marks if mark.is_relative_to(FORK)}
        if proof not in loaded:
            raise Mismatch(f"{unit} did not load {proof}")
        if missed := loaded - proof_files(proof):
            raise Mismatch(f"{unit} loaded {', '.join(sorted(missed))}, which its input digest misses")
        statements = hol.statements(Path(dir, f"{arch}-run", unit, "statements.json"))
        translated = hol.generate(statements, hol.manifest() | {"axiom": list(axioms.values())})
        for name, entry in axioms.items():
            file = generated_file(entry)
            if axiom_text(translated[file], entry["name"]) != axiom_text((ROOT / "proofs/Rind" / file).read_text(encoding="utf-8"), entry["name"]):
                raise Mismatch(f"{proof} proves another statement than proofs/Rind/{file}'s axiom {entry['name']}")


def record_all(dir, evidence):
    """Require the committed records to hold `evidence`, whether each proof
    passed in this run or its cached verdict says it did."""
    text = RECORDS.read_text(encoding="utf-8")
    records = json.loads(text)
    for path in evidence:
        records |= json.loads(Path(path).read_text(encoding="utf-8"))
    if (new := dump(records)) != text:
        output = Path(dir, RECORDS.name)
        output.write_text(new, encoding="utf-8")
        raise Mismatch(f"the proofs passed, but {RECORDS.relative_to(ROOT)} does not say so; copy {output} over it")


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    try:
        match sys.argv[1:]:
            case ["program", dir, arch]:
                program(dir, arch)
            case ["check", dir, arch, *passed]:
                check(dir, arch, passed)
            case ["record", dir, *evidence]:
                record_all(dir, evidence)
            case _:
                sys.exit(__doc__.split("\n\n")[1])
    except (Mismatch, generator().Untranslatable) as e:
        sys.exit(f"admin/hol_replays.py: {e}")
