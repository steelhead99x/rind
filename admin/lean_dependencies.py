"""Classify what each pinned theorem rests on, from the kernel replay's dependency graph."""

from collections import defaultdict, deque
import functools
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from lean_axioms import STANDARD, load_allowed
from lean_foundations import (
    AWAITING_HUMAN_REVIEW,
    ENVIRONMENT,
    HUMAN_REVIEWED_FOUNDATIONS,
    INPUT_PRECONDITIONS,
    TARGETS,
    VENDORED_UPSTREAM,
    any_target,
    check_declared,
    check_inventory,
    computing_hand_model,
    full_theorems,
    lean_path,
    lineages,
    of_environment,
    reviewed_modules,
    signature,
    translated,
    unaudited_reason,
    ungrounded_spec,
    unsignable,
    unsigned,
    untargeted,
)
from lean_source import strip
from s2n_fork import changed_files, forked


ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / "benchmarks/lean-proofs.json"
# Toolchain libraries and upstream mathematics and Rust semantics pinned by Lake.
UPSTREAM = {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aeneas", "AeneasMeta", "Aesop"}

# Declaration keywords whose meaning a statement can rest on, which is all a
# review is for: the kernel checks theorems, and an axiom has its own review.
# `bv_decide` defines the formula its axiom states.
# Comments and literals are masked before this runs.
REVIEWED_DECLARATION = re.compile(
    r"(?<![A-Za-z0-9_'.!?])"
    r"(?:def|abbrev|opaque|instance|structure|inductive|class|bv_decide)"
    r"(?![A-Za-z0-9_'.!?])"
)


def validate_reviewed_sources(root=ROOT):
    """Reject reviewed sources that define nothing a statement could name."""
    reviewed = root / "admin/lean-reviewed"
    for line_number, line in enumerate(reviewed.read_text().splitlines(), 1):
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        directory = root / "proofs" / Path(*fields[0].split("."))
        for leaf in fields[1:]:
            source = directory / f"{leaf}.lean"
            # Most reviewed names are generated translation modules and have
            # no hand-written source file under proofs/. Validate those that
            # do have a source here.
            if not source.is_file():
                continue
            if not REVIEWED_DECLARATION.search(strip(source.read_text(), elab=True)):
                raise ValueError(
                    f"admin/lean-reviewed line {line_number} names {source.relative_to(root)}, "
                    "which defines nothing for a statement to rest on"
                )


def format_name(parts):
    """Render Lean name components without losing numeric or escaped parts."""
    rendered = []
    for part in parts:
        if isinstance(part, int):
            rendered.append(str(part))
        elif isinstance(part, str):
            rendered.append(f"«{part}»" if "." in part else part)
        else:
            raise ValueError(f"invalid Lean name component {part!r}")
    return ".".join(rendered)


@functools.cache
def hol_axioms():
    """Each entry of admin/hol-axioms's manifests for a target with upstream
    theorems, by the axiom it generates."""
    entries = {}
    for suffix in ("", "-x86_64", "-aarch64"):
        with (ROOT / f"admin/hol-axioms{suffix}.toml").open("rb") as manifest:
            for entry in tomllib.load(manifest)["axiom"]:
                entries["rind", entry["wrapper"].split("::")[2], entry["name"]] = entry
    return entries


def audited_axioms(entries=None, changed=None):
    """Resolve upstream contracts by module and exact allowed name, even in mixed files."""
    admin = Path(__file__).resolve().parent
    allowed = load_allowed(admin.parent / "proofs/allowed-axioms.jsonl")
    entries = hol_axioms() if entries is None else entries
    if changed is None:
        changed, _ = changed_files((ROOT / "thirdparty/s2n-bignum/RIND.md").read_text())
    audited = set()
    for name, entry in entries.items():
        if name not in allowed:
            raise ValueError(f"unlisted HOL Light axiom {name}")
        # Rind-authored HOL Light statements and bindings are unaudited, and so
        # is what upstream never proved: a routine or proof rind's fork
        # changes, or code rind rewrites after the proof.
        if not (entry.get("rind") or entry.get("peephole") or forked(entry, changed)):
            audited.add((("Rind", name[1].capitalize(), "Generated", entry.get("module", "S2nBignum")), name))
    quotes = subprocess.check_output([sys.executable, admin / "proof-quotes", "list"], text=True)
    for line in quotes.splitlines():
        source, file, leaf = line.split()
        if source not in {"fiat-crypto", "vale", "saw", "nsym"}:
            raise ValueError(f"unknown quote source {source}")
        module = ("Rind", *file.removesuffix(".lean").split("/"))
        # The ledger requires a unique declaration in that file. Refuse
        # ambiguous short names even across files in the same translation.
        name, = (n for n in allowed if n[:2] == ("rind", module[1].lower()) and n[-1] == leaf)
        audited.add((module, name))
    return audited


def source_file(module):
    """A module's source under proofs/, whose lakefile gives each library's root."""
    root = {
        "ArmPilot": "verified-garbage/",
        "AvxIfma": "verified-garbage/",
        "Cosim": "verified-garbage/",
        "VerifiedGarbage": "verified-garbage/",
        "VgOwned": "verified-garbage/",
        "RindIsa": "verified-garbage/",
        "Curve25519Dalek": "curve25519-dalek/",
        "EllipticCurve": "elliptic-curve/",
        "ForHumans": "curve25519-dalek/",
        "Proofs": "curve25519-dalek/",
    }.get(module[0], "")
    return f"{root}{'/'.join(map(str, module))}.lean"


def excluded(module):
    """Apply the ledger exclusions even if a module also has reviewed declarations."""
    return unaudited_reason(f"proofs/{source_file(module)}")


def trusted_declaration(module, name, kind, reviewed_modules, reviewed_axioms):
    """Whether an axiom, or a definition a statement rests on, is audited."""
    if kind == "axiom":
        return name in STANDARD or ((module, name) in reviewed_axioms and not excluded(module))
    if kind == "bv_decide":
        # Replay checks both the certificate marker and the axiom's exact
        # type, and admin/check-bv-lrat the certificate it names.
        return True
    if kind == "definition":
        return module[0] in UPSTREAM or (module in reviewed_modules and not excluded(module))
    raise ValueError(f"unknown declaration kind {kind}")


class Graph:
    """One replay group's declarations, walked the way a theorem trusts them.

    The kernel checked every proof, so a theorem is only as good as what its
    statement means and the axioms its proof uses. Each declaration is
    therefore visited in one of two ways:

    - stated: something the reader must take at its word, namely all a pinned
      theorem's statement or a reached axiom's statement names, through every
      definition's type and body. An unaudited definition here blocks.
    - proven: something only a checked proof uses. Definitions and lemmas
      here are free, but the axioms they reach are not, and each such axiom's
      statement is stated, a trusted one's too, since a contract over an
      unaudited model promises nothing.

    A stated theorem contributes its statement, and its proof as proven. One
    name can have several declarations, since Lean lets modules prove one
    statement differently, and every one of them counts.
    """

    def __init__(self, rows, reviewed_modules, reviewed_axioms, contents=(),
                 reviews=HUMAN_REVIEWED_FOUNDATIONS, sources=ROOT / "proofs"):
        self.reviewed_modules = reviewed_modules
        self.reviewed_axioms = reviewed_axioms
        self.reviews = reviews
        self.sources = sources
        # What the replay describes: each declaration's module, first and last
        # source lines, what Lean generated beside it, and its content.
        self.contents, self.shown = {}, {}
        for owner, parts, lines, beside, *content in contents:
            # Lines with a name are those of the declaration that made this one.
            first, last, *maker = lines or (None, None)
            own = [first, last] if lines and not maker else None
            self.contents[tuple(parts)] = (tuple(owner), own, [tuple(n) for n in beside], content)
            self.shown[tuple(parts)] = lines and [first, last]
        self.closures, self.records = {}, {}
        self.declarations = defaultdict(list)
        # What each pinned theorem's statement assumes and concludes.
        self.statements = {}
        for owner, parts, kind, types, bodies, *statement in rows:
            name = tuple(parts)
            if kind not in ("axiom", "bv_decide", "definition", "theorem"):
                raise ValueError(f"unknown declaration kind {kind}")
            self.declarations[name].append(
                (tuple(owner), kind, [tuple(d) for d in types], [tuple(d) for d in bodies])
            )
            if statement:
                self.statements[name] = statement[0]
        for alternatives in self.declarations.values():
            for _, _, types, bodies in alternatives:
                for dep in (*types, *bodies):
                    if dep not in self.declarations:
                        raise ValueError(f"missing dependency {dep}")

    def blockers(self, name, stated):
        """The unaudited modules or listed entries this declaration itself belongs to."""
        for owner, kind, _, _ in self.declarations[name]:
            if kind == "theorem" or (kind == "definition" and not stated):
                continue
            listed = ungrounded_spec(owner, name) if kind == "definition" else None
            if listed and self.cleared(name, "tiny-spec"):
                listed = None
            # No signature clears a model that computes on data.
            if kind == "definition" and (model := computing_hand_model(owner, name)):
                listed = model
            if listed or not (
                trusted_declaration(owner, name, kind, self.reviewed_modules, self.reviewed_axioms)
                or kind == "axiom" and self.cleared(name, "minimal-abi-axiom")
            ):
                yield owner, listed or format_name(owner)

    def successors(self, name, stated):
        """What a declaration visited one way leads to, and how that is visited."""
        for _, kind, types, bodies in self.declarations[name]:
            statement = stated or kind in ("axiom", "bv_decide")
            for dep in types:
                yield dep, statement
            for dep in bodies:
                yield dep, stated and kind == "definition"

    def cleared(self, name, category):
        """Whether a signature of `category` stands in for an audited source."""
        if name not in self.contents or not any(r.category == category for r in self.reviews):
            return False
        key, record = self.record(self.unit(name))
        review, _ = signature(key, record, self.reviews)
        return review is not None and review.category == category

    def closure(self, name):
        """Every described declaration `name`'s meaning rests on, itself
        included. The kernel checked the proofs, and rind's translated Rust is
        what a statement is about, so neither is followed, nor are toolchain
        libraries, which Lake pins."""
        if name not in self.closures:
            found, todo = {name}, [name]
            while todo:
                n = todo.pop()
                deps = set(self.contents[n][2])
                for _, kind, types, bodies in self.declarations[n]:
                    deps.update(types, () if kind == "theorem" else bodies)
                for dep in deps - found:
                    owners = [owner for owner, *_ in self.declarations[dep]]
                    if not any(owner[0] in UPSTREAM or translated(owner) for owner in owners):
                        found.add(dep)
                        todo.append(dep)
            self.closures[name] = found
        return self.closures[name]

    def unit(self, name):
        """The declaration a reader sees `name` in: the one whose source also
        makes it, as a type's makes its constructors, and whose digest covers
        it, or else itself."""
        owner, lines, *_ = self.contents[name]
        for cut in range(1, len(name)):
            parent = name[:cut]
            if parent not in self.contents or self.contents[parent][0] != owner or name not in self.closure(parent):
                continue
            around = self.contents[parent][1]
            if not lines or around and around[0] <= lines[0] and lines[1] <= around[1]:
                return parent
        return name

    def record(self, name):
        """What the maintainer signs of a declaration, and its key: the digest
        and size of all it rests on, and its own source."""
        if name not in self.records:
            owner, _, _, (kind, _) = self.contents[name]
            closure = self.closure(name)
            target = name[1] if len(name) > 2 and name[0] == "rind" and name[1].capitalize() in TARGETS else None

            def shared(value):
                # One review covers every target's copy. A mention of another
                # target stays, since it would mean something else here.
                text = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
                if target:
                    module = target.capitalize()
                    text = text.replace(f'"rind","{target}"', '"rind","*"').replace(f'"Rind","{module}"', '"Rind","*"')
                    # Lean's own names for universes hold the module as text.
                    text = text.replace(f"._@.Rind.{module}.", "._@.Rind.*.")
                return text

            signed = sorted(shared([n, self.contents[n][3]]) for n in closure)
            rust = checksum(rust_binding(name)) if kind == "axiom" and name in hol_axioms() else None
            spans = defaultdict(list)
            for n in closure:
                module, span, *_ = self.contents[n]
                if span and format_name(module) not in VENDORED_UPSTREAM and not unsignable(module):
                    spans[module].append(span)
            record = {
                "axiom": kind == "axiom",
                "lines": sum(source_lines(self.sources, m, at) for m, at in spans.items()),
                "sha256": checksum([signed, rust]),
                "source": source_text(self.sources, owner, self.shown[name]),
                **({"rust": rust} if rust else {}),
            }
            if refused := sorted({f"{format_name(m)}: {why}" for n in closure if (why := unsignable(m := self.contents[n][0]))}):
                record["refused"] = refused[0]
            elif not record["source"]:
                record["refused"] = "a declaration with no source to read"
            self.records[name] = (f"{format_name(owner)}:{format_name(name)}", record)
        return self.records[name]

    def foundations(self, root):
        """The record of each declaration the maintainer must sign before
        `root` counts: every axiom its proof uses and every definition its
        statement or theirs rests on. The kernel's own axioms, `bv_decide`'s
        certificates, which cake_lpr rechecks, toolchain libraries, vendored
        upstream specs and translated Rust need none."""
        found, seen, todo = {}, set(), [self.start(root)]
        while todo:
            name, stated = node = todo.pop()
            if node in seen:
                continue
            seen.add(node)
            if any(kind == "bv_decide" for _, kind, _, _ in self.declarations[name]):
                continue
            todo.extend(self.successors(name, stated))
            for owner, kind, _, _ in self.declarations[name]:
                if (kind == "axiom" and name not in STANDARD) or (kind == "definition" and stated):
                    if not (owner[0] in UPSTREAM or translated(owner) or format_name(owner) in VENDORED_UPSTREAM):
                        if name not in self.contents:
                            raise ValueError(f"the replay describes no {format_name(name)}, which {format_name(root)} rests on")
                        key, record = self.record(self.unit(name))
                        found[key] = record
        return found

    def start(self, root):
        """A pinned theorem's statement and proof."""
        return (root, True)

    def visit(self, roots):
        """Every (declaration, stated) pair the roots reach, dependencies first
        except around a cycle."""
        seen, order = set(), []
        for root in roots:
            if self.start(root) in seen:
                continue
            seen.add(self.start(root))
            stack = [(self.start(root), self.successors(*self.start(root)))]
            while stack:
                node, rest = stack[-1]
                for dep in rest:
                    if dep not in seen:
                        seen.add(dep)
                        stack.append((dep, self.successors(*dep)))
                        break
                else:
                    order.append(node)
                    stack.pop()
        return order

    def classify(self, roots):
        """Every unaudited foundation of each root, sorted, and the modules
        whose definitions the roots' statements rest on."""
        order = self.visit(roots)
        bits, reach, stated_modules = {}, {}, set()
        for name, stated in order:
            mask = 0
            for _, reason in self.blockers(name, stated):
                mask |= 1 << bits.setdefault(reason, len(bits))
            reach[name, stated] = mask
            if stated:
                stated_modules.update(o for o, kind, _, _ in self.declarations[name] if kind == "definition")
        # One pass settles everything but cycles, such as mutual inductives,
        # so repeat until nothing changes.
        changed = True
        while changed:
            changed = False
            for node in order:
                mask = reach[node]
                for dep in self.successors(*node):
                    mask |= reach[dep]
                if mask != reach[node]:
                    reach[node] = mask
                    changed = True
        reasons = sorted(bits)
        return {root: [r for r in reasons if reach[self.start(root)] >> bits[r] & 1] for root in roots}, stated_modules

    def paths(self, root):
        """For each blocker `classify` gives a root, a shortest path to one of
        its declarations, the first in dependency-name order."""
        start = self.start(root)
        queue, came_from, found = deque([start]), {start: None}, {}
        while queue:
            node = queue.popleft()
            for owner, reason in self.blockers(*node):
                if reason not in found:
                    found[reason] = {"declaration": format_name(owner + node[0]), "path": self.path(came_from, node)}
            for dep in sorted(set(self.successors(*node)), key=lambda d: (format_name(d[0]), d[1])):
                if dep not in came_from:
                    came_from[dep] = node
                    queue.append(dep)
        return found

    def path(self, came_from, node):
        names = []
        while node is not None:
            names.append(format_name(self.declarations[node[0]][0][0] + node[0]))
            node = came_from[node]
        return names[::-1]


def rust_binding(name):
    """The Rust a generated HOL Light axiom speaks for: how its manifest binds
    the theorem, and the file holding the wrapper and its `asm!` block, with
    every file that one takes assembly or tables from."""
    entry = hol_axioms()[name]
    todo, texts = [(ROOT / "rind/src" / "/".join(entry["wrapper"].split("::")[1:-1])).with_suffix(".rs")], {}
    while todo:
        path = todo.pop()
        shown = path.relative_to(ROOT).as_posix()
        if shown not in texts:
            texts[shown] = path.read_text()
            if path.suffix == ".rs":
                todo.extend(taken_files(path, texts[shown]))
    return [entry, texts]


def taken_files(path, text):
    """The files a Rust file's `include!`s and foreign `asm!` symbols name."""
    for symbol in re.findall(r"\bsym\s+(\w+(?:::\w+)+)", text):
        if not (sibling := re.fullmatch(r"super::(\w+)::\w+", symbol)):
            raise ValueError(f"{path}: cannot tell which file holds {symbol}")
        yield path.with_name(f"{sibling[1]}.rs")
    for include in re.finditer(r"\binclude(?:_str|_bytes)?!\s*\(\s*", text):
        # A macro names a file by its argument, which the invocations spell out.
        argument = re.compile(r'"([^"]+)"|concat!\(\s*"([^"]*)",\s*stringify!\(\$\w+\),\s*"([^"]*)"\s*\)').match(text, include.end())
        if not argument:
            raise ValueError(f"{path}: cannot tell what {text[include.start():].splitlines()[0]} includes")
        whole, before, after = argument.groups()
        names = [whole] if whole else [f"{before}{word}{after}" for word in sorted(set(re.findall(r"\w+", text)))]
        files = [file for name in names if (file := path.parent / name).is_file()]
        if not files:
            raise ValueError(f"{path}: no file for {argument[0]}")
        yield from files


# What can start the command after a declaration. Anything else continues it.
COMMAND = re.compile(
    r"\s*(?:\Z|@\[|#|deriving\s+instance\b|(?:abbrev|alias|attribute|axiom|class|def|elab|end|example|export|include|inductive"
    r"|initialize|instance|lemma|local|macro|macro_rules|meta|mutual|namespace|noncomputable|nonrec|notation|omit|opaque|open|partial"
    r"|private|protected|public|run_cmd|scoped|section|set_option|structure|syntax|theorem|universe|unsafe|variable)\b)"
)


def declares(text, source):
    """Whether `source` is all of a declaration in `text`, not just its start."""
    at = text.find(source)
    while at >= 0:
        end = at + len(source)
        if text[at - 1:at] in ("", "\n") and text[end:end + 1] in ("", "\n") and COMMAND.match(strip(text[end:])):
            return True
        at = text.find(source, at + 1)
    return False


def originals(module, tracked):
    """The committed files that hold a module's text: its own, or else those
    admin/prove copies it from. One it generates from Rust has none."""
    return sorted({lean_path(chain[0]) for chain in lineages(module, tracked)})


def edited(foundations, root=ROOT, tracked=None):
    """Why each of a theorem's `foundations` that this checkout no longer holds
    as recorded is stale, so that an edit voids its review before the next
    replay does. All that a foundation rests on is another, so their own texts
    suffice. Only the replay sees what changes a text's meaning from outside
    it, such as an `open`, or a module admin/prove generates from Rust."""
    if tracked is None:
        tracked = subprocess.check_output(["git", "ls-files", "proofs"], cwd=root, text=True).splitlines()
    tracked = set(tracked)

    @functools.cache
    def shared(text):
        return re.sub(rf"(?i:{'|'.join(TARGETS)})", "*", text)

    @functools.cache
    def texts(module):
        return [(root / path).read_text() for path in originals(module, tracked)]

    changed = {}
    for key, record in sorted(foundations.items()):
        module, _, name = key.partition(":")
        held = texts(module)
        if "original" in record:
            same = record["original"] == checksum(held)
        else:
            same = not held or any(declares(shared(text), shared(record["source"])) for text in held)
        if not same:
            changed[key] = "changed since the last replay"
        elif "rust" in record and record["rust"] != checksum(rust_binding(tuple(name.split(".")))):
            changed[key] = "speaks for Rust that changed since the last replay"
    return changed


def pin_originals(evidence, root=ROOT, tracked=None):
    """Where a copy differs from its original by more than its target's name,
    record the original files' digest, so that any edit to them voids it."""
    if tracked is None:
        tracked = subprocess.check_output(["git", "ls-files", "proofs"], cwd=root, text=True).splitlines()
    for e in evidence.values():
        for key in edited(e.get("foundations", {}), root, tracked):
            held = [(root / path).read_text() for path in originals(key.partition(":")[0], set(tracked))]
            e["foundations"][key]["original"] = checksum(held)


def source_path(sources, module):
    return Path(sources) / source_file(module)


def source_lines(sources, module, spans):
    """How many lines of a module some declarations' spans hold beyond comments."""
    merged = []
    for first, last in sorted(spans):
        if merged and first <= merged[-1][1]:
            merged[-1][1] = max(last, merged[-1][1])
        else:
            merged.append([first, last])
    return sum(bool(line.strip()) for span in merged for line in strip(source_text(sources, module, span)).split("\n"))


def source_text(sources, module, lines):
    """A declaration's own text, or none where Lean records no place for it."""
    if not lines:
        return ""
    return "\n".join(source_path(sources, module).read_text().split("\n")[lines[0] - 1:lines[1]])


def described(entries, reviews=HUMAN_REVIEWED_FOUNDATIONS):
    """What the replay must describe: each theorem behind a ✓, and each
    declaration a review names, in every target it may be copied to."""
    names = full_theorems(entries)
    for r in reviews:
        names.add(r.declaration)
        if (open_name := any_target(r.declaration)) != r.declaration:
            names.update(open_name.replace("*", t.lower(), 1) for t in TARGETS)
    return names


def replay_groups(directory, reviewed_modules, reviewed_axioms, reviews=HUMAN_REVIEWED_FOUNDATIONS, sources=ROOT / "proofs"):
    """Yield each replay group's graph. Groups reuse names, so never mix them."""
    for path in sorted(Path(directory).glob("*.jsonl")):
        contents = path.with_suffix(".declarations")
        rows = contents.read_text().splitlines() if contents.exists() else []
        with path.open() as stream:
            yield Graph(map(json.loads, stream), reviewed_modules, reviewed_axioms, map(json.loads, rows), reviews, sources)


def add_foundations(found, graph, theorems):
    """Collect each theorem's foundations from another group that replays it."""
    for theorem in theorems:
        if (name := tuple(theorem.split("."))) in graph.declarations:
            records = found.setdefault(theorem, {})
            for key, record in graph.foundations(name).items():
                if records.setdefault(key, record) != record:
                    raise ValueError(f"two replay groups disagree on {key}")


def foundations_of(graphs, theorems):
    """Each theorem's foundations, from every group that replays it."""
    found = {}
    for graph in graphs:
        add_foundations(found, graph, theorems)
    if missing := theorems - found.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    return found


def evidence_of(directory, roots, reviewed_modules, reviewed_axioms, declared=None, signing=frozenset(),
                reviews=HUMAN_REVIEWED_FOUNDATIONS, sources=ROOT / "proofs"):
    """What each pinned theorem rests on: its unaudited `blockers`, and the
    requirements its statement `assumes`, plus the modules whose definitions
    those statements name. Those in `signing` also list the `foundations` the
    maintainer must sign. `declared` collects every (module, name) replayed."""
    wanted = {tuple(n.split(".")): n for n in roots}
    blockers, statements, stated_modules, foundations = {}, {}, set(), {}
    for graph in replay_groups(directory, reviewed_modules, reviewed_axioms, reviews, sources):
        add_foundations(foundations, graph, signing)
        here = sorted(wanted.keys() & graph.declarations.keys())
        found, stated = graph.classify(here)
        stated_modules |= stated
        for name in here:
            blockers.setdefault(wanted[name], set()).update(found[name])
        for name, statement in graph.statements.items():
            if name not in wanted or statements.setdefault(wanted[name], statement) is not statement:
                raise ValueError(f"the kernel replay read an unpinned or second statement of {format_name(name)}")
        if declared is not None:
            declared.update((owner, name) for name, alternatives in graph.declarations.items()
                            for owner, kind, _, _ in alternatives if kind == "definition")
    if missing := roots - blockers.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    if missing := roots - statements.keys():
        raise ValueError(f"the kernel replay read no statement of {sorted(missing)}")
    outright = unconditional(statements)
    evidence = {
        root: {
            "blockers": sorted(blockers[root]),
            "assumes": assumptions(root, statements, outright),
            **({"foundations": dict(sorted(foundations[root].items()))} if root in signing else {}),
        }
        for root in sorted(roots)
    }
    return evidence, stated_modules


def unconditional(statements):
    """The pinned theorems that hold without a condition on their own variables,
    since a proof under one is not a proof for all of them."""
    return {name for name, s in statements.items() if not any(map(conditional, s["assumes"]))}


def assumptions(owner, statements, outright):
    """What it takes to accept all the theorem `owner` assumes, each noting the
    predicates its conclusion makes that condition `within`."""
    return deduplicate([
        r | ({"within": [format_name(p) for p in a["within"]]} if a.get("within") else {})
        for a in statements[owner]["assumes"] for r in requirements(a, statements, owner, outright)
    ])


def deduplicate(requirements):
    return [json.loads(r) for r in sorted({json.dumps(r, sort_keys=True) for r in requirements})]


def reach_dependencies(directory, roots, reviewed_modules, reviewed_axioms):
    """Report every blocker of each theorem root, by the name its evidence
    gives it, each with a path that demonstrates it."""
    result = {}
    for graph in replay_groups(directory, reviewed_modules, reviewed_axioms):
        for root in sorted(roots):
            if (name := tuple(root.split("."))) in graph.declarations:
                for blocker, finding in graph.paths(name).items():
                    current = result.setdefault(root, {}).get(blocker)
                    if current is None or (len(finding["path"]), finding["path"]) < (len(current["path"]), current["path"]):
                        result[root][blocker] = finding
                result.setdefault(root, {})
    if missing := roots - result.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    return result


def operands(e):
    """The subexpressions of one of kernel-replay.lean's expressions, whose
    first item is its kind, and how many binders each is under."""
    match e[0]:
        case "a":
            return [(e[1], 0), (e[2], 0)]
        case "l" | "p":
            return [(e[1], 0), (e[2], 1)]
        case "t":
            return [(e[1], 0), (e[2], 0), (e[3], 1)]
        case "j":
            return [(e[3], 0)]
        case _:
            return []


def covers(claim, assumption, exact):
    """Whether a pinned theorem's `claim` is `assumption` or a generalization.

    Both are kernel-replay.lean's expressions. A variable of the claim's own
    statement stands for anything, but one of the assumption's only for itself.
    Unless `exact`, a claim about a result, such as a new key's invariant,
    also covers the assumption where its argument depends on its variables."""
    if head(claim)[0] != "v" and head(claim) != head(assumption):
        return False
    bound = {}

    def has_variable(e):
        return e[0] == "v" or any(has_variable(x) for x, _ in operands(e))

    def same(c, a):
        if c[0] == "v":
            # It was bound first, so it cannot depend on what is bound within.
            return not escapes(a) and bound.setdefault(c[1], a) == a
        within, other = operands(c), operands(a)
        if c[0] != a[0] or not within:
            return c == a
        return (c[0] != "j" or c[1:3] == a[1:3]) and all(same(x, y) for (x, _), (y, _) in zip(within, other))

    def arguments(e):
        args = []
        while e[0] == "a":
            args.append(e[2])
            e = e[1]
        return e, args

    if exact:
        return same(claim, assumption)
    (_, claimed), (_, assumed) = arguments(claim), arguments(assumption)
    return head(claim)[0] != "v" and len(claimed) == len(assumed) and all(
        has_variable(c) or same(c, a) for c, a in zip(claimed, assumed)
    )


def head(e):
    while e[0] == "a":
        e = e[1]
    return e


def requirements(node, statements, owner, outright, within=None):
    """What it takes to accept one assumption of the theorem `owner`, all of it.

    A requirement names the assumption and `by`, the pinned theorems that
    prove it, and may have `parts`, requirements that suffice together. An
    assumption counts as proven in one of these ways:

    - it only restricts the theorem's variables, as a length's bound or a
      choice of algorithm does;
    - it says only what the machine and system return (`ENVIRONMENT`);
    - it restricts an input as `INPUT_PRECONDITIONS` reviewed;
    - one of the `unconditional` pinned theorems, `outright`, proves it;
    - it is an invariant of a value of rind's own type, such as a key, or a
      predicate that runs no code, and a pinned theorem establishes it,
      normally the value's constructor. Where `owner` only preserves it, as a
      hash's update does, any other theorem that establishes some case of it,
      such as the empty input's, starts it;
    - it only stands for assumptions that are each proven.

    Everything else stays open, with `by` empty: a claim about rind's code or
    one no variable of the theorem limits, whatever its name.
    """
    code = [tuple(c) for c in node["code"] if not of_environment(c)]
    if not node.get("carries") and (environmental(node) or selects(node["expr"])):
        return []
    predicate = node["predicate"] and tuple(node["predicate"])
    if predicate and not code and not node["closed"] and untargeted(predicate) in INPUT_PRECONDITIONS:
        return []
    by = {name for name in outright if any(covers(c, node["expr"], True) for c in statements[name]["concludes"])}
    # Only constructors make a value of rind's own type, so what each result
    # satisfies, every such value does. A routine's contract for one length,
    # say, is none for another, so `value` allows a number that the conclusion
    # runs no code on, such as the scalar a key holds, but none that it does.
    if predicate and not node["closed"] and (node["value"] or not code):
        def establishing(matches):
            return {name for name, s in statements.items()
                    if any(matches(c) and (name in outright or c not in s["concludes"]) for c in s["establishes"])}

        by |= establishing(lambda c: covers(c, node["expr"], False))
        if owner in by:
            by |= establishing(lambda c: head(c) == head(node["expr"])) - {owner}
    name = describe(node) if predicate or node.get("carries") else within or describe(node)
    result = {"assumption": name, "by": sorted(by)}
    if node["parts"] and not node.get("carries"):
        if predicate and invariant(node):
            return [result]
        parts = deduplicate([r for part in node["parts"] for r in requirements(part, statements, owner, outright, name)])
        # Only its parts can prove it where no theorem proves the whole.
        return [result | {"parts": parts}] if parts and by else parts
    # An equation or a bound on the theorem's inputs.
    if not (node.get("carries") or predicate or node["closed"] or code):
        return []
    return [result]


def environmental(node, narrows=True):
    """Whether an assumption says something of rind's environment and nothing else.

    A part that names nothing of rind's may only narrow what the environment
    returned, as `o = none` does under `∃ o, check = ok o`. Otherwise it could
    be false, which proves anything, as could a denial of what it returned. The
    `body` of a `∀` or an implication must pass by itself, and narrow nothing,
    since that could limit what the `∀` ranges over. Any other binder may hide a
    second claim, as a subtype's does."""
    if parts := node["parts"]:
        met = [environmental(p, narrows) for p in parts]
        return any(met) and all(m or (narrows and not p["claims"] and escapes(p["expr"])) for m, p in zip(met, parts))
    denies = {("False",), ("Not",)} & {tuple(c) for c in constants(node["expr"])}
    if not node["claims"] or denies or not all(map(of_environment, node["claims"])):
        return False
    return environmental(node["body"], False) if "body" in node else not binds(node["expr"])


def selects(e):
    """Whether an assumption is `True`, or only gives a variable of the theorem
    a named value, as `algorithm = AES_128_GCM` does, which says nothing of it."""
    match e:
        case ["c", ["True"], []]:
            return True
        case ["a", ["a", ["a", ["c", ["Eq"], _], _], ["v", _]], ["c", _, _]]:
            return True
        case ["a", ["a", ["a", ["c", ["Eq"], _], _], ["c", _, _]], ["v", _]]:
            return True
    return False


def escapes(e, depth=0):
    """Whether an expression mentions a variable bound outside it but within its assumption."""
    return e[0] == "b" and e[1] >= depth or any(escapes(x, depth + under) for x, under in operands(e))


def binds(e):
    """Whether an expression binds a variable anywhere."""
    return any(under or binds(x) for x, under in operands(e))


def conditional(node):
    """Whether an assumption limits the theorem's variables, other than by its
    environment. One `within` a predicate the theorem concludes is part of what
    that predicate says, as the lengths a routine's contract admits are."""
    return "within" not in node and not node["closed"] and not environmental(node)


def invariant(node):
    """Whether an assumption constrains the theorem's data, beyond what its
    environment and the code it runs decide."""
    if node["parts"]:
        return any(map(invariant, node["parts"]))
    claims = [c for c in node["claims"] if not of_environment(c)]
    return bool(claims) and not node["closed"] and not node["code"]


def describe(node):
    """Name an assumption by its predicate, or else by the code or constants it is about."""
    if node.get("carries"):
        return "data carrying " + ", ".join(sorted({format_name(c) for c in node["carries"]}))
    if node["predicate"]:
        return format_name(node["predicate"])
    about = sorted({format_name(c) for c in node["code"] or node["claims"] or constants(node["expr"])}) or ["nothing"]
    return f"a claim about {about[0]}" + (f" and {len(about) - 1} more" if about[1:] else "")


def constants(e):
    """The constants an expression names."""
    return [e[1]] if e[0] == "c" else [c for x, _ in operands(e) for c in constants(x)]


def open_assumptions(theorems, evidence):
    """The assumptions of an entry's pinned `theorems` that none of them
    proves, by theorem. A proof counts only once its own assumptions are
    proven, so two theorems cannot vouch for each other. A condition `within`
    a predicate that a theorem concludes is met where another theorem assumes
    that predicate: Lean checked that its proof meets the condition at every
    use. Nothing else pinned shows that a caller does."""
    closed = set()

    def named(requirements):
        return [x for r in requirements for x in [r, *named(r.get("parts", []))]]

    used = {(r["assumption"], t) for user in theorems for r in named(evidence[user]["assumes"])
            for t in r["by"] if t != user}

    def assumed(t):
        return [r for r in evidence[t]["assumes"] if used.isdisjoint((p, t) for p in r.get("within", []))]

    def met(r):
        return not closed.isdisjoint(r["by"]) or ("parts" in r and all(map(met, r["parts"])))

    def unmet(r):
        if met(r):
            return []
        return [x for p in r.get("parts", []) for x in unmet(p)] or [r["assumption"]]

    while new := {t for t in theorems if t not in closed and all(map(met, assumed(t)))}:
        closed |= new
    return {t: sorted({x for r in assumed(t) for x in unmet(r)}) for t in theorems if t not in closed}


def theorem_roots(entries):
    """Require unescaped, qualified constants, preserving Lean name boundaries."""
    roots = set()
    for i, entry in enumerate(entries, 1):
        if entry["library"] != "rind":
            if "theorems" in entry:
                raise ValueError(f"entry {i}: only rind proofs take theorems")
            continue
        names = entry.get("theorems")
        if not isinstance(names, list) or not names or not all(
            isinstance(n, str) and re.fullmatch(r"(?:rind|Rind)(?:\.[A-Za-z_][A-Za-z_0-9']*)+", n)
            for n in names
        ) or len(set(names)) != len(names):
            raise ValueError(f"entry {i}: expected distinct, fully qualified Lean theorems")
        roots.update(names)
    return roots


def locked(packages, edge):
    """Resolve a Cargo.lock edge, `name [version [(source)]]`, to exactly one package."""
    match = re.fullmatch(r"(\S+)(?: (\S+)(?: \((.+)\))?)?", edge)
    if not match:
        raise ValueError(f"Cargo.lock: malformed dependency {edge!r}")
    name, version, source = match.groups()
    found = [p for p in packages if p["name"] == name and version in (None, p["version"])
             and source in (None, p.get("source"))]
    if len(found) != 1:
        raise ValueError(f"Cargo.lock: dependency {edge!r} matches {len(found)} packages")
    return found[0]


def translated_crates():
    """Name the crates whose items admin/prove's Charon `--include` arguments translate."""
    names = set()
    for arg in re.findall(r"--include\s+('[^']*'|\S+)", (ROOT / "admin/prove").read_text()):
        names.update(re.findall(r"(?<![:\w])([a-z_][a-z_0-9]*)::", arg))
    return names - {"crate", "core", "alloc", "std"}


def cargo_inputs(manifest=None, lock=None):
    """Pin the library's manifest and the locked crates its translations read.

    These are rind's direct dependencies, whose items it names, and the
    dependencies of theirs whose items admin/prove translates, such as subtle's
    behind curve25519-dalek. The rest of the closure holds crates no translated
    target builds, such as wasm-bindgen behind getrandom; the kernel replay
    key, over the generated translations, covers whatever of it reaches them.
    Release versions and dev-only crates stay out. The texts default to this
    checkout's, and admin/lean-modules passes its base's.
    """
    manifest = tomllib.loads((ROOT / "rind/Cargo.toml").read_text() if manifest is None else manifest)
    tables = [manifest, *manifest.get("target", {}).values()]
    deps = {spec.get("package", name) if isinstance(spec, dict) else name
            for table in tables for kind in ("dependencies", "build-dependencies")
            for name, spec in table.get(kind, {}).items()}
    for table in tables:
        table.pop("dev-dependencies", None)
    manifest["package"].pop("version")
    packages = tomllib.loads((ROOT / "Cargo.lock").read_text() if lock is None else lock)["package"]
    rind = locked([p for p in packages if "source" not in p], "rind")
    # Cargo.lock lists dev-dependencies alongside the rest.
    direct = [p for p in (locked(packages, e) for e in rind.get("dependencies", [])) if p["name"] in deps]
    if {p["name"] for p in direct} != deps:
        raise ValueError("Cargo.lock does not cover rind's dependencies")
    crates = {p["name"].replace("-", "_") for p in direct}
    for ident in sorted(translated_crates() - crates):
        found = {(p["name"], p["version"]): p for d in direct for e in d.get("dependencies", [])
                 if (p := locked(packages, e))["name"].replace("-", "_") == ident}
        if len(found) != 1:
            raise ValueError(f"admin/prove translates {ident}, which {len(found)} locked "
                             "dependencies of rind's dependencies provide")
        direct.extend(found.values())
    fields = ("name", "version", "source", "checksum")
    pinned = {(p["name"], p["version"]): {k: p.get(k) for k in fields} for p in direct}
    return manifest, [pinned[k] for k in sorted(pinned)]


def checksum(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


# Prose that nothing the Lean job runs reads. `lean_proof_files` in admin/prove
# and prove.yml's push paths leave out the same files, which
# admin/proof-docs-test checks. Name each path: admin/prove reads other Markdown,
# such as proofs/elliptic-curve/RIND.md.
PROOF_DOCS = ("proofs/README.md", "proofs/docs/*.md", "proofs/ledger/*.md")


# The files the evidence fingerprint covers, which admin/lean-modules also holds
# a scoped run to.
INPUT_PATHSPECS = (
    "proofs", "admin/lean_*.py", "admin/lean-reviewed", "admin/lean-modules", "admin/lean-translations",
    "admin/olean-audit.lean", "admin/tcb-allowlist", "admin/prove", "admin/lean-copies", "admin/limb32-proof", "admin/prove-bytes", "admin/kernel-replay*",
    "admin/check-bv-lrat*", "admin/ledger", "admin/hol-axioms*", "admin/s2n_fork.py", "admin/proof-quotes",
    "admin/import-*", "admin/*vectors.rs", "admin/check-quote.sh", "admin/check-hand-model-quotes", "admin/assembly-wrapper-bindings",
    "admin/wrapper-abi", "admin/drop-glue*", "admin/linked-words", "admin/dalek-closure", "admin/vg-*",
    "admin/translation-cache.sh", "rind/src", "rind/build.rs", "thirdparty/s2n-bignum",
    *(f":(exclude){doc}" for doc in PROOF_DOCS),
)


def input_paths():
    """List the files the evidence fingerprint covers."""
    paths = subprocess.check_output([
        "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *INPUT_PATHSPECS,
    ], cwd=ROOT)
    return sorted(paths.decode().split("\0")[:-1])


def input_digest(roots, *, pass_key=False):
    """Fingerprint the translations' sources and the proofs, apart from the replay verdicts.

    The proof shell (flake.nix and flake.lock) stays out, since the replay key
    hashes its derivation alongside the generated translations.
    """
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())
    inputs = [sorted(roots), cargo_inputs(), workspace["workspace"]["package"]]
    for name in input_paths():
        # The CI pass hashes the scoped driver separately. Keep strict evidence
        # and the replay's before/after check bound to the entire checkout.
        if pass_key and name in ("admin/prove", "proofs/hol-light/objects.txt"):
            continue
        with (ROOT / name).open("rb") as f:
            inputs.append((name, hashlib.file_digest(f, "sha256").hexdigest()))
    return checksum(inputs)


def read_summary(roots, *, check_inputs=True, path=None):
    """Fail closed on a missing, malformed, or tampered summary in offline reports.

    When `check_inputs` is True, also require the whole-tree `input_digest(roots)`
    to match (used for report refreshes and `--strict-lean`). PR-tier `just ci`
    checks pass `check_inputs=False` so ordinary Rust/proof/script PRs validate
    structure, checksum, root set, and marks without running a full Lean replay.
    """
    path = SUMMARY if path is None else path
    summary = json.loads(path.read_text())
    evidence = summary.get("theorems") if isinstance(summary, dict) else None
    inputs = summary.get("inputs") if isinstance(summary, dict) else None
    records = summary.get("foundations", {}) if isinstance(summary, dict) else None
    if (
        not isinstance(evidence, dict)
        or not isinstance(inputs, str)
        or not re.fullmatch(r"[0-9a-f]{64}", inputs)
        or not isinstance(records, dict)
        or summary.get("checksum") != checksum([inputs, evidence, *([records] if records else [])])
        or evidence.keys() != roots
        or not all(map(valid_evidence, evidence.values()))
        or not all(map(valid_record, records.values()))
        or {k for e in evidence.values() for k in e.get("foundations", [])} != records.keys()
    ):
        raise ValueError(f"{path}: invalid Lean evidence, run admin/prove lean")
    if check_inputs and inputs != input_digest(roots):
        raise ValueError(f"{path}: stale Lean evidence, proof inputs differ from this checkout. Run admin/prove lean")
    return {
        name: e | {"foundations": {k: records[k] for k in e["foundations"]}} if "foundations" in e else e
        for name, e in evidence.items()
    }


def valid_evidence(e):
    """Whether a theorem's evidence has the shape `evidence_of` writes."""
    def names(x):
        return isinstance(x, list) and all(isinstance(n, str) and n.strip() for n in x)

    def assumed(r):
        return (
            isinstance(r, dict) and r.keys() <= {"assumption", "by", "parts", "within"} and names([r.get("assumption")])
            and names(r.get("by")) and names(r.get("within", [])) and isinstance(r.get("parts", []), list) and all(map(assumed, r.get("parts", [])))
        )

    return (
        isinstance(e, dict) and e.keys() - {"foundations"} == {"blockers", "assumes"} and names(e["blockers"])
        and isinstance(e["assumes"], list) and all(map(assumed, e["assumes"])) and names(e.get("foundations", []))
    )


def valid_record(r):
    """Whether a foundation's record has the shape `Graph.record` writes."""
    return (
        isinstance(r, dict) and r.keys() - {"original", "refused", "rust"} == {"axiom", "lines", "sha256", "source"}
        and isinstance(r["axiom"], bool) and type(r["lines"]) is int and isinstance(r["source"], str)
        and isinstance(r.get("refused", ""), str)
        and all(isinstance(d, str) and re.fullmatch(r"[0-9a-f]{64}", d) for d in (r["sha256"], r.get("rust", "0" * 64), r.get("original", "0" * 64)))
    )


def summarize(directory, roots, signing):
    """The evidence for every root, refusing a review nothing needs."""
    modules = reviewed_modules()
    declared = set()
    evidence, stated = evidence_of(directory, roots, modules, audited_axioms(), declared, signing)
    # A stale entry would pre-approve whatever module later takes its name.
    if stale := sorted(".".join(m) for m in modules - stated):
        raise ValueError(f"admin/lean-reviewed names modules no pinned theorem's statement rests on: {stale}")
    if stale := sorted(untargeted_unused(declared)):
        raise ValueError(f"admin/lean_foundations.py names definitions the kernel replay never declares: {stale}")
    check_inventory(modules)
    check_declared(declared)
    pin_originals(evidence)
    return evidence


def untargeted_unused(declared):
    """The environment and input preconditions no replayed definition is."""
    names = {untargeted(name) for _, name in declared}
    # A translation family, as of_environment reads one, may alone declare it.
    names |= {name.partition(".")[2] for name in names}
    return (ENVIRONMENT | INPUT_PRECONDITIONS.keys()) - names


def summary_text(inputs, evidence):
    """The summary's JSON, one theorem or foundation a line, so a refresh shows
    which changed. Theorems share foundations, so each is written once."""
    records = {k: r for e in evidence.values() for k, r in e.get("foundations", {}).items()}
    evidence = {n: e | {"foundations": sorted(e["foundations"])} if "foundations" in e else e for n, e in evidence.items()}

    def section(title, rows):
        lines = ",\n".join(f"    {json.dumps(name)}: {json.dumps(row, sort_keys=True)}" for name, row in sorted(rows.items()))
        return f'  "{title}": {{\n{lines}\n  }}'

    sections = [section("foundations", records)] if records else []
    signed = checksum([inputs, evidence, *([records] if records else [])])
    return (f'{{\n  "checksum": "{signed}",\n'
            + "".join(f"{x},\n" for x in sections)
            + f'  "inputs": "{inputs}",\n{section("theorems", evidence)}\n}}\n')


def write_summary(directory, roots, expected, evidence, *, strict_inputs):
    """Leave the verified artifact even when the checked-in copy is current."""
    body = summary_text(expected, evidence)
    output = Path(directory).parent / SUMMARY.name
    output.write_text(body)
    existing = None
    if SUMMARY.exists():
        try:
            existing = read_summary(roots, check_inputs=strict_inputs)
        except (ValueError, OSError):
            existing = None
    if existing != evidence or (strict_inputs and SUMMARY.read_text() != body):
        sys.exit(f"{SUMMARY} differs from replay, review and copy {output} into benchmarks/")
    if SUMMARY.read_text() != body:
        print(
            f"lean_dependencies: all {len(evidence)} theorem verdicts match {SUMMARY} "
            f"(inputs digest moved; updated copy written to {output})",
            file=sys.stderr,
        )


if __name__ == "__main__":
    with (ROOT / "benchmarks/verified.toml").open("rb") as inventory:
        entries = tomllib.load(inventory)["verified"]
    roots = theorem_roots(entries)
    signing = full_theorems(entries) - AWAITING_HUMAN_REVIEW
    if sys.argv[1:] in (["--inputs"], ["--pass-inputs"]):
        print(input_digest(roots, pass_key=sys.argv[1] == "--pass-inputs"))
        sys.exit()
    if sys.argv[1:] == ["--roots"]:
        print(*sorted(roots), sep="\n")
        sys.exit()
    if sys.argv[1:] == ["--described"]:
        print(*sorted(described(entries)), sep="\n")
        sys.exit()
    argv = sys.argv[1:]
    if argv and argv[0] == "--foundations":
        # What to sign for some theorems, by default each a ✓ rests on.
        if len(argv) < 2:
            sys.exit("--foundations requires a dependencies directory")
        theorems = {a for a in argv[2:] if a != "--json"} or full_theorems(entries)
        if unknown := theorems - described(entries):
            sys.exit(f"the replay describes only what a ✓ claims, not {', '.join(sorted(unknown))}")
        found = foundations_of(replay_groups(argv[1], reviewed_modules(), audited_axioms()), theorems)
        users = defaultdict(list)
        for theorem, records in sorted(found.items()):
            for key in records:
                users[key].append(theorem)
        records = {k: r for rs in found.values() for k, r in rs.items()}
        missing = unsigned(records)
        if "--json" in argv:
            print(json.dumps({k: records[k] | {"signed": k not in missing, "theorems": users[k]} for k in sorted(records)}, indent=2))
        else:
            for key in sorted(records):
                r = records[key]
                print(f"{r['sha256']} {r['lines']:4} {key} {missing.get(key, 'is signed')}")
            print(f"{len(missing)} of {len(records)} foundations unsigned", file=sys.stderr)
        sys.exit()
    if argv and argv[0] == "--reach":
        if len(argv) < 2:
            sys.exit("--reach requires a dependencies directory")
        directory = Path(argv[1])
        json_output = "--json" in argv[2:]
        all_roots = "--all" in argv[2:]
        invalid = [arg for arg in argv[2:] if arg.startswith("--") and arg not in ("--json", "--all")]
        if invalid:
            sys.exit(f"unknown --reach option(s): {', '.join(invalid)}")
        requested = [arg for arg in argv[2:] if not arg.startswith("--")]
        selected = roots if all_roots or not requested else set(requested)
        unknown = selected - roots
        if unknown:
            sys.exit(f"unknown theorem root(s): {', '.join(sorted(unknown))}")
        report = reach_dependencies(directory, selected, reviewed_modules(), audited_axioms())
        if json_output:
            print(json.dumps(report, indent=2, sort_keys=True))
        else:
            for root in sorted(report):
                print(root)
                for blocker, finding in sorted(report[root].items()):
                    print(f"  {blocker}: {finding['declaration']}")
                    print(f"    path: {' -> '.join(finding['path'])}")
        sys.exit()
    strict_inputs = False
    if argv and argv[0] == "--strict-inputs":
        strict_inputs = True
        argv = argv[1:]
    directory, expected = argv
    evidence = summarize(Path(directory), roots, signing)
    if input_digest(roots) != expected:
        sys.exit("Lean proof inputs changed during replay, rerun admin/prove lean")
    # Only a complete run writes this receipt, and only stable inputs can seal it.
    receipt = Path(directory).parent / "receipt"
    if receipt.exists():
        receipt.replace(receipt.with_name("checked"))
    write_summary(directory, roots, expected, evidence, strict_inputs=strict_inputs)
