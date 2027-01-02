"""Classify what each pinned theorem rests on, from the kernel replay's dependency graph."""

from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
import functools
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
from typing import NamedTuple

from verified import load as load_verified_inventory

import lean_copies
from lean_axioms import STANDARD, load_allowed
from lean_foundations import (
    AXIOM_CATEGORY_BY_ID,
    ENVIRONMENT,
    INPUT_PRECONDITIONS,
    TARGETS,
    TRUST_FOOTNOTE_BY_ID,
    TRUST_FOOTNOTE_ORDER,
    check_declared,
    check_inventory,
    committed_files,
    committed,
    copied,
    lean_path,
    lineages,
    module_trust_tags,
    module_upstream,
    of_environment,
    pinned_upstream,
    quoted_axiom_sources,
    shown,
    STATED_DEFINITIONS,
    declares,
    stated_lines,
    unclassified,
    unlisted,
    untargeted,
    within,
    listed_in,
    OMITTED_FROM_COPIES,
)
from lean_source import strip
from prove_lib import manifest as extraction
from s2n_fork import changed_files, forked


ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / "benchmarks/lean-proofs"
# What a blocker for an unclassified module starts with.
UNCLASSIFIED = "unclassified module "
# And for a definition `admin/lean-stated` does not list.
UNLISTED = "unlisted definition "
# Toolchain libraries and upstream mathematics and Rust semantics pinned by Lake.
UPSTREAM = {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aeneas", "AeneasMeta", "Aesop"}
GITHUB_URL = re.compile(r"https://github\.com/[^\s),>\"']+")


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


@functools.cache
def s2n_fork_changed():
    changed, _ = changed_files((ROOT / "thirdparty/s2n-bignum/RIND.md").read_text())
    return changed


@functools.cache
def allowed_axioms_set():
    return load_allowed(ROOT / "proofs/allowed-axioms.jsonl")


# Where proofs/ holds the modules that admin/prove writes.
GENERATED = f"{lean_copies.OVERLAY.removeprefix('proofs/')}/"


def source_file(module):
    """A module's source under proofs/, whose lakefile gives each library's root."""
    if ".".join(map(str, module)) in lean_copies.manifest().generated:
        return f"{GENERATED}{'/'.join(map(str, module))}.lean"
    root = {
        "ArmPilot": "verified-garbage/",
        "AvxIfma": "verified-garbage/",
        "Cosim": "verified-garbage/",
        "VerifiedGarbage": "verified-garbage/",
        "VgOwned": "verified-garbage/",
        "RindIsa": "verified-garbage/",
    }.get(module[0], "")
    return f"{root}{'/'.join(map(str, module))}.lean"


@functools.cache
def local_modules():
    """Module names supplied by the root Lake workspace and path libraries."""
    root = ROOT / "proofs"
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    packages = [(root, lake)]
    for req in lake.get("require", []):
        if "path" in req:
            path = root / req["path"]
            packages.append((path, tomllib.loads((path / "lakefile.toml").read_text())))
    found = set()
    for base, package in packages:
        for library in package.get("lean_lib", []):
            source = base / library.get("srcDir", ".")
            if not source.is_dir():
                continue
            for path in source.rglob("*.lean"):
                rel = path.relative_to(source).with_suffix("")
                found.add(tuple(rel.parts))
    return frozenset(found)


def upstream(module):
    """Whether `module` is a source file from a pinned library."""
    if module[0] in UPSTREAM:
        return True
    if module in local_modules():
        return False
    if module[0] not in pinned_upstream():
        return False
    package = ROOT / "proofs/.lake/packages" / module[0]
    candidates = (
        package.joinpath(*module).with_suffix(".lean"),
        package.joinpath(*module[1:]).with_suffix(".lean"),
    )
    return any(path.is_file() for path in candidates)


def classify_axiom(owner, name, hol_entries=None, changed=None, quoted=None):
    """Classify one non-standard Lean axiom into (category, trust_tags,
    upstream_names, upstream_ref), or None for one of no known kind."""
    hol_entries = hol_axioms() if hol_entries is None else hol_entries
    changed = s2n_fork_changed() if changed is None else changed
    quoted = quoted_axiom_sources() if quoted is None else quoted

    if len(name) == 4 and name[0] == "rind" and name[2] in ("sysv_x86_64_call", "aapcs64_call"):
        return "abi-call", {"abi"}, set(), ""

    if (owner, name) in quoted:
        source_kind, rust_path = quoted[owner, name]
        up = {
            "fiat-crypto": {"fiat-crypto"},
            "vale": {"HACL* and Vale"},
            "saw": {"aws-lc-verification"},
            "nsym": {"aws-lc-verification"},
        }[source_kind]
        return "quoted-upstream", set(), up, f"{source_kind} ({rust_path})"

    if entry := hol_entries.get(name):
        file = entry.get("file", "")
        is_forked = not entry.get("rind") and forked(entry, changed)
        if entry.get("rind") or is_forked:
            if is_forked:
                return "rind-hol", {"rind-hol"}, {"HOL Light", "s2n-bignum"}, f"thirdparty/s2n-bignum/{file}"
            return "rind-hol", {"rind-hol"}, {"HOL Light"}, f"proofs/hol-light/{file}"
        if entry.get("session") == "mlkem_native" or "mlkem-native" in file or "mlkem_native" in file:
            return "upstream-hol", set(), {"HOL Light", "mlkem-native"}, f"mlkem-native: {file} ({entry.get('theorem', '')})"
        return "upstream-hol", set(), {"HOL Light", "s2n-bignum"}, f"s2n-bignum: {file} ({entry.get('theorem', '')})"

    return None


def source_path(sources, module):
    return Path(sources) / source_file(module)


@functools.cache
def _read_lines(path_str):
    return Path(path_str).read_text(encoding="utf-8").splitlines()


def declaration_line(text: str, kind: str, name: str, rename=lambda n: n) -> int:
    """The 1-based line where Lean source declares the theorem or axiom `name`,
    once `rename` makes a template's names its copy's."""
    kw = "axiom" if kind == "axiom" else "(?:theorem|lemma)"
    prefix = r"(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|nonrec)\s+)*"
    head = re.compile(rf"^{prefix}{kw}\s+([\w.'«»!?]+)")
    scope, found = [], []
    for i, line in enumerate(strip(text, keep_lines=True).splitlines(), 1):
        if m := re.match(rf"^{prefix}(namespace|section)\b\s*([\w.']*)", line):
            scope.append(m[2] if m[1] == "namespace" else "")
        elif re.match(r"^end\b", line) and scope:
            scope.pop()
        elif (m := head.match(line)) and rename(".".join([*filter(None, scope), m[1]])) == name:
            found.append(i)
    if len(found) != 1:
        raise ValueError(f"the source declares {name} {len(found)} times")
    return found[0]


@functools.cache
def committed_line(module: str, kind: str, name: str) -> int | None:
    """The line of a declaration in its committed source, or None if that is
    generated rather than committed."""
    chains = lineages(module, committed())
    if not chains:
        return None
    text = (ROOT / lean_path(chains[0][0])).read_text(encoding="utf-8")
    return declaration_line(text, kind, name, lambda n: copied(n, chains[0]))


def extract_docstring_url(lines_list: list[str], decl_line: int) -> str:
    """Extract the first pinned GitHub URL from a `/-- ... -/` docstring
    immediately preceding `decl_line` (1-based), if any."""
    idx = decl_line - 2
    while idx >= 0 and (
        not lines_list[idx].strip()
        or lines_list[idx].lstrip().startswith(("@[", "set_option "))
    ):
        idx -= 1
    if idx < 0 or not lines_list[idx].rstrip().endswith("-/"):
        return ""
    start = idx
    while start >= 0 and "/--" not in lines_list[start]:
        start -= 1
    if start < 0:
        return ""
    doc = "\n".join(lines_list[start : idx + 1])
    if m := GITHUB_URL.search(doc):
        return m[0].rstrip(".")
    return ""


_DECL_HEAD = re.compile(r"^\s*(?:@\[[^\]]*\]\s+)*(?:(?:private|protected|public|noncomputable|nonrec)\s+)*(?:axiom|theorem|lemma)\b")


def resolve_committed(owner: tuple, name: tuple, kind: str, place, sources: Path, tracked: frozenset[str]):
    """Return `(committed_file, source_text, own_lines, doc_url)` for a local
    axiom or theorem declaration. No line number, which an unrelated edit moves:
    `committed_line` finds it."""
    rel = source_file(owner)
    src_path = Path(sources) / rel
    mod_str = format_name(owner)
    text_lines = _read_lines(str(src_path)) if src_path.is_file() else []

    if place and isinstance(place, list) and len(place) >= 2 and text_lines:
        first, last = int(place[0]), int(place[1])
        # Lean's declaration range can include a leading `/-- ... -/` docstring,
        # `@[...]` attributes, or `set_option ... in` prefixes. Advance to the
        # declaration header line so `#L<line>` and statement extraction start
        # cleanly at `axiom`/`theorem`/`lemma`.
        decl_first = first
        while decl_first <= last:
            s = text_lines[decl_first - 1].lstrip()
            if s.startswith("/--"):
                while decl_first <= last and "-/" not in text_lines[decl_first - 1]:
                    decl_first += 1
                decl_first += 1
            elif not s or s.startswith("--"):
                decl_first += 1
            elif _DECL_HEAD.match(text_lines[decl_first - 1]):
                break
            elif s.startswith(("@[", "set_option ", "attribute ")):
                decl_first += 1
            else:
                break
        if decl_first > last:
            decl_first = first
        src_text = "\n".join(text_lines[decl_first - 1 : last])
        doc_url = extract_docstring_url(text_lines, decl_first)
    else:
        src_text = doc_url = ""

    chains = lineages(mod_str, tracked) if rel.startswith(GENERATED) else ()
    committed_file = lean_path(chains[0][0]) if chains else f"proofs/{rel}"
    own_lines = sum(bool(line.strip()) for line in strip(src_text).splitlines()) if src_text else 0
    return committed_file, src_text, own_lines, doc_url


class Graph:
    """One replay group's declarations, walked the way a theorem trusts them.

    The kernel checked every proof, so a theorem rests on:
    - stated: everything a pinned theorem's statement or a reached axiom's
      statement names, through every definition's type and body.
    - proven: everything only a checked proof uses. Definitions and lemmas
      here are free, while reached axioms are tracked (and their statements
      visited as stated). `bv_decide` axioms are rechecked by `cake_lpr`
      against plain Lean-library data, so they add no axiom record.

    A `blockers` entry is emitted for an axiom outside `STANDARD` and
    `proofs/allowed-axioms.jsonl` (defense in depth alongside kernel-replay) or
    of no known kind, and for a stated module or definition nobody has
    classified, whose footnotes would otherwise be missing without a word.
    Every non-upstream trust-base dependency is recorded in `trust` footnotes,
    and every reached non-standard axiom in `axioms`.
    """

    def __init__(self, rows, allowed_axioms=None, locations=(), sources=ROOT / "proofs",
                 hol_entries=None, fork_changed=None, quoted=None, tracked=None):
        self.allowed_axioms = allowed_axioms_set() if allowed_axioms is None else allowed_axioms
        self.sources = Path(sources)
        self.hol_entries = hol_axioms() if hol_entries is None else hol_entries
        self.fork_changed = s2n_fork_changed() if fork_changed is None else fork_changed
        self.quoted = quoted_axiom_sources() if quoted is None else quoted
        self.tracked = committed() if tracked is None else tracked

        self.locations = {}
        for owner, parts, place in locations:
            self.locations[tuple(owner), tuple(parts)] = place

        self.declarations = defaultdict(list)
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

    def kind_of(self, owner, name):
        return classify_axiom(owner, name, self.hol_entries, self.fork_changed, self.quoted)

    def blockers(self, name, stated):
        """Axioms not permitted or of no known kind, and definitions a statement
        rests on that `admin/lean_foundations.py` does not classify."""
        for owner, kind, _, _ in self.declarations[name]:
            if kind == "axiom" and name not in STANDARD and (name not in self.allowed_axioms or self.kind_of(owner, name) is None):
                yield owner, f"{format_name(owner)}:{format_name(name)}"
            elif kind == "definition" and stated and not upstream(owner) and unclassified(owner, name):
                yield owner, f"{UNCLASSIFIED}{format_name(owner)}"
            elif kind == "definition" and stated and unlisted(owner, name):
                yield owner, f"{UNLISTED}{format_name(owner)}:{declares(name)}"

    def successors(self, name, stated):
        """What a declaration visited one way leads to, and how that is visited."""
        for _, kind, types, bodies in self.declarations[name]:
            statement = stated or kind == "axiom"
            for dep in types:
                yield dep, statement
            for dep in bodies:
                yield dep, stated and kind == "definition"

    def trust_sources(self, name, stated):
        """Each trust footnote that a declaration visited one way triggers, with
        what it discloses: a file of this repository, as `path`, or one of its
        declarations, as `path:name`. An instruction model is disclosed by file."""
        for owner, kind, _, _ in self.declarations[name]:
            axiom = kind == "axiom" and name not in STANDARD
            if not (stated or axiom):
                continue
            rel = source_file(owner)
            chains = lineages(format_name(owner), self.tracked) if rel.startswith(GENERATED) else ()
            files = {lean_path(chain[0]) for chain in chains} or {f"proofs/{rel}"}
            tags = module_trust_tags(owner, name, kind, f"proofs/{rel.removeprefix(GENERATED)}")
            for tag in tags:
                named = axiom or tag in ("rind-spec", "hand-model")
                yield from ((tag, f"{file}:{declares(name)}" if named else file) for file in files)
            if axiom and (known := self.kind_of(owner, name)):
                _, axiom_tags, _, reference = known
                for tag in axiom_tags - tags:
                    # A HOL Light axiom's Lean file is generated from the proof.
                    yield from [(tag, reference)] if tag == "rind-hol" else ((tag, f"{file}:{declares(name)}") for file in files)

    def start(self, root):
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

    def axiom_record(self, owner, name):
        """Metadata record for one non-standard Lean axiom."""
        key = f"{format_name(owner)}:{format_name(name)}"
        category, _, _, default_upstream = self.kind_of(owner, name)
        place = self.locations.get((owner, name))
        committed_file, src_text, own_lines, doc_url = resolve_committed(
            owner, name, "axiom", place, self.sources, self.tracked
        )
        upstream_ref = doc_url or default_upstream
        record = {
            "category": category,
            "file": committed_file,
            "lines": own_lines,
            "source": src_text,
        }
        if upstream_ref:
            record["upstream"] = upstream_ref
        return key, record

    def root_location(self, root):
        """`[module, committed_file]` for a pinned theorem root."""
        owner = self.declarations[root][0][0]
        place = self.locations.get((owner, root))
        committed_file, *_ = resolve_committed(
            owner, root, "theorem", place, self.sources, self.tracked
        )
        return [format_name(owner), committed_file]

    def classify(self, roots):
        """Propagate blockers, axioms, trust footnotes' sources, and upstream
        foundations in one fixed-point pass over the dependency graph."""
        order = self.visit(roots)
        # Most declarations reach the same few sets, each of thousands of bits.
        shared = {}
        blocker_idx, axiom_idx, trust_idx, up_idx = {}, {}, {}, {}
        axiom_records = {}
        b_reach, a_reach, t_reach, u_reach = {}, {}, {}, {}

        def bit(table, item):
            return 1 << table.setdefault(item, len(table))

        for name, stated in order:
            bm = am = tm = um = 0
            for _, reason in self.blockers(name, stated):
                bm |= bit(blocker_idx, reason)
            for owner, kind, _, _ in self.declarations[name]:
                if kind == "axiom" and name not in STANDARD and (known := self.kind_of(owner, name)):
                    key = f"{format_name(owner)}:{format_name(name)}"
                    am |= bit(axiom_idx, key)
                    if key not in axiom_records:
                        axiom_records[key] = self.axiom_record(owner, name)[1]
                    for up in known[2]:
                        um |= bit(up_idx, up)
                if stated or (kind == "axiom" and name not in STANDARD):
                    for up in module_upstream(owner):
                        um |= bit(up_idx, up)
            for source in self.trust_sources(name, stated):
                tm |= bit(trust_idx, source)
            b_reach[name, stated] = bm
            a_reach[name, stated] = am
            t_reach[name, stated] = shared.setdefault(tm, tm)
            u_reach[name, stated] = um

        changed = True
        while changed:
            changed = False
            for node in order:
                bm, am, tm, um = b_reach[node], a_reach[node], t_reach[node], u_reach[node]
                for dep in self.successors(*node):
                    bm |= b_reach[dep]
                    am |= a_reach[dep]
                    tm |= t_reach[dep]
                    um |= u_reach[dep]
                if bm != b_reach[node] or am != a_reach[node] or tm != t_reach[node] or um != u_reach[node]:
                    b_reach[node], a_reach[node], t_reach[node], u_reach[node] = bm, am, shared.setdefault(tm, tm), um
                    changed = True

        def unpack(index, reach):
            names = sorted(index)
            return {root: [n for n in names if reach[self.start(root)] >> index[n] & 1] for root in roots}

        return (
            unpack(blocker_idx, b_reach),
            unpack(axiom_idx, a_reach),
            {root: by_footnote(sources) for root, sources in unpack(trust_idx, t_reach).items()},
            unpack(up_idx, u_reach),
            axiom_records,
        )

    def paths(self, root):
        """For each blocker or trust footnote of `root`, a shortest path."""
        start = self.start(root)
        queue, came_from, found = deque([start]), {start: None}, {}
        while queue:
            node = queue.popleft()
            name, stated = node
            for owner, reason in self.blockers(*node):
                if reason not in found:
                    found[reason] = {"declaration": format_name(owner + name), "path": self.path(came_from, node)}
            for tag in sorted({tag for tag, _ in self.trust_sources(name, stated)}):
                label = f"trust:{tag}"
                if label not in found:
                    owner = self.declarations[name][0][0]
                    found[label] = {"declaration": format_name(owner + name), "path": self.path(came_from, node)}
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


def by_footnote(sources):
    """`(footnote, source)` pairs as each footnote's sorted sources."""
    found = defaultdict(set)
    for tag, source in sources:
        found[tag].add(source)
    return {tag: sorted(found[tag]) for tag in sorted(found, key=TRUST_FOOTNOTE_ORDER.__getitem__)}


def unlinked(trust, files):
    """Each footnote that names no source, and each source not in `files`."""
    for tag, sources in trust.items():
        if not sources:
            yield f"footnote {TRUST_FOOTNOTE_BY_ID[tag].symbol} ({tag}) names no source"
        for source in sources:
            if source.partition(":")[0] not in files:
                yield f"footnote {TRUST_FOOTNOTE_BY_ID[tag].symbol} ({tag}) names {source}, which this repository does not hold"


def replay_groups(directory, sources=ROOT / "proofs"):
    """Yield each replay group's graph. Groups reuse names, so never mix them."""
    for path in sorted(Path(directory).glob("*.jsonl")):
        yield replay_group(path, sources)


def replay_group(path, sources=ROOT / "proofs", allowed_axioms=None):
    """The graph of the replay group in `path`."""
    loc_path = path.with_suffix(".locations")
    locations = list(map(json.loads, loc_path.read_text().splitlines())) if loc_path.exists() else []
    with path.open() as stream:
        return Graph(map(json.loads, stream), allowed_axioms=allowed_axioms, locations=locations, sources=sources)


def add_records(found, records):
    """Collect axiom records across replay groups."""
    for key, record in records.items():
        if found.setdefault(key, record) != record:
            raise ValueError(f"two replay groups disagree on {key}")


class GroupEvidence(NamedTuple):
    """What one replay group says of the pinned theorems it replays."""

    blockers: dict
    axioms: dict
    axiom_records: dict
    trust: dict
    upstream: dict
    locations: dict
    owners: dict
    statements: dict
    declared: set
    witnesses: set


def group_evidence(path, wanted, sources, required=frozenset(), allowed_axioms=None):
    """Read one replay group for `evidence_of`."""
    graph = replay_group(path, sources, allowed_axioms=allowed_axioms)
    here = sorted(wanted.keys() & graph.declarations.keys())
    blockers, axioms, trust, up, axiom_records = graph.classify(here)
    return GroupEvidence(
        {wanted[name]: blockers[name] for name in here},
        {wanted[name]: axioms[name] for name in here},
        axiom_records,
        {wanted[name]: trust[name] for name in here},
        {wanted[name]: up[name] for name in here},
        {wanted[name]: graph.root_location(name) for name in here},
        {wanted[name]: {format_name(row[0]) for row in graph.declarations[name]} for name in here},
        graph.statements,
        {(owner, name) for name, alternatives in graph.declarations.items()
         for owner, kind, _, _ in alternatives if kind == "definition"},
        {(name, owner) for name in required for owner, *_ in graph.declarations.get(name, ())},
    )


def evidence_of(directory, roots, declared=None, sources=ROOT / "proofs", owners=None, workers=1, allowed_axioms=None):
    """Compute per-theorem blockers, axioms, trust footnotes, upstream
    foundations, locations, and statement assumptions across all replay groups."""
    wanted = {tuple(n.split(".")): n for n in roots}
    blockers, axioms, trust, up, locations, statements = {}, {}, {}, {}, {}, {}
    axiom_records = {}
    paths = sorted(Path(directory).glob("*.jsonl"), key=lambda p: p.stat().st_size, reverse=True)
    required_path = Path(sources) / "required-witnesses.txt"
    required = {tuple(name.split(".")) for name in required_path.read_text().splitlines()} if required_path.is_file() else set()
    required_owners = defaultdict(set)
    read = functools.partial(group_evidence, wanted=wanted, sources=sources, required=required, allowed_axioms=allowed_axioms)
    with ProcessPoolExecutor(workers) if workers > 1 else nullcontext() as pool:
        for group in pool.map(read, paths) if pool else map(read, paths):
            for name, owner in group.witnesses:
                required_owners[name].add(owner)
            add_records(axiom_records, group.axiom_records)
            for theorem, found in group.blockers.items():
                blockers.setdefault(theorem, set()).update(found)
                axioms.setdefault(theorem, set()).update(group.axioms[theorem])
                trust.setdefault(theorem, set()).update((tag, source) for tag, sources in group.trust[theorem].items() for source in sources)
                up.setdefault(theorem, set()).update(group.upstream[theorem])
                locations.setdefault(theorem, group.locations[theorem])
            if owners is not None:
                for theorem, modules in group.owners.items():
                    owners.setdefault(theorem, set()).update(modules)
            for name, statement in group.statements.items():
                if name not in wanted or statements.setdefault(wanted[name], statement) is not statement:
                    raise ValueError(f"the kernel replay read an unpinned or second statement of {format_name(name)}")
            if declared is not None:
                declared |= group.declared
    if collisions := {name: owners for name, owners in required_owners.items() if len(owners) > 1}:
        detail = ", ".join(f"{format_name(name)} ({', '.join(sorted(format_name(owner) for owner in owners))})"
                           for name, owners in sorted(collisions.items()))
        raise ValueError(f"required witness declarations have multiple owners: {detail}")
    if missing := roots - blockers.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    if missing := roots - statements.keys():
        raise ValueError(f"the kernel replay read no statement of {sorted(missing)}")
    outright = unconditional(statements)
    evidence = {
        root: {
            "assumes": assumptions(root, statements, outright),
            "axioms": {k: axiom_records[k] for k in sorted(axioms[root])},
            "blockers": sorted(blockers[root]),
            "location": locations[root],
            "trust": by_footnote(trust[root]),
            "upstream": sorted(up[root]),
        }
        for root in sorted(roots)
    }
    return evidence


def unconditional(statements):
    """The pinned theorems that hold without a condition on their own variables."""
    return {name for name, s in statements.items() if not any(map(conditional, s["assumes"]))}


def assumptions(owner, statements, outright):
    """What it takes to accept all the theorem `owner` assumes."""
    return deduplicate([
        r | ({"within": [format_name(p) for p in a["within"]]} if a.get("within") else {})
        for a in statements[owner]["assumes"] for r in requirements(a, statements, owner, outright)
    ])


def deduplicate(requirements):
    return [json.loads(r) for r in sorted({json.dumps(r, sort_keys=True) for r in requirements})]


def reach_dependencies(directory, roots):
    """Report every blocker and trust footnote of each theorem root, each with a path."""
    result = {}
    for graph in replay_groups(directory):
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
    if head(claim)[0] != "v" and head(claim) != head(assumption):
        return False
    bound = {}

    def has_variable(e):
        return e[0] == "v" or any(has_variable(x) for x, _ in operands(e))

    def same(c, a):
        if c[0] == "v":
            return not escapes(a) and bound.setdefault(c[1], a) == a
        within_ops, other = operands(c), operands(a)
        if c[0] != a[0] or not within_ops:
            return c == a
        return (c[0] != "j" or c[1:3] == a[1:3]) and all(same(x, y) for (x, _), (y, _) in zip(within_ops, other))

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
    """What it takes to accept one assumption of the theorem `owner`, all of it."""
    code = [tuple(c) for c in node["code"] if not of_environment(c)]
    if not node.get("carries") and (environmental(node) or selects(node["expr"])):
        return []
    predicate = node["predicate"] and tuple(node["predicate"])
    if predicate and not code and not node["closed"] and untargeted(predicate) in INPUT_PRECONDITIONS:
        return []
    by = {name for name in outright if any(covers(c, node["expr"], True) for c in statements[name]["concludes"])}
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
        return [result | {"parts": parts}] if parts and by else parts
    if not (node.get("carries") or predicate or node["closed"] or code):
        return []
    return [result]


def environmental(node, narrows=True):
    """Whether an assumption says something of rind's environment and nothing else."""
    if parts := node["parts"]:
        met = [environmental(p, narrows) for p in parts]
        return any(met) and all(m or (narrows and not p["claims"] and escapes(p["expr"])) for m, p in zip(met, parts))
    denies = {("False",), ("Not",)} & {tuple(c) for c in constants(node["expr"])}
    if not node["claims"] or denies or not all(map(of_environment, node["claims"])):
        return False
    return environmental(node["body"], False) if "body" in node else not binds(node["expr"])


def selects(e):
    match e:
        case ["c", ["True"], []]:
            return True
        case ["a", ["a", ["a", ["c", ["Eq"], _], _], ["v", _]], ["c", _, _]]:
            return True
        case ["a", ["a", ["a", ["c", ["Eq"], _], _], ["c", _, _]], ["v", _]]:
            return True
    return False


def escapes(e, depth=0):
    return e[0] == "b" and e[1] >= depth or any(escapes(x, depth + under) for x, under in operands(e))


def binds(e):
    return any(under or binds(x) for x, under in operands(e))


def conditional(node):
    return "within" not in node and not node["closed"] and not environmental(node)


def invariant(node):
    if node["parts"]:
        return any(map(invariant, node["parts"]))
    claims = [c for c in node["claims"] if not of_environment(c)]
    return bool(claims) and not node["closed"] and not node["code"]


def describe(node):
    if node.get("carries"):
        return "data carrying " + ", ".join(sorted({format_name(c) for c in node["carries"]}))
    if node["predicate"]:
        return format_name(node["predicate"])
    about = sorted({format_name(c) for c in node["code"] or node["claims"] or constants(node["expr"])}) or ["nothing"]
    return f"a claim about {about[0]}" + (f" and {len(about) - 1} more" if about[1:] else "")


def constants(e):
    return [e[1]] if e[0] == "c" else [c for x, _ in operands(e) for c in constants(x)]


def open_assumptions(theorems, evidence):
    """The assumptions of an entry's pinned `theorems` that none of them
    proves, by theorem."""
    closed = set()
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
    names = set()
    for flag in extraction.flags(ROOT):
        if flag.startswith("--include "):
            names.update(re.findall(r"(?<![:\w])([a-z_][a-z0-9_]*)::", flag))
    return names - {"crate", "core", "alloc", "std"}


def cargo_inputs(manifest=None, lock=None):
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


PROOF_DOCS = ("proofs/README.md", "proofs/docs/*.md")

INPUT_PATHSPECS = (
    "proofs", "admin/lean_*.py", "admin/lean-stated", "admin/lean-modules", "admin/lean-translations",
    "admin/olean-audit.lean", "admin/tcb-allowlist", "admin/prove", "admin/prove_lib", "admin/lean-copies", "admin/prove-bytes", "admin/kernel-replay*",
    "admin/check-bv-lrat*", "admin/ledger", "admin/hol-axioms*", "admin/s2n_fork.py", "admin/proof-quotes",
    "admin/import-*", "admin/*vectors.rs", "admin/check-quote.sh", "admin/verified.py", "admin/proof-quotes-hand-models", "admin/assembly-wrapper-bindings",
    "admin/wrapper-abi", "admin/drop-glue*", "admin/linked-words", "admin/kraken-objects", "admin/aarch64-words", "admin/vg-*",
    "rind/src", "rind/build.rs", "thirdparty/s2n-bignum",
    *(f":(exclude){doc}" for doc in PROOF_DOCS),
)


def input_paths():
    paths = subprocess.check_output([
        "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *INPUT_PATHSPECS,
    ], cwd=ROOT)
    return sorted(paths.decode().split("\0")[:-1])


def input_digest(roots, *, pass_key=False):
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())
    inputs = [sorted(roots), cargo_inputs(), workspace["workspace"]["package"]]
    for name in input_paths():
        if pass_key and (name in ("admin/prove", "proofs/hol-light/objects.txt") or name.startswith("admin/prove_lib/")):
            continue
        with (ROOT / name).open("rb") as f:
            inputs.append((name, hashlib.file_digest(f, "sha256").hexdigest()))
    return checksum(inputs)


FAMILIES = {
    "aes": ("aes",),
    "chacha": ("chacha",),
    "curve25519": ("ed25519", "edwards", "x25519"),
    "hpke": ("hpke", "setup"),
    "mldsa": ("mldsa",),
    "mlkem": ("mlkem", "xwing"),
    "nist": ("p256", "p384", "p521", "runsp"),
    "rsa": ("rsa", "pkcs1", "pss"),
    "hash": ("sha", "runssha", "md5", "digest", "hmac", "kdf", "context", "key_new", "sign_spec", "verify_spec"),
}


def shard(name):
    target, _, local = name.lower().partition(".")[2].partition(".")
    if target not in {t.lower() for t in TARGETS}:
        return "shared.json"
    family = next((key for key, prefixes in FAMILIES.items() if local.startswith(prefixes)), "shared")
    return f"{target}/{family}.json"


def summary_files(inputs, evidence):
    """One theorem or axiom per line. Store each axiom record, and each list of
    a footnote's sources, once in `shared.json`, however many shards use it."""
    records, listed = {}, {}
    groups = defaultdict(dict)
    groups["shared.json"] = {}
    for name, row in evidence.items():
        if isinstance(row.get("axioms"), dict):
            add_records(records, row["axioms"])
            row = row | {"axioms": sorted(row["axioms"])}
        ids = {tag: f"{tag}-{checksum(sources)[:12]}" for tag, sources in row["trust"].items()}
        listed.update((ids[tag], sources) for tag, sources in row["trust"].items())
        row = row | {"trust": ids}
        groups[shard(name)][name] = row

    def section(title, rows):
        if not rows:
            return f'  "{title}": {{}}'
        lines = ",\n".join(f"    {json.dumps(name)}: {json.dumps(row, sort_keys=True)}" for name, row in sorted(rows.items()))
        return f'  "{title}": {{\n{lines}\n  }}'

    files = {"meta.json": json.dumps({"inputs": inputs}) + "\n"}
    for path, rows in groups.items():
        is_shared = path == "shared.json"
        digest = checksum([path, rows, *([inputs, records, listed] if is_shared else [])])
        sections = [f'  "checksum": "{digest}"']
        if is_shared:
            sections.append(section("axioms", records))
            sections.append(section("sources", listed))
        sections.append(section("theorems", rows))
        files[path] = "{\n" + ",\n".join(sections) + "\n}\n"
    return files


def save_summary(path, inputs, evidence):
    """Replace a whole snapshot, including the removal of obsolete shards."""
    files = summary_files(inputs, evidence)
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        stage = Path(directory) / "new"
        old = Path(directory) / "old"
        for name, body in files.items():
            file = stage / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(body.encode())
        if path.exists():
            path.rename(old)
        try:
            stage.rename(path)
        except OSError:
            if old.exists():
                old.rename(path)
            raise


def load_summary(path):
    """Validate *all* shards before using even one verdict."""
    def invalid(where):
        return ValueError(f"{where}: invalid Lean evidence. Restore main's copy, and `just prove lean --changed` writes the right one")

    files = {}
    if path.is_symlink() or not path.is_dir():
        raise invalid(path)
    for entry in path.iterdir():
        if entry.is_symlink():
            raise invalid(entry)
        if entry.is_dir():
            children = list(entry.iterdir())
            if not children or entry.name not in {t.lower() for t in TARGETS}:
                raise invalid(entry)
        else:
            children = [entry]
        for file in children:
            if file.is_symlink() or not file.is_file() or file.suffix != ".json":
                raise invalid(file)
            files[file.relative_to(path).as_posix()] = file.read_bytes().decode()
    meta = json.loads(files.get("meta.json", "null"))
    inputs = meta.get("inputs") if isinstance(meta, dict) else None
    if not isinstance(inputs, str) or not re.fullmatch(r"[0-9a-f]{64}", inputs):
        raise invalid(path / "meta.json")
    evidence = {}
    records = {}
    shared = json.loads(files.get("shared.json", "null"))
    listed = shared.get("sources") if isinstance(shared, dict) else None
    if not isinstance(listed, dict):
        raise invalid(path / "shared.json")
    for name, text in files.items():
        if name == "meta.json":
            continue
        data = json.loads(text)
        rows = data.get("theorems") if isinstance(data, dict) else None
        if isinstance(rows, dict):
            rows = {theorem: with_sources(row, listed) for theorem, row in rows.items()}
        if (not isinstance(rows, dict) or rows.keys() & evidence.keys()
                or not all(map(valid_evidence, rows.values())) or any(":" in t for t in rows)):
            raise invalid(path / name)
        evidence.update(rows)
        if name == "shared.json":
            records = data.get("axioms")
            if (not isinstance(records, dict) or not all(map(valid_axiom, records.values()))
                    or any(":" not in k for k in records)):
                raise invalid(path / name)
    if not records.keys() >= {k for e in evidence.values() for k in e["axioms"]}:
        raise invalid(path)
    evidence = {
        name: e | {"axioms": {k: records[k] for k in e["axioms"]}}
        for name, e in evidence.items()
    }
    expected = summary_files(inputs, evidence)
    for name in expected.keys() | files.keys():
        if files.get(name) != expected.get(name):
            raise invalid(path / name)
    return inputs, evidence


def read_summary(roots, *, check_inputs=True, path=None):
    """Fail closed on a missing, malformed, or tampered summary in offline reports."""
    path = SUMMARY if path is None else path
    inputs, evidence = load_summary(path)
    if (theorems := set(evidence)) != roots:
        raise ValueError(f"{path}: invalid Lean evidence: benchmarks/verified/ pins other theorems, such as "
                         f"{min(theorems ^ roots)}. `just prove lean --changed` writes the right snapshot")
    files = committed_files()
    for theorem, row in evidence.items():
        for why in unlinked(row["trust"], files):
            raise ValueError(f"{path}: {theorem}: {why}")
    if check_inputs and inputs != input_digest(roots):
        raise ValueError(f"{path}: stale Lean evidence, proof inputs differ from this checkout. Run admin/prove lean")
    return evidence


def with_sources(row, listed):
    """A stored row with each footnote's sources in place of their key. One that
    `listed` lacks gets None, which `valid_evidence` refuses."""
    if not isinstance(row, dict) or not isinstance(row.get("trust"), dict):
        return row
    return row | {"trust": {tag: listed.get(key) if isinstance(key, str) else None for tag, key in row["trust"].items()}}


def valid_evidence(e):
    """Whether a theorem's evidence has the shape `evidence_of` writes."""
    if not isinstance(e, dict):
        return False

    def names(x):
        return isinstance(x, list) and all(isinstance(n, str) and n.strip() for n in x)

    def assumed(r):
        return (
            isinstance(r, dict) and r.keys() <= {"assumption", "by", "parts", "within"} and names([r.get("assumption")])
            and names(r.get("by")) and names(r.get("within", [])) and isinstance(r.get("parts", []), list) and all(map(assumed, r.get("parts", [])))
        )

    loc = e.get("location")
    valid_loc = (
        isinstance(loc, list) and len(loc) == 2
        and isinstance(loc[0], str) and loc[0].strip()
        and isinstance(loc[1], str) and loc[1].strip()
    )
    return (
        e.keys() == {"assumes", "axioms", "blockers", "location", "trust", "upstream"}
        and names(e["blockers"])
        and names(e["axioms"]) and e["axioms"] == sorted(set(e["axioms"]))
        and isinstance(e["trust"], dict) and e["trust"].keys() <= TRUST_FOOTNOTE_ORDER.keys()
        and all(names(sources) and sources and sources == sorted(set(sources)) for sources in e["trust"].values())
        and names(e["upstream"]) and e["upstream"] == sorted(set(e["upstream"]))
        and valid_loc
        and isinstance(e["assumes"], list) and all(map(assumed, e["assumes"]))
    )


def valid_axiom(r):
    """Whether an axiom record in shared.json has the shape `Graph.axiom_record` writes."""
    return (
        isinstance(r, dict)
        and r.keys() - {"upstream"} == {"category", "file", "lines", "source"}
        and r["category"] in AXIOM_CATEGORY_BY_ID
        and isinstance(r["file"], str) and bool(r["file"].strip())
        and type(r["lines"]) is int and r["lines"] >= 0
        and isinstance(r["source"], str)
        and isinstance(r.get("upstream", ""), str)
    )


def check_partial_declarations(declared):
    replayed = defaultdict(set)
    for module, name in declared:
        replayed[format_name(module)].add(shown(name))
    for module, names in replayed.items():
        for _, key, listed in listed_in(module):
            here = any(within(name, listed) for name in names)
            if here == (key in OMITTED_FROM_COPIES.get(module, {})):
                raise ValueError(f"{module} {'declares' if here else 'does not declare'} {listed}, for {key}")


def summarize(directory, roots, owners=None, workers=1, delta=False):
    """The evidence for every root."""
    declared = set()
    evidence = evidence_of(directory, roots, declared, owners=owners, workers=workers)
    if not delta:
        if stale := sorted(untargeted_unused(declared)):
            raise ValueError(f"admin/lean_foundations.py names definitions the kernel replay never declares: {stale}")
        check_inventory()
        check_declared(declared)
    else:
        check_partial_declarations(declared)
    check_stated(Path(directory).parent / STATED_DEFINITIONS.name, evidence, declared, delta)
    return evidence


def check_stated(output, evidence, declared, delta):
    """Write the list `admin/lean-stated` would need to `output` where these
    verdicts rest on a definition it lacks, and refuse its stale lines, which
    only a full replay knows."""
    found = {tuple(why.removeprefix(UNLISTED).split(":", 1)) for e in evidence.values() for why in e["blockers"] if why.startswith(UNLISTED)}
    new, stale = stated_lines(found, declared)
    stale = set() if delta else stale
    if not new and not stale:
        return
    old = STATED_DEFINITIONS.read_text(encoding="utf-8").splitlines()
    lines = sorted({line for line in old if not line.startswith("#")} - stale | new)
    output.write_text("\n".join([*(line for line in old if line.startswith("#")), *lines]) + "\n", encoding="utf-8")
    shown = sorted(new)[:40]
    print(f"lean_dependencies: statements rest on {len(new)} definitions that {STATED_DEFINITIONS} lacks:", *shown,
          *([f"and {len(new) - len(shown)} more"] if len(new) > len(shown) else []),
          f"Read each as a possible spec of rind's own. Put one that is in SPECS_AWAITING_GROUNDING, and take the rest from {output}",
          sep="\n  ", file=sys.stderr)
    if stale:
        raise ValueError(f"{STATED_DEFINITIONS} lists definitions the kernel replay never declares: {sorted(stale)}")


def delta_roots(directory, roots, affected):
    paths = list(Path(directory).glob("*.jsonl"))
    if not paths:
        raise ValueError(f"{directory}: delta replay produced no dependency graphs")
    wanted = {tuple(root.split(".")): root for root in roots}
    found, replayed = set(), set()
    for path in paths:
        with path.open() as stream:
            for owner, parts, _, _, _, *statement in map(json.loads, stream):
                if (theorem := wanted.get(tuple(parts))) is not None:
                    if format_name(owner) in affected:
                        found.add(theorem)
                    if statement:
                        replayed.add(theorem)
    return found, replayed


def missing_delta_roots(committed_ev, affected, available, refreshed):
    missing = (affected - available) | (refreshed - affected)
    for theorem, record in committed_ev.items():
        if theorem not in available and any(affected.intersection(r["by"]) for r in named(record["assumes"])):
            missing.add(theorem)
    return missing


def restore_delta_assumptions(evidence, committed_ev, replayed):
    def project(requirements):
        projected = []
        for requirement in requirements:
            by = [name for name in requirement["by"] if name in replayed]
            if "parts" not in requirement:
                projected.append(requirement | {"by": by})
                continue
            parts = project(requirement["parts"])
            if by:
                projected.append(requirement | {"by": by, "parts": parts})
            else:
                context = {"within": requirement["within"]} if "within" in requirement else {}
                projected.extend(part | context for part in parts)
        return sorted(projected, key=lambda r: json.dumps(r, sort_keys=True))

    missing = set()
    for theorem in replayed:
        old = committed_ev[theorem]["assumes"]
        if project(old) != evidence[theorem]["assumes"]:
            missing.add(theorem)
        else:
            evidence[theorem]["assumes"] = old
    return missing


def untargeted_unused(declared):
    names = {untargeted(name) for _, name in declared}
    names |= {name.partition(".")[2] for name in names}
    return (ENVIRONMENT | INPUT_PRECONDITIONS.keys()) - names


def write_summary(directory, roots, expected, evidence, *, strict_inputs):
    output = Path(directory).parent / SUMMARY.name
    save_summary(output, expected, evidence)
    existing = None
    if SUMMARY.exists():
        try:
            existing = read_summary(roots, check_inputs=strict_inputs)
        except (ValueError, OSError):
            existing = None
    if existing != evidence:
        sys.exit(f"{SUMMARY} differs from replay, review and replace {SUMMARY} with {output}")
    if load_summary(SUMMARY)[0] != expected:
        print(
            f"lean_dependencies: all {len(evidence)} theorem verdicts match {SUMMARY} "
            f"(inputs digest moved; updated copy written to {output})",
            file=sys.stderr,
        )


def named(requirements):
    return [x for r in requirements for x in [r, *named(r.get("parts", []))]]


def changes_to(old, new):
    if old is None or new is None:
        return ["newly pinned" if old is None else "no longer pinned"], True

    def facts(e):
        lines = {f"blockers {b}" for b in e["blockers"]}
        lines.update(f"axioms {a}" for a in e["axioms"])
        lines.update(f"trust {t}, from {source}" for t, sources in e["trust"].items() for source in sources)
        lines.update(f"upstream {u}" for u in e["upstream"])
        for r in named(e["assumes"]):
            within_s = f", within {', '.join(r['within'])}" if "within" in r else ""
            lines.add(f"assumes {r['assumption']}, proven by {', '.join(r['by']) or 'nothing'}{within_s}")
        return lines

    lost, gained = facts(old) - facts(new), facts(new) - facts(old)
    fields = [f for f in ("assumes", "axioms", "trust", "upstream", "location") if old.get(f) != new.get(f)]
    lines = [f"- {x}" for x in sorted(lost)] + [f"+ {x}" for x in sorted(gained)]
    lines += [f"{f} differ only in structure" for f in fields if not any(x.startswith(f) for x in lost | gained)]
    return lines, bool(fields) or bool(old["blockers"]) != bool(new["blockers"])


def reaches(name, old, new, owners, affected):
    if old is None or new is None or owners.get(name, set()) & affected:
        return True
    proofs = [{(r["assumption"], p) for r in named(e["assumes"]) for p in r["by"]} for e in (old, new)]
    return any(p not in owners or owners[p] & affected for _, p in proofs[0] ^ proofs[1])


def moved_marks(entries, old, new):
    def held(e, evidence):
        return any(evidence[t]["blockers"] for t in e["theorems"]) or bool(open_assumptions(e["theorems"], evidence))

    for i, e in enumerate(entries, 1):
        if "theorems" in e:
            status, known = e.get("status", "full"), old.keys() >= set(e["theorems"])
            if status == "full" and held(e, new):
                yield f"entry {i} ({', '.join(e['operations'])}): its ✓ does not hold"
            elif status == "assumed" and "note" not in e and not held(e, new) and not (known and not held(e, old)):
                yield f"entry {i} ({', '.join(e['operations'])}): nothing holds it at ? now"


def compare_changed(directory, roots, entries, evidence, owners, affected=None, delta=False, refreshed=()):
    inputs, committed_ev = load_summary(SUMMARY)
    keys = roots if delta else committed_ev.keys() | evidence.keys()
    differing = {t: (committed_ev.get(t), evidence.get(t))
                 for t in sorted(keys) if committed_ev.get(t) != evidence.get(t)}
    marks = list(moved_marks(entries, committed_ev, committed_ev | evidence if delta else evidence))
    for mark in marks:
        print(f"\nmark update needed: benchmarks/verified/ {mark}", file=sys.stderr)
    if not differing:
        print(f"lean_dependencies: all {len(keys)} theorem verdicts match {SUMMARY}", file=sys.stderr)
        return not marks or affected is not None
    ours = {t for t, (old, new) in differing.items()
            if affected is None or t in refreshed or reaches(t, old, new, owners, affected)}
    output = Path(directory).parent / SUMMARY.name

    alike = defaultdict(list)
    for theorem, (old, new) in differing.items():
        lines, review = changes_to(old, new)
        alike[theorem not in ours, not review, tuple(lines)].append(theorem)
    for (others, plain, lines), theorems in sorted(alike.items()):
        note = "stale before this change" if others else "blockers only" if plain else "changed"
        print(f"\n{len(theorems)} theorem(s), {note}:", *(f"  {t}" for t in theorems), *(f"    {x}" for x in lines), sep="\n", file=sys.stderr)
    if delta:
        merged = dict(committed_ev)
        for theorem in ours:
            if theorem in evidence:
                merged[theorem] = evidence[theorem]
            else:
                merged.pop(theorem, None)
        save_summary(output, inputs, merged)
    else:
        save_summary(output, inputs, evidence)
    print(f"\nlean_dependencies: {len(ours)} of {len(evidence)} theorem verdicts change here, and {len(differing) - len(ours)} were stale "
          f"before. Review and replace {SUMMARY} with {output}", file=sys.stderr)
    return not ours


if __name__ == "__main__":
    entries = load_verified_inventory(ROOT / "benchmarks/verified")
    roots = theorem_roots(entries)
    if sys.argv[1:] in (["--inputs"], ["--pass-inputs"]):
        if sys.argv[1] == "--pass-inputs":
            load_summary(SUMMARY)
        print(input_digest(roots, pass_key=sys.argv[1] == "--pass-inputs"))
        sys.exit()
    if sys.argv[1:] == ["--roots"]:
        print(*sorted(roots), sep="\n")
        sys.exit()
    argv = sys.argv[1:]
    if argv and argv[0] == "--axioms":
        if len(argv) < 2:
            sys.exit("--axioms requires a dependencies directory")
        theorems = {a for a in argv[2:] if a != "--json"} or roots
        if unknown := theorems - roots:
            sys.exit(f"unknown theorem root(s): {', '.join(sorted(unknown))}")
        ev = evidence_of(Path(argv[1]), theorems)
        if "--json" in argv:
            print(json.dumps(ev, indent=2, sort_keys=True))
        else:
            for t in sorted(ev):
                print(f"{t}: {len(ev[t]['axioms'])} axioms, trust={list(ev[t]['trust'])}")
                for k in sorted(ev[t]["axioms"]):
                    print(f"  - {k} ({ev[t]['axioms'][k]['category']})")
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
        report = reach_dependencies(directory, selected)
        if json_output:
            print(json.dumps(report, indent=2, sort_keys=True))
        else:
            for root in sorted(report):
                print(root)
                for blocker, finding in sorted(report[root].items()):
                    print(f"  {blocker}: {finding['declaration']}")
                    print(f"    path: {' -> '.join(finding['path'])}")
        sys.exit()
    if argv == ["--committed"]:
        load_summary(SUMMARY)
        sys.exit()
    workers = int(argv.pop(0).removeprefix("--workers=")) if argv and argv[0].startswith("--workers=") else 1
    delta = "--delta" in argv
    if delta:
        argv.remove("--delta")
    mode = argv.pop(0) if argv and argv[0] in ("--strict-inputs", "--changed") else None
    strict_inputs = mode == "--strict-inputs"
    directory, expected, *affected = argv
    refreshed = set(affected[1:])
    owners = {}
    replay_roots = roots
    compare_roots = roots
    if delta:
        if mode != "--changed" or not affected:
            sys.exit("--delta requires --changed and an affected module list")
        _, committed_ev = load_summary(SUMMARY)
        if set(committed_ev) != roots:
            sys.exit("--delta requires the committed theorem set to match benchmarks/verified/; restore the merged snapshot and run a full `admin/prove lean`")
        modules = set(Path(affected[0]).read_text().split())
        compare_roots, replay_roots = delta_roots(directory, roots, modules)
        if missing := missing_delta_roots(committed_ev, compare_roots, replay_roots, refreshed):
            print(f"lean_dependencies: need verdicts-full for edited or dependent statements: {sorted(missing)}", file=sys.stderr)
            sys.exit(3)
    evidence = summarize(Path(directory), replay_roots, owners, workers, delta=delta)
    if delta:
        missing = restore_delta_assumptions(evidence, committed_ev, replay_roots)
        if missing:
            print(f"lean_dependencies: changed assumptions need verdicts-full: {sorted(missing)}", file=sys.stderr)
            sys.exit(3)
    if input_digest(roots) != expected:
        sys.exit("Lean proof inputs changed during replay, rerun admin/prove lean")
    if mode == "--changed":
        modules = set(Path(affected[0]).read_text().split()) if affected else None
        sys.exit(not compare_changed(directory, compare_roots, entries, evidence, owners, modules, delta=delta, refreshed=refreshed))
    receipt = Path(directory).parent / "receipt"
    if receipt.exists():
        receipt.replace(receipt.with_name("checked"))
    write_summary(directory, roots, expected, evidence, strict_inputs=strict_inputs)
