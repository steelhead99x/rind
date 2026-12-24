"""What rind's s2n-bignum fork changes, which admin/hol-axioms and
admin/lean_dependencies.py share."""

import re


def changed_files(text):
    """The files rind's s2n-bignum fork changes, from its RIND.md, and the base."""
    base = re.search(r"^Base: `([0-9a-f]{40})`", text, re.M).group(1)
    # As `fork_unchanged` in `admin/prove` reads it, which checks the list:
    # its sed range would read a second such section, which this would not.
    if len(re.findall(r"^## Changed files$", text, re.M)) != 1:
        raise ValueError("thirdparty/s2n-bignum/RIND.md has no single `## Changed files` section")
    section = re.split(r"^## ", text.split("\n## Changed files\n", 1)[1], maxsplit=1, flags=re.M)[0]
    # Each bullet names its file on its first line, which is all the sed
    # reads, so one missing its closing backtick fails rather than hiding the
    # next bullet from this reading.
    files = set()
    for line in section.splitlines():
        if line.startswith("- "):
            if (f := re.match(r"- `([^`]+)`", line)) is None:
                raise ValueError(f"thirdparty/s2n-bignum/RIND.md's bullet `{line}` names no file in backticks")
            files.add(f.group(1))
    return files, base


def forked(entry, changed):
    """Whether a HOL Light axiom's manifest `entry` cites a proof or a routine
    the fork changes. `admin/hol-axioms` holds each s2n-bignum entry's `file`
    to `<arch>/proofs/<routine>.ml`, so the routine's assembly, in either
    syntax, is `<arch>*/**/<routine>.S`."""
    arch, _, proof = entry["file"].partition("/proofs/")
    routine = proof.removesuffix(".ml") + ".S"
    return entry["file"] in changed or any(
        path.split("/")[0].removesuffix("_att") == arch and path.rpartition("/")[2] == routine for path in changed
    )
