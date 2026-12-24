#!/usr/bin/env python3
"""Checks that no translated `_mitigated` ML-KEM function reaches a `Params` method.

Usage: admin/lean_kem_params.py <Funs.lean>, for a translation `admin/prove` wrote.
"""

import re
import sys

MITIGATED = {
    f"mid.mlkem.{name}_mitigated"
    for name in ("DecapKey.keygen", "DecapKey.decaps", "DecapKey.parse", "EncapKey.parse", "EncapKey.encaps")
}
METHODS = r"\.(?:keygen|decaps|parse|parse_decap_key|encaps)\b"
DECL = re.compile(
    r"(?:@\[[^\n]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*"
    r"(?:def|impl_def|abbrev|instance|theorem|opaque|axiom|irreducible_def)\s+(\S+)"
)


def problems(text, family):
    """The reasons `text`, one translation's functions, breaks the model."""
    # Each definition runs from a line in the first column to the next, so a
    # blank line inside one cannot hide its body. Its attributes, on lines of
    # their own, name nothing.
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)
    bodies = {}
    for block in re.split(r"\n(?=[^\s})\]])", text):
        if match := DECL.match(block):
            bodies[match.group(1)] = " ".join(block.split())
    out = []
    for name, body in bodies.items():
        if len(re.findall(r"mid\.mlkem\.Params\b", body)) != len(re.findall(r"\(ParamsInst : mid\.mlkem\.Params\b", body)):
            out.append(f"{name} takes a Params instance under another name")
    reach = {
        name
        for name, body in bodies.items()
        if ("mid.mlkem.Params" in body and re.search(r"\bParamsInst" + METHODS, body))
        or re.search(r"\bmidmlkemParamsInst" + METHODS, body)
    }
    if family:
        if not reach:
            out.append("no function calls a Params method")
        out += [f"{name} is missing" for name in sorted(MITIGATED - bodies.keys())]
    calls = {name: set(re.findall(r"[\w.«»]+", body)) - {name} for name, body in bodies.items()}
    while grown := {name for name in bodies.keys() - reach if calls[name] & reach}:
        reach |= grown
    out += [f"{name} reaches a Params method" for name in sorted(MITIGATED & reach)]
    return out


if __name__ == "__main__":
    path = sys.argv[1]
    with open(path) as file:
        found = problems(file.read(), path.endswith("/MlKem/Funs.lean"))
    for problem in found:
        print(f"admin/lean_kem_params.py: {path}: {problem}, which KemModel.lean assumes it does not", file=sys.stderr)
    sys.exit(bool(found))
