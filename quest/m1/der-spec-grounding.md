# [L] DER key and signature specs are proven equal to publicly maintained upstream specs

## Goal

`Rind.Der.EcdsaSig`, `Rind.Der.Keys` and `Rind.Der.Oid`, X.690's DER of ECDSA signatures, object identifiers and the RFC 5280, 5915, 5958, 8017 and 9881 key containers, are proven equal to a publicly maintained upstream spec with named human reviewers and leave `SPECS_AWAITING_GROUNDING` (note `Rind.Der.*` is excluded from `HUMAN_REVIEWED_FOUNDATIONS` and must be grounded mechanically).

## Waiting

- Upstream: no publicly maintained DER spec with named human reviewers exists among rind's foundations; EverParse's ASN.1 work is unaudited research, not a foundation (checked 2026-12-20); recheck under the updated foundation criterion before starting.
