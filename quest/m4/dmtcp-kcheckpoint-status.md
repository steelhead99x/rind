# [XS] admin/prove trusts dmtcp_command --kcheckpoint's exit status

## Goal

`admin/prove`'s `session_image` fails when `dmtcp_command --kcheckpoint` exits nonzero, in addition to requiring the checkpoint file once the computation has exited. The `UPSTREAM.md` entry "dmtcp_command fails a checkpoint that succeeds" goes.

## Plan

DMTCP 4.2.0 still exits 2 after a checkpoint that succeeded; DMTCP's `main` fixes it (checked at 8678983d67 on 2026-12-09). Once a release with the fix is in the flake's nixpkgs, rerun the entry's reproduction to confirm it exits 0 and see what it prints. Then drop the `|| true` and the comment citing the entry, keep the check that the checkpoint file exists, and replace the match on the exact `Computation was checkpointed and killed.` message, which the fixed release may no longer print, with the exit status.

## Waiting

- dmtcp/dmtcp: a release after 4.2.0 whose `dmtcp_command --kcheckpoint` exits 0 once it has checkpointed and killed the computation, in the flake's nixpkgs (check: `nix eval --raw --inputs-from . nixpkgs#dmtcp.version`, 4.1.1 on 2026-12-09, then the entry's reproduction).
