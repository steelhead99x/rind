```
2026-12-24T20:36:34-05:00
Linux 6.12.0-209.119.7.el10uek.x86_64 x86_64
model name	: AMD Ryzen 9 3900X 12-Core Processor
cpu family	: 23
model		: 113
part: mlkem (asked for with --only)
base 0d729d5311c031cf5dd9930900d12d8ad32e7483
CPU 2, core type: the only type (not a hybrid CPU), SMT siblings 2,14
governor performance, max kHz 4673000
rustc 1.98.1 (48a229cea 2026-09-01)
```

Routines run: 3 of 3 build and row pairs ran the routine they should (paths.txt).

**The AES half was not run, so this says nothing about `VG_MIN_BLOCKS`** (see `part` above).

## mlkem768_encaps_prehashed

| base | `sym` (no VG encapsulation) vs base | base copy vs base | relinked (`always`) vs base | pairs |
|--:|--:|--:|--:|--:|
| 6961 ns | -57.49% (-57.55 to -57.42) | +0.13% (+0.00 to +0.25) | +0.08% (-0.02 to +0.19) | 160 |

4 runs; 0 busy blocks discarded; 0 dropped by time window.
