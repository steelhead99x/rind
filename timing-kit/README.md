# VG_MIN_BLOCKS and prehashed ML-KEM-768 kit

Two measurements of rind on one x86_64 Linux CPU:

- **AES half** (needs VAES): the block count from which pyca/verified-garbage's VAES CTR routine beats aws-lc's
  AES-NI one. It times `cipher::AesCtr` and `aead::Sealer` at 2 to 32, 39, 47 and 63 blocks a call, in builds of
  `VG_MIN_BLOCKS` = 4 (the base), always VG, and never VG.
- **ML-KEM half** (any x86_64 CPU): encapsulation to a key pair's own ML-KEM-768 key, whose hash rind already
  holds, with VG's routine (the base) and with rind's own arithmetic (`sym`).
  A third build, `nohash`, runs VG's other routine, which hashes the key again. There is one row for each width VG
  has: `avx2`, `avx` and `base` on any CPU with AVX2, since the builds honour `RIND_CPU_DISABLE_*` and the kit denies
  the features above the row's width, and `avx512` where the CPU has it. With AVX-512 a key pair holds no decoded key,
  so `sym` decodes it on each call there; `own` generates the pair with rind's arithmetic too, which keeps it.

## Run it

It needs `git`, `nix`, `taskset` and network access to crates.io and GitHub, but no root. `gdb` on PATH lets it check
which routine each build runs; without it the results say so. Without gdb installed, prefix the command with
`nix shell nixpkgs#gdb --command`. The repository must contain the base commit (`git fetch` first).

    ./run.sh REPO BASE CPU OUT

A CPU with VAES, such as a Core Ultra 9 275HX, both halves:

    lscpu -e=CPU,CORE,MAXMHZ,ONLINE          # pick a core
    cat /sys/devices/cpu_core/cpus           # hybrid Intel: the P-cores
    ./run.sh ~/rind 0d729d531 2 ~/vg-kit-p   # CPU 2, a P-core if the line above lists it

On a hybrid CPU, run it again on an E-core (`/sys/devices/cpu_atom/cpus`) with another OUT.

A CPU without VAES, such as a Ryzen 9 3900X, only the ML-KEM half:

    ./run.sh --only mlkem ~/rind 0d729d531 2 ~/vg-kit

Without `--only mlkem` it does the same there, after printing `SKIPPING THE AES HALF` and why. `--only aes` runs
just the AES half, and refuses on a CPU without VAES.

Every timed process is pinned to CPU, and `machine.txt` and `results.md` record that CPU's number and type (P-core,
E-core, or not hybrid), siblings, governor and top frequency.

Time, as measured on a 6-core Ryzen 5 7535HS: about 45 minutes for both halves (download 7, builds 5, path check 3, and
four timed runs of 6 to 7 minutes each), and about 15 for the ML-KEM half, nearly all of it download and builds. Add the time
`nix` takes to fetch the bench shell where it is missing. Leave the machine otherwise idle. A row timed while its SMT sibling was over 25% busy or the other
CPUs over 30% is repeated, up to 8 times.

## Results

- `results.md`, `results.json`: medians of paired ratios with 95% intervals. `AES-NI vs VG` above zero means VG is
  faster. `base copy vs base` is the noise between identical binaries, each run
  from fresh copies in memory; `other layout` repeats the comparison with
  other builds, which shows the noise from linking.
- `paths.txt`: calls per iteration of each routine, counted with gdb. The kit stops if a build runs the wrong one.
- `machine.txt`, `raw/run*.json`, `logs/`, `bin/`.

`PART=all python3 analyze.py OUT "2026-01-31 10:00:00/2026-01-31 10:05:00"` pools the runs again without the blocks
in that window (`PART` as in `results.md`).

## What it touches

OUT must not exist: the kit creates it, about 3 GB for a full run, and writes only there, with these exceptions:

- `nix` adds the repository's bench shell to `/nix/store`, if it is not there.
- `git worktree add` makes OUT/src and an entry in the repository's `.git/worktrees`, which the kit removes at the
  end, also after a failure or Ctrl-C.

It never deletes anything else. OUT/build, most of OUT's size, is yours to delete afterwards. The kit's Cargo home is
OUT/build/cargo-home, not `~/.cargo`, unless you set `CARGO_HOME_DIR`.

## Options, as environment variables

| Variable | Default | |
|---|---|---|
| `RUNS` | 4 | timed runs to pool |
| `CARGO_HOME_DIR` | OUT/build/cargo-home | an existing Cargo home, such as `~/.cargo`, to save the download; Cargo writes to it |
| `LOCK` | none | a file to hold with `flock` for each build and timed run |
| `BUILD_WRAP` | none | a command to run Cargo under |
| `MAX_BUSY`, `MAX_SIBLING` | 30, 25 | the busy limits above, in percent |

`patches/bench.patch` adds the temporary benchmark; `always`, `never`, `never2` and `sym` are the other builds
(`never2` keeps the CPU check that `never` compiles out). They apply at 0d729d531 and must apply at BASE.
