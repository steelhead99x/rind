# RindBench by kixel.ai

One benchmark app for Android, iPad and iPhone, with the same runner available
as a desktop CLI. The standalone `rind-devbench` crate has its own workspace.
`rind-bench` is the upstream benchmark crate and catalog source. See the
[architecture and data flow](ARCHITECTURE.md) for the platform boundaries,
report contract, and the production site.

rind-bench's bench files as they were written for criterion, compiled
unchanged as modules of one library, with `criterion` replaced by a tiny shim
(`criterion-shim/`) that either lists each row's criterion ID or times it. So
the app times **every library × every operation bench-report has**, under the
same IDs (`ed25519-verify/aws-lc-rs`, `aes128-gcm/rind/16KB`, …).

rind-bench moved its benches to swole (kixel-ai/rind#1141), whose
`#[bench]` functions this shim cannot run, so `criterion-benches/` keeps the
last criterion files: fork main's before that merge (741e32ae), merged with
upstream's last criterion versions (84e2aa83), with their `criterion/`,
`ossl_aead/`, and `ossl_ec/` modules. The swole files keep the
same row IDs. Until the app runs swole's benches itself, a row rind-bench adds
reaches the app only by being copied here. The op list (`src/ops.rs`) is
generated from `admin/bench-report` by `tools/gen-ops.py` (`--check` reports drift; not wired into CI yet).

The app lists tests and timing libraries from the Rust catalog. Quick and Full
presets control the sample schedule. The Bench page keeps the run controls,
progress, and result summary together, and uses two columns at wider sizes.
Android opens library, group, and detailed result pickers in sheets. iOS uses
chips and scrolls within the picker on compact screens. Extra benchmark groups
are off by default. The report contains full timings independently of what fits
on screen.

## Output
JSON lines (`start`, `row` per row per round with all samples, `error`,
`round`, `done`/`stopped`, `report`) to an optional TCP collector (plain
`ncat -l -k`, see `tools/listen-devbench.sh`) and to `<app docs>/<run_id>.jsonl`.
The `report` line / `<run_id>.json` is a bench-report host result (schema 1:
host, commit, cpu, os, libraries, results[{operation, library, id, ns, ns_low,
ns_high, throughput}]) plus `device` (model, chip, OS, P/E cores, CPU
features) and `timing`. `ns` = median of per-round medians; `ns_low/high` =
min/max per-round median. These are descriptive bounds across rounds. `tools/import-device.py
CAPTURE --out DIR` splits a collector capture into one JSON per run.
If a requested local file cannot be created or written, the mobile app shows a
save error and the CLI returns a nonzero exit status. A collector connection
can fail independently of the local files.

## Build
- iOS (Mac, Xcode, rustup 1.98.1 + aarch64-apple-ios): `ios/build-ipa.sh PORT [HOST]`
  (e.g. 9101 for one iPad, 9102 for another; HOST is the collector's LAN address, left out = results stay on the iPad)
  → `ios/out/RindBench-v15.0-<port>.ipa`, **unsigned**.
  Bundle ID `ai.kixel.rindbench`, the same as the Android package. Earlier builds
  use separate app IDs and can stay installed beside the new one. Before
  uninstalling an old build, use Files on iOS to copy its saved `.json` and
  `.jsonl` reports out of the app's folder. On Android, copy the old package's
  reports from `/sdcard/Android/data/io.github.steelhead99x.rindbench/files/` with
  `adb pull`. Check that the copied reports open and cover the expected run IDs
  before uninstalling. If the old iOS build does not expose its reports in Files,
  keep it installed until you can export them. The new app starts with its own
  results directory.
  OpenSSL is vendored (built from source) by default; `CARGO_FEATURES= ios/build-ipa.sh` leaves it out.
- Android (Linux, SDK build-tools 35 + platform 35 + NDK, JDK 17+, rustup aarch64-linux-android):
  `JAVA_HOME=… CARGO_FEATURES="--features __bench_openssl" [COLLECTOR_HOST=<LAN address>] android/build-apk.sh` →
  `android/out/RindBench-android.apk` (no Gradle; debug-key signed). arm64-v8a only.
- Host smoke: `cargo run --release --example devbench-cli -- catalog|run '<json>'`.

## Run
- iPad: sign + install with your own Apple developer account (e.g. plumesign), start `tools/listen-devbench.sh`
  on the collector computer, open "RindBench", agree, Start.
- Android: `adb install -r RindBench-android.apk`;
  Start tries `127.0.0.1:9103` via `adb reverse`, then the optional
  `COLLECTOR_HOST` supplied at build time. Headless runs use an APK built with
  `DEVICE_RUNNER=1 android/build-apk.sh` (a normal build ignores `autostart`, `host` and `port`, since any app on the phone can start the launcher):
  `adb shell am start --activity-single-top -n ai.kixel.rindbench/.MainActivity --es preset quick --es libraries rind,ring --es sections AEADs --ez autostart true`;
  results also in `/sdcard/Android/data/ai.kixel.rindbench/files/`.
- iPad/iPhone headless (the same choices as Android's extras, as launch arguments):
  `xcrun devicectl device process launch --console --device UDID ai.kixel.rindbench -preset quick -libraries rind,ring -sections AEADs -autostart YES [-host H -port P]`.
  `-host`/`-port` override the collector baked in at build time.

### Contender

Enable Contender and consent to the lookup, then enter a six-character
RindBench Battle code or scan the battle’s QR link. RindBench reads the
battle from `moq-bench.dev`. **Open in browser** takes you to the live
battle page, which shows the current phase and offers Join while the lobby
is open. Looking up a battle sends no native benchmark results.

On iPhone and iPad, tap **Contender** in the app bar and enter the battle’s
code. **Open in Safari** opens the same live battle page. Leave the code
blank to start a new battle in Safari. The iOS Bench page puts results
delivery beside the run setup and keeps sharing consent in the footer.

## Device runners
Both apps support an unattended run with no one looking at the screen (on Android, only a `DEVICE_RUNNER=1` build):
- `autostart` waits 3 s after the list of tests loads, so a runner can capture the picker before the run starts.
  On iOS an autostart prints its `RINDBENCH_RUN` line on stderr, which `devicectl … --console` shows: `started:true` with `start`, `preset`, and the libraries and groups that run and missing, as Android's (without `host` and `port`), or `started:false` with the reason.
  On Android each launch with `autostart` starts one run, also when the app is already open (it arrives as a new intent) or a run has finished (its results stay until the library accepts the new start, so a refused or dropped launch leaves them shown). Such a launch shows the Bench tab, and one that brings the app back from the background starts once the app is on screen. A launch is dropped, not queued, when a run is going; leaving the app or the Bench tab before the run starts cancels it. Restoring the activity never starts a run. Each launch is taken whole as it arrives (its `libraries`, `sections`, `preset` and collector) and its run uses exactly that: what it leaves out is the default (every library, every group but the More ones, Quick, and the USB or built-in collector), never the last run's choice, and nothing that arrives after it changes it. One launch waits at a time; a newer one replaces it.
- For each visible screen state (`ready`, `run`, `done`), the app logs one line:
  `RINDBENCH_LAYOUT {"phase":"ready","w":390,"h":844,"wide":false,"folded":false,"fits":true,"clipped":[]}`.
  On Android it goes to logcat with tag `RindBench`. On iOS it goes to stderr (seen with `devicectl … --console`) and the device log.
  `w` and `h` are in points (iOS) or dp (Android).
- `fits` is false when the run controls are cut off or off screen, or when the run panel can't show its status or score. `"picker"` in `clipped` means some chips are out of view (they scroll inside the picker), which a short screen allows.
  On Android the library and group pickers open in sheets, so `folded` is always true and `clipped` never names `"picker"`; `"score"` there is the results preview, and `"status"` the status summary and View results button, either out of view in its scrolling pane. The `"title"` entry reports an app bar title that does not fit.
- On Android, each run that starts logs `RINDBENCH_RUN {"started":true,"start":N,"preset":…,"libraries":[…],"libraries_missing":[…],"sections":[…],"sections_missing":[…],"host":…,"port":…}` on tag `RindBench` as the start is accepted, so a runner can check that a launch ran its own selection: the library picks the run's rows then, so `libraries` and `sections` are the ones the run takes rows from, and the `_missing` ones those asked for that it takes no row from, either because the list has none (for example, a misspelt name) or because the libraries and groups picked share none. The native status carries the same as `libraries_run`, `libraries_missing`, `sections_run` and `sections_missing`, and each status a start writes carries its number as `acked_start` (and `run_start` once the run begins). A launch that doesn't start logs `RINDBENCH_RUN {"started":false,"reason":…}` instead, so each autostart launch gets exactly one outcome: the native start refused it, with its reason (as when it names no library or group that exists, or ones that share no test); the list of tests couldn't be read; a run is going; the Bench tab isn't shown, or the app or the tab was left before the run started; or a later launch or a start by hand replaced it while it waited.
  `--activity-single-top` delivers a launch to the app when it is already open; without it Android only brings the app forward and the launch is lost. A launch without `host` sends to the USB or built-in collector, not an earlier launch's `host`; one whose `host` is blank or not a string keeps the collector as it is. A runner launch's collector applies as it arrives (and again when the activity is restored), so runs by hand go there too; its own run takes the collector as resolved then, probed on its own, whatever arrives during the wait. A launch without `autostart` only preselects what a run by hand takes, each of `libraries`, `sections` and `preset` keeping its latest value.
  The native start decides on the spot, from the list of tests the app loaded with the same settings before Start was enabled; it never lists itself, so a start whose settings were never listed is refused ("the list of tests for these settings hasn't been loaded"). Android publishes the TLS fixture directory only after all bundled files copy successfully. A failed copy displays a catalog error, and a subsequent catalog load can retry. An autostart passes its launch's names to the native start as given, not as the picker shows them (the picker and preset show the launch while it waits), and waits for its collector's probe to answer before it starts. If no collector answers or the probe is still pending after six seconds, the run starts with local reports only, with an empty host and zero port in its start record. Android manual Start has the same six-second deadline. Changing the collector or withdrawing consent cancels a pending manual Start.
- Both platforms make one collector connection at Start and hand the connected socket to Rust. An unavailable collector or expired deadline produces a local-only run. On iOS, Stop or withdrawing consent during the connection wait cancels the pending run.
- The run itself ends with a `done` or `stopped` line at the collector.

## DIT and SHA-3: the A/B/C/D matrix for an iPad

rind's DIT and its SHA-3 instructions both change what a row measures on Apple
CPUs. Every `rind` row is timed holding `rind::cpu::Dit`, so it pays no
per-call toggle, and the `dit-per-call/*` rows time a few of them again without
the guard, paying one enter/exit per call. Neither shows what DIT itself or the
SHA-3 extension costs, so run the same app four times on each iPad, each a
separate build and a fresh app launch (rind reads the CPU's features once per
process):

| Run | Build | rind sees |
|---|---|---|
| A | `ios/build-ipa.sh PORT` | default: DIT set, SHA-3 instructions used |
| B | `RIND_DEVBENCH_DENY=sha3 ios/build-ipa.sh PORT` | no SHA-3 extension (`RIND_CPU_DISABLE_sha3`) |
| C | `RIND_DEVBENCH_DENY=dit ios/build-ipa.sh PORT` | rind sets no DIT, held or per call |
| D | `RIND_DEVBENCH_DENY=sha3,dit ios/build-ipa.sh PORT` | both |

`RIND_DEVBENCH_DENY` must list ids rind reads on the target (`src/deny.rs`;
`sse4.1` may be written with its dot): the build refuses an empty or
malformed entry, an id rind does not read there, or any build without
`--cfg rind_cpu_disable`, and the report's `cpu_denied` is that checked list.
`build-ios.sh` builds rind with `--cfg rind_cpu_disable`, without which rind
may ignore `RIND_CPU_DISABLE_<id>` (it reads it otherwise only with debug
assertions on, which a profile can turn off for rind alone), and the app
sets those variables before its first rind call, from `main` before `UIApplicationMain` starts any thread (`devbench_apply_denies`), because changing the environment is not safe once other threads may read it. A build that denies features and skips that call refuses to list or run. Android has no such point, since its process is multi-threaded before any app code runs, so `android/build-apk.sh` refuses to build with `RIND_DEVBENCH_DENY` set. Each set has its own cargo
target directory and its own `out/RindBench-v..-PORT-deny-<ids>.ipa`. The
report records the denied ids as `cpu_denied`, and every run's `device`
features include `FEAT_DIT` and `FEAT_SB`. Run all four builds for a comparable
hardware measurement.

What to compare, with the same rounds and sample settings in all four:

- A alone, a `dit-per-call/*` row against the held row it repeats: the
  per-call toggle.
- A against C, the `rind` rows: A runs with DIT held on, C without DIT, so A's
  `rind` minus C's is DIT's own slowdown on the instructions, if any; C's
  `dit-per-call/*` rows should match its held ones within noise.
- A against B, the `sha3-*` rows and the SHA-512 rows (rind's SHA-512 compress
  runs on the same `sha3` feature as Keccak): B's `rind` row without
  the SHA-3 extension against A's is what that extension is worth; it also
  shows whether a SHA-3 row's gap is DIT, the instructions, or neither.
  B against D separates the SHA-3 effect without DIT.
- The `dit-toggle/*` rows (run them as "More: dit_toggle") in A:
  `dit-per-call/dit-toggle/verify-empty` minus `dit-toggle/verify-empty`, and
  `hold-drop`, are one toggle with no other work, and `no-entry` is the floor;
  in C the verify-empty rows agree and `hold-drop` is not made.
