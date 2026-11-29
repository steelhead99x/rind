# RindBench architecture

RindBench by kixel.ai shares the [rind](../README.md) peel mark, lime accent
and app name across iOS and Android. The mobile release identity is
`ai.kixel.rindbench`. The Android APK, iOS IPA and desktop CLI use the same
standalone `rind-devbench` Rust workspace. See the [README](README.md) for
build commands and report migration.

| Platform | Entry point | Catalog and run state | Reports |
| --- | --- | --- | --- |
| Android arm64 | Java Bench UI, JNI into Rust | Native catalog loaded off the UI thread; status polled for progress and results | App-specific files; optional USB reverse or Wi-Fi collector |
| iPhone and iPad arm64 | Objective-C Bench UI, C ABI into Rust | Native catalog, Quick/Full controls and polled status | App Documents exposed through Files; optional configured TCP collector |
| Desktop | `devbench-cli` example | Rust catalog and JSON run configuration | Explicit output directory, optional TCP collector and final status on stdout |

Android also has Learn and Contender tabs. After consent, Contender accepts
a six-character code or a QR link from the public RindBench Battle service.
It reads the battle and its phase through the public API. Joining and
watching use the browser. The lookup is separate from the native benchmark
runner and its reports. iOS offers the same public battle page from its
Contender button, which validates a typed code and hands navigation to
the default browser. The iOS Bench header and footer keep the Details, delivery, and
consent controls in the same roles as Android.

## Catalog and execution

`criterion-benches/` contains the last Criterion-based `rind-bench` snapshot,
adapted to list and run rows in-process. `src/ops.rs` maps row IDs to the
operations in `admin/bench-report`. Additional rows appear in the “More”
groups. `rind-bench` now uses Swole and retains the row IDs. New upstream
rows still need to be copied into this snapshot until the
[Swole integration quest](../quest/m2/bench/devbench-swole.md) lands.

The Rust core validates the requested combination against the catalog for
the same configuration, acknowledges the selection, starts a background
worker, and exposes progress and results to the caller. Both apps show an
on-device comparison. Android opens detailed results in a sheet. iOS exposes
the full report through Files. Android records the runner's selection and keeps its collector
card's address lookup separate from the run's connection. On both platforms,
manual and automatic starts have a six-second deadline. The platform hands
Rust the connection that succeeded, so a one-shot listener receives the run
without a second connection. If no collector connects in time, reports stay
local. Withdrawing consent cancels a pending manual Start. Changing the
collector on Android or tapping Stop on iOS also cancels it.

```mermaid
flowchart LR
    Benches["rind-bench Criterion snapshot"] --> Core
    Ops["bench-report operation map"] --> Core
    Android["Android Bench UI"] <-->|"JNI: catalog, run and status"| Core["Rust runner"]
    iOS["iPhone and iPad Bench UI"] <-->|"C ABI: catalog, run and status"| Core
    CLI["Desktop CLI"] <-->|"Rust API: catalog, run and status"| Core
    Android --> Probe["Bounded collector connection at Start"]
    iOS --> Probe
    Probe -->|"Connected TCP socket or local only"| Core
    Core --> DB["Local JSONL and JSON"]
    Core -->|"Optional plain TCP"| Listener["Operator's collector"]
    Listener -->|"import-device.py"| Imported["Per-run schema-1 JSON"]
```

## Report data

A JSONL file and the optional collector stream carry the same event format.
The final `report` event contains the same schema-1 data as the standalone
JSON. A report records the revision, toolchain, comparison libraries,
platform capabilities, CPU feature overrides, timing settings, per-row
results and errors. A row records raw samples. The report uses the median
of each round's median, with the smallest and largest round medians as
descriptive bounds. A stopped run can contain partial results.

```mermaid
flowchart LR
    Start["start: run ID, revision, device and schedule"] --> Timing["row: benchmark ID, operation, library, round and samples"]
    Start --> Error["error: row or setup failure"]
    Timing --> Round["round: number and elapsed time"]
    Round --> End["done or stopped"]
    Error --> End
    End --> Report["report: metadata, errors and summary rows"]
    Report --> JSON["Standalone schema-1 JSON"]
```

Collector failures affect the stream independently of the local files.
A local file error appears in the run status and in the mobile finish
screen. The desktop CLI exits nonzero when a requested local report fails.
The collector is plain TCP, so share timings and device details only with
a collector you intend to use. Reports from legacy app IDs live in their
old app sandboxes. Export and verify those results before removing an old
install.

## Production website

[rind.kixel.ai](https://rind.kixel.ai) is the upstream production site.
Its [GitHub Actions workflow](../.github/workflows/site-deploy.yml)
builds the Astro site with Bun and publishes the assets through
[Wrangler](../site/deploy/wrangler.jsonc). It serves the landing page,
benchmark filters, verification coverage, adapter guides, Markdown pages,
and discovery files. It has no report intake API. Neither the mobile
collector nor the desktop CLI publishes to the site.

```mermaid
flowchart LR
    Main["kixel-ai/rind main"] --> Build["GitHub Actions: Bun and Astro"]
    Inputs["Docs, checked-in reports, proof inventory and brand assets"] --> Build
    Build -->|"Static assets"| Deploy["Wrangler"]
    Deploy --> Site["Cloudflare Worker: rind.kixel.ai"]
    Site --> Pages["Home, benchmarks, verification, adapters and Markdown"]
```

The production deploy job is restricted to the upstream repository. The fork
builds and checks the same site locally. A fork demo would need a separate
deployment configuration, hostname and credentials.

## Planning and release

The [release and Contribute plan](https://github.com/steelhead99x/rind/pull/370)
tracks platform sign-off and the proposed contribution path. The first
Contribute milestone is a fork-scoped catalog and an isolated Linux runner
with a reviewed publication step. Mobile and web contribution interfaces
follow that pilot. The current app and production site use the paths
documented above.

```mermaid
flowchart LR
    Run["Build and verify the Android, iOS and desktop runner"] --> Approval["Kixel release approval"]
    Export["Verify legacy report backup"] --> Cutover["Retire legacy installs"]
    Approval --> Cutover
    Swole["Swole quest"] --> Shared["Use current rind-bench rows directly"]
    Plan["Contribute plan"] --> Pilot["Fork catalog and isolated Linux runner"]
    Pilot --> Review["Review results and approve publication"]
    Review --> Clients["Planned mobile and web interfaces"]
```
