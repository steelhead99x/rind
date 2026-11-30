# [L] Spend emulation time on the behavior each tool checks

## Goal

Reduce elapsed time and runner-hours for rind's instrumented test suites while exercising the same rind inputs, backends, CPU tiers and safety properties.

## Plan

Time a representative slow row of ctgrind, SDE, Miri or one of the remaining armv7 QEMU rows (ctgrind’s armv7-qemu or the Cortex-A15 tier in sh/armv7.sh). Keep the [CI speed epic’s coverage and cadence decisions](/quest/m0/ci-speed/README.md). Attribute setup, independent reference calculations and execution of rind separately. Move expensive fixture or reference work to native execution where the result is target independent. Replay identical inputs and expected results against the target implementation. Keep target-dependent setup, unsafe operations, secret markings and the checked calls under the tool that observes them.

Preserve each model's unsupported-instruction checks, including where two models execute the same valid path. Compare the old and new case sets and outputs, exercise the existing failure signal, and record wall and CPU costs for the same row. Apply the approach to other rows where the profile supports it.
