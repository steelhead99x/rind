# [L] Add Bench, Learn, and Contender navigation to iOS RindBench

## Goal

iOS RindBench has native Bench, Learn, and Contender destinations with the
same supported functions as Android, ready for a fourth Contribute tab.

## Plan

- Keep the current benchmark controller as Bench, including device-runner
  launches. Use platform navigation that works on iPhone and iPad.
- Port Learn content and Contender’s supported session and pairing flows
  from Android. Reuse shared content and protocol behavior where practical.
- Build and exercise all three tabs and the Bench launch path on iOS.

## Hosts

- macos - iOS build and simulator
