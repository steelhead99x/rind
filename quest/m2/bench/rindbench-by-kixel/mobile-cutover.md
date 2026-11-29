# [M] Cut over to one RindBench install per mobile platform

## Goal

Users of v13, RindBench All, or the older Android package can keep their reports
and switch to RindBench by kixel.ai with one launcher on each device.

## Plan

- Build and sign the canonical iOS and Android packages. Update build artifacts,
  install instructions, JNI exports, and runner commands together. Retain legacy
  names only where they identify old builds or data for migration.
- Export both JSON and JSONL from each old package before removing it. Confirm
  run IDs, contents, and readability through the report tooling. Provide a
  documented recovery path using the exported data.
- Test on iPad, iPhone, and Android. Verify Quick and Full, library and section
  pickers, local and collector output, USB and remote runners, refusals and
  restored state, the iOS Run again title, Android Learn, and Contender lookup
  by QR and manual code, including consent before network access.
- Compare the catalog against the old app and preserve supported feature and
  hardware variants, including OpenSSL and the DIT/SHA-3 matrix.

## Hosts

- macos - build and sign for iOS, then verify the cutover on iPhone and iPad
- linux - build the Android APK and verify the cutover on an Android device
