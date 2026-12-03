# [XS] Isolate Dart source-build assets per deployment target configuration

## Goal

`rind-dart/hook/build.dart`'s `build_from_source` path returns a final native library inside the configuration-specific `input.outputDirectory` (never overwriting another configuration's cached asset in `outputDirectoryShared`) and invalidates Cargo cleanly when Android API levels or Apple deployment target versions change.

## Plan

- `rind-dart/hook/build.dart:140, 190-191, 223` currently returns `outputDirectoryShared/target/$target/release/<dylib>` directly as `CodeAsset.file`. Because Dart's `package:hooks` caches `BuildOutput` per configuration hash while `outputDirectoryShared` is shared across configurations, building two different `targetNdkApi` or Apple deployment versions overwrites the first configuration's cached artifact (and parallel flavor builds race on the same path).
- Keep Cargo's shared compilation cache in `outputDirectoryShared/target/` for fast incremental builds, then copy the built dylib into the configuration-specific `input.outputDirectory` and return that path in `CodeAsset.file` (matching standard `package:hooks` practice).
- Check Cargo invalidation for Apple deployment targets: first test whether current `rustc`/Cargo already rebuilds both Rust and `cc`-compiled objects when `MACOSX_DEPLOYMENT_TARGET` or `IPHONEOS_DEPLOYMENT_TARGET` change. If they do not, use a per-deployment-target `--target-dir` subdirectory rather than adding `-Clink-arg=-m...version-min=...` (which conflicts with `rustc`'s own flag and misses `cc`-built objects).
- Verify by building two configurations for the same architecture with different deployment minima, revisiting the first, and inspecting the bundled binary's minimum deployment version (`otool -l` / `vtool` on Apple or `readelf` / API check on Android).

## Closes

- [#1322](https://github.com/kixel-ai/rind/issues/1322)
