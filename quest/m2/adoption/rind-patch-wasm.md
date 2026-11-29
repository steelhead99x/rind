# [XS] rind-patch forwards ring's browser feature

## Goal

A binary that patches ring with [rind-patch](https://github.com/kixel-ai/rind-patch) and builds for `wasm32-unknown-unknown` gets the browser's random source when a dependency asks ring for it, as quinn-proto does with `wasm32_unknown_unknown_js`, instead of failing in getrandom's build.

## Plan

`cargo info rind-ring` lists `wasm32_unknown_unknown_js = [dep:getrandom, getrandom/wasm_js]` on 0.17.4, the current release. 0.17.3 has no such feature. The shim on kixel-ai/rind-patch still declares `wasm32_unknown_unknown_js` and forwards nothing.

Land this in that repo's `ring/Cargo.toml` (a push from this session got 403, and forking the repo did too):

- `wasm32_unknown_unknown_js = ["rind-ring/wasm32_unknown_unknown_js"]`
- `rind-ring = { version = "0.17.4", default-features = false }`, so Cargo cannot pick an older 0.17 that lacks the feature
- Replace the comment that the features other than `alloc` and `std` change nothing: this one reaches rind-ring and turns on getrandom's `wasm_js`

Checked against this checkout's rind-ring, with the shim only on a local path. A crate whose only dependency is ring with `wasm32_unknown_unknown_js` enabled: `cargo check --target wasm32-unknown-unknown` exits 0 with the forward, and without it getrandom 0.4.3 fails its build (`compile_error` asking for `wasm_js`). `patch/fixture` still does not link as a wasm binary: quinn-proto wants `web_time::Instant` on that target and the fixture passes `std::time::Instant`. quinn-proto 0.11.19 also enables getrandom 0.4's `wasm_js` itself, so the fixture does not show the failure; a crate that only asks ring for the feature does.

## Waiting

- kixel-ai/rind-patch: commit on main, in `ring/Cargo.toml`, `wasm32_unknown_unknown_js = ["rind-ring/wasm32_unknown_unknown_js"]` and `rind-ring = { version = "0.17.4", default-features = false }`, and stop saying that feature changes nothing. rind-ring 0.17.4 already has the feature (`cargo info rind-ring`). A push and a fork from this session returned 403. Done when main forwards the feature and a wasm32-unknown-unknown crate that enables ring's feature, without enabling getrandom's `wasm_js` itself, compiles.
