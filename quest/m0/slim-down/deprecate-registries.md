# [M] Mark sunsetted packages deprecated on pub.dev, PyPI, crates.io, and GitHub Releases, and publish no-fix advisories

## Goal

Every sunsetted package already published to a public registry or GitHub Releases (`rind` and `rind_cryptography` on pub.dev; `pyrind` and `pyrind-cryptography` on PyPI; `rind-openmls`, `rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, and `rind-rand-core` on crates.io; and `rind-openssl-v*` on GitHub Releases) displays a registry-visible deprecation/discontinued notice pointing users to open an issue at `https://github.com/kixel-ai/rind/issues` if they want support revived, while leaving existing versions downloadable. In addition, the two unpatched security findings in the already-published Dart (`rind` native-heap secret staging buffers) and Python (`pyrind-cryptography` duplicate GCM tag and non-buffer input coercion) packages from [kixel-ai/rind#1787](https://github.com/kixel-ai/rind/pull/1787) receive published "no patched version / package discontinued" GitHub Security Advisories so downstream scanners (`pip-audit`, Dependabot, GitHub Advisory Database) warn users.

Non-goals: yanking working published versions, shipping security fixes for retired bindings, or deleting GitHub release history.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ drive Chrome (using the `browser` skill) to mark sunsetted packages discontinued/archived with a link to `https://github.com/kixel-ai/rind/issues` if someone wants them revived (rejected: skipping registry cleanup).

Because crates.io and PyPI require trusted publishing through `release.yml` on `main` (`CONTRIBUTING.md` notes every published crate enables "require trusted publishing", so API tokens cannot publish after removal), publish the final deprecation metadata patches before [remove-unused-adapters](/quest/m0/slim-down/remove-unused-adapters.md) and [remove-python](/quest/m0/slim-down/remove-python.md) delete the crates and trusted-publishing workflows:

- **crates.io** (`rind-openmls`, `rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`):
  - Publish one final patch release of each crate through `release.yml`'s trusted-publishing route on `main` whose `Cargo.toml` `description` and `README.md` open with a deprecation banner stating the crate is unmaintained and linking `https://github.com/kixel-ai/rind/issues` if a user wants support revived (so the notice renders directly on crates.io's crate page; never yank working versions). Optionally file RustSec `unmaintained` advisories as a follow-up if desired.
- **PyPI** (`pyrind`, `pyrind-cryptography`):
  - Update each project's `pyproject.toml` description/URLs and `README.md` with the deprecation notice and `https://github.com/kixel-ai/rind/issues` link and publish one final metadata release through `release.yml`'s trusted PyPI publishing jobs before `remove-python` removes them, then drive the maintainer's logged-in Chrome via the `browser` skill (`https://pypi.org/manage/project/pyrind/settings/` and `https://pypi.org/manage/project/pyrind-cryptography/settings/`) to archive both projects so PyPI displays the archived/unmaintained banner.
- **pub.dev** (`rind`, `rind_cryptography`):
  - Drive the maintainer's logged-in Chrome via the `browser` skill to each package's Admin tab (`https://pub.dev/packages/rind/admin` and `https://pub.dev/packages/rind_cryptography/admin`) and mark both packages discontinued (linking to `https://github.com/kixel-ai/rind/issues` via the package metadata / repository tracker).
  - Verify that both packages have automated publishing disabled and that the repository's `pub.dev` deployment environment no longer grants release access. The [Dart removal](https://github.com/kixel-ai/rind/pull/1820) deletes the workflows only.
- **GitHub Releases** (`rind-openssl-v*`):
  - Prepend a deprecation banner linking `https://github.com/kixel-ai/rind/issues` to the latest `rind-openssl-v*` GitHub release notes (via `gh release edit`) so users downloading prebuilt provider libraries see that `rind-openssl` is discontinued.
- **No-fix security advisories for retired Dart and Python packages:**
  - Publish "no patched version (package discontinued)" GitHub Security Advisories (GHSAs) covering:
    1. `rind` on pub.dev (`<= 0.3.0`, including `0.2.0`): native C-heap staging buffers in `pbkdf2.dart`, `argon2.dart`, and `rsa.dart` are freed without zeroization; advise users to migrate away or treat Dart FFI secret buffers as unwiped.
    2. `pyrind-cryptography` on PyPI (all published versions): `_GcmDecryptor.finalize_with_tag` silently overrides a constructor-supplied tag and CBC/GCM/KDF entry points coerce `int` inputs via `bytes(...)` instead of raising `TypeError`; advise users to migrate to `pyca/cryptography`.
- Verify every pub.dev, PyPI, crates.io, and GitHub Release page shows its discontinued/archived/deprecation notice with the `https://github.com/kixel-ai/rind/issues` link, and verify both GHSAs are published.

## Related

- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - removes Python binding from the repo
- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - removes unused Rust adapters from the repo
