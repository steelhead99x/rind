# [S] Test pyrind's source distribution on PyPy and free-threaded CPython

## Goal

`pyrind`'s source distribution builds, installs, and passes its known-answer and buffer test suites on both PyPy and free-threaded CPython in CI (matching `rind-python/README.md`'s promise), and importing `_rind` on free-threaded CPython is verified to keep the GIL disabled.

## Plan

- `rind-python/README.md:133-135` directs PyPy and free-threaded CPython users to the source distribution, and `rind-python/src/lib.rs:121-150` writes raw-FFI buffer extraction explicitly for free-threaded CPython, yet `.github/workflows/python.yml:209-234` only tests the sdist on CPython 3.11 with a one-line SHA-256 smoke check.
- Audit all `#[pyclass]` types, `PublicKeyCell` (`PyOnceLock`), and raw-FFI buffer code in `rind-python/src/` for free-threaded safety (`Sync` / mutable state / `PyObject_GetBuffer`), since PyO3 0.30's `#[pymodule]` defaults to `gil_used = false`. Also check whether `abi3-py311` in `rind-python/Cargo.toml` and `pyproject.toml` metadata work cleanly on both PyPy and free-threaded CPython builds.
- In `.github/workflows/python.yml`, build the sdist once and install that archive in clean Linux environments on one supported PyPy and one free-threaded CPython (e.g., 3.13t/3.14t). Assert the active interpreter, assert `sys._is_gil_enabled() is False` after `import pyrind` on the free-threaded run, and run the existing known-answer and buffer tests (including strided `memoryview` cases).

## Closes

- [#1345](https://github.com/kixel-ai/rind/issues/1345)
