// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind's integration tests, one binary so the workspace links one test
//! executable per crate rather than one per file. The crosschecks, which
//! admin/test-scope builds only for the families they cover, and the tests
//! that install a `#[global_allocator]` keep binaries of their own.

mod aws_lc;
mod build;
mod cctv;
#[cfg(all(feature = "ml-dsa", feature = "slh-dsa"))]
#[path = "../common/mod.rs"]
mod common;
mod cpu;
#[cfg(all(feature = "ml-dsa", feature = "slh-dsa"))]
mod debug;
#[cfg(all(feature = "ml-dsa", feature = "slh-dsa"))]
mod wycheproof;

#[path = "../../../rind/src/test/file_test.rs"]
mod file_test;
mod unit;
#[path = "../../../rind/src/test/vectors.rs"]
mod vectors;
