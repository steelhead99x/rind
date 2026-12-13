// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-aead's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

mod aead;
mod ctgrind;
mod surface;
mod upstream;
mod zeroing;
