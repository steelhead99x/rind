// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-rustls's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

mod ctgrind;
mod hpke;
mod pair;
mod quic;
mod surfaces;
