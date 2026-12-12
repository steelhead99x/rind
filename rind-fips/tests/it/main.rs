// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-fips's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

mod aes;
mod agreement;
mod cpu;
mod crosschecks;
mod digest;
mod integrity;
mod kem;
mod mac;
mod self_test_failure;
mod signature;
mod wycheproof;
