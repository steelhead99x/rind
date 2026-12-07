// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! pyca/verified-garbage's AVX-512 IFMA X25519 ladder and Ed25519
//! verification, re-encoded for AVX-IFMA by `admin/avx-ifma`, for CPUs that
//! have IFMA in its VEX encoding and no AVX-512, such as Arrow Lake.
//!
//! These are not VG's bytes. The transform re-encodes each EVEX instruction
//! on ymm registers as its VEX form, one for one, and where VG's ladder holds
//! three 256-bit accumulators in ymm16 to ymm18, which VEX cannot name, it
//! renames each live range onto a ymm register dead throughout it, or keeps it
//! in that register while a 96-byte stack frame around the ladder's loop (not
//! the red zone, which Windows lacks) saves what it displaces, and zeroes the
//! frame after the loop, since the proof below needs both machines' stacks
//! equal once the frame is freed. AGENTS.md's clause keeping a proven
//! routine's wipes covers this one, until
//! `quest/m4/verified/x25519-ifma-spill-wipe.md` extends the proof to drop
//! it. No other instruction, branch, or memory access changes, but for the
//! exchange routine's closing wipe of zmm16 to zmm31,
//! which it drops, since nothing writes them. The frame only moves the
//! stack down by its size, which each routine's stated stack bound counts.
//!
//! `proofs/verified-garbage/AvxIfma/` proves the exchange meets VG's X25519
//! contract, functional and constant-time, from VG's Lean theorem of its own
//! code; verification renames nothing, so it is VG's code with VEX encodings,
//! which VG's theorem covers. `admin/prove vg` checks these functions are the
//! code those proofs are about, byte for byte, and cosimulates each VEX
//! instruction against VG's model. `admin/ct-sde` also checks the ladder's
//! trace under an Arrow Lake model, as `admin/ctgrind` never takes the tier
//! (valgrind hides AVX-IFMA from `cpuid`), and the tests check them against
//! s2n-bignum, rind's own Ed25519, aws-lc-rs, and Wycheproof.

pub(crate) mod vg_ed25519_verify_avx2_ifma;
pub(crate) mod vg_ed25519_verify_equation_ifma;
pub(crate) mod vg_x25519_exchange_ifma;
pub(crate) mod vg_x25519_ifma;

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    const SOURCES: [&str; 4] = [
        include_str!("vg_ed25519_verify_avx2_ifma.rs"),
        include_str!("vg_ed25519_verify_equation_ifma.rs"),
        include_str!("vg_x25519_exchange_ifma.rs"),
        include_str!("vg_x25519_ifma.rs"),
    ];

    // The converter's own instructions must not use the red zone, which
    // Windows x86_64 lacks: none of its text lines has a memory operand
    // below the stack pointer, and a routine that spills allocates its slots
    // with one `lea` and frees them with another before any of its returns,
    // so the stack pointer is the caller's again there. The `.byte` lines
    // are VG's instructions, unchanged, which this test cannot read.
    #[test]
    fn spills_stay_above_the_stack_pointer() {
        for source in SOURCES {
            let asm: Vec<&str> = source
                .lines()
                .filter(|line| !line.starts_with("//"))
                .map(|line| line.trim_start().trim_start_matches("r#\""))
                .collect();
            let adjust = |line: &str| -> Option<i64> {
                let offset = line.strip_prefix("lea ")?.strip_suffix("(%rsp), %rsp")?;
                offset.parse().ok()
            };
            let mut allocs = 0;
            let mut depth = 0;
            for line in &asm {
                let below = line.contains("-") && line.contains("(%rsp)");
                assert!(!below || adjust(line).is_some(), "red zone access: {line}");
                if let Some(offset) = adjust(line) {
                    allocs += usize::from(offset < 0);
                    depth -= offset;
                    assert!(depth >= 0, "frees more than it allocated: {line}");
                }
                if *line == ".byte 0xc3" {
                    assert_eq!(depth, 0, "returns with its frame allocated");
                }
            }
            assert!(allocs <= 1, "one allocation");
        }
    }
}
