// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH on PMULL, and on aws-lc's NEON code for CPUs without it.

use super::aes_gcm_vg::LazyVgKey;
use super::cpu::{HaveCryptoExt, HaveSha3};
use super::ghash_neon_armv8::NeonTable;
use super::ghash_pmull;
use crate::low;

#[derive(Clone)]
pub(crate) enum GhashTable {
    Pmull(PmullTable),
    /// NEON's, which the table picks when the CPU lacks the crypto extension.
    Neon(NeonTable),
}

impl GhashTable {
    pub(crate) fn new(h: u128) -> Self {
        match HaveCryptoExt::check() {
            Some(token) => Self::Pmull(PmullTable::new(h, token)),
            None => Self::Neon(NeonTable::new(&h.to_be_bytes())),
        }
    }
}

/// Powers of a GHASH key for PMULL, which only a `HaveCryptoExt` token builds.
#[derive(Clone)]
#[repr(C, align(16))]
pub(crate) struct PmullTable {
    /// H to H^8 in the layout `gcm_init_v8` writes, which s2n-bignum's
    /// AES-GCM kernels read: H, m(H, H^2), H^2,
    /// H^3, m(H^3, H^4), H^4, and so on to H^8, with each power's 64-bit
    /// halves swapped and m(A, B) holding the Karatsuba middle terms of A and
    /// B in its low and high halves. The four-way kernels read only the first
    /// six entries.
    pub(crate) htable: [[u64; 2]; 12],
    /// Whether AES-GCM runs the eight-way kernels, which need SHA3's `EOR3`.
    pub(crate) eight_way: Option<HaveSha3>,
    /// pyca/verified-garbage's AES-GCM key context, made on first use, for the
    /// AES-192 messages it is faster at, which only a core without the
    /// eight-way kernels runs it for. Not an `Option`: the table would then
    /// grow a vector's width.
    pub(crate) vg: LazyVgKey,
}

impl PmullTable {
    pub(crate) fn new(h: u128, token: HaveCryptoExt) -> Self {
        let mut htable = [[0; 2]; 12];
        // SAFETY: the token proves the CPU has PMULL.
        unsafe { ghash_pmull::init_asm(&mut htable, &h.to_be_bytes()) };
        let eight_way = HaveSha3::check();
        Self {
            htable,
            eight_way,
            vg: LazyVgKey::new(token),
        }
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`, held in the
    /// byte order of a block.
    fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        if input.is_empty() {
            return;
        }
        // SAFETY: only a `HaveCryptoExt` token builds `self`, proving the CPU
        // has PMULL.
        unsafe { ghash_pmull::ghash_asm(xi, &self.htable, input) }
    }
}

impl GhashTable {
    /// Wipes and frees what the table keeps on the heap, VG's key context:
    /// a whole-value wipe of a key holding this table, which skips its drop,
    /// must call this first.
    pub(crate) fn release(&mut self) {
        if let Self::Pmull(PmullTable { vg, .. }) = self {
            vg.wipe();
        }
    }
}

// SAFETY: integers only.
unsafe impl low::generic::zeroise::Zeroable for [u64; 2] {}

impl Drop for PmullTable {
    fn drop(&mut self) {
        low::zeroise(&mut self.htable);
    }
}

pub(crate) struct Ghash<'a> {
    pub(crate) table: &'a GhashTable,
    /// The running hash, in the byte order of a block, as every kernel holds
    /// it in memory.
    pub(crate) current: [u8; 16],
}

impl<'a> Ghash<'a> {
    pub(crate) fn new(table: &'a GhashTable) -> Self {
        Self {
            table,
            current: [0; 16],
        }
    }

    /// Input `bytes` to the computation.
    ///
    /// `bytes` is zero-padded, if required.
    pub(crate) fn add(&mut self, bytes: &[u8]) {
        let (blocks, tail) = bytes.as_chunks::<16>();
        self.add_blocks(blocks);
        if !tail.is_empty() {
            let mut last = [0u8; 16];
            #[expect(
                clippy::indexing_slicing,
                reason = "an as_chunks::<16> tail is under 16 bytes"
            )]
            last[..tail.len()].copy_from_slice(tail);
            self.add_blocks(&[last]);
        }
    }

    fn add_blocks(&mut self, blocks: &[[u8; 16]]) {
        match self.table {
            GhashTable::Pmull(table) => table.ghash(&mut self.current, blocks),
            GhashTable::Neon(table) => table.ghash(&mut self.current, blocks),
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::ghash as model;

    #[test]
    fn pairwise() {
        check(0, b"");
        check(0, b"hello");
        check(1, b"");
        check(1, b"hello");
        let k = 0x00112233_44556677_8899aabb_ccddeeffu128;
        check(k, b"hello");
        check(k, b"hello world!");
        check(k, &[b'a'; 32]);
        check(k, &[b'b'; 64]);
        check(k, &[b'c'; 512 + 64 + 32 + 16]);

        let mut pattern = [0; 512 + 64 + 32 + 16];
        for (i, p) in pattern.iter_mut().enumerate() {
            *p = i as u8;
        }
        check(k, &pattern);

        let k = 0xffeeeedd_ffeeeedd_ff0000dd_ff0000ddu128;
        for (i, p) in pattern.iter_mut().enumerate() {
            *p = 0xf0 | (i & 0xf) as u8;
        }
        check(k, &pattern);
    }

    // Checks both tables the CPU can build, not only the one it picks, in
    // one call and split at a block boundary.
    fn check(key: u128, input: &[u8]) {
        let tb = model::GhashTable::new(key);
        let mut b = model::Ghash::new(&tb);
        b.add(input);
        let fb = b.into_bytes();

        let mut tables = vec![GhashTable::Neon(NeonTable::new(&key.to_be_bytes()))];
        if let Some(token) = HaveCryptoExt::check() {
            tables.push(GhashTable::Pmull(PmullTable::new(key, token)));
        }
        for ta in &tables {
            let mut a = Ghash::new(ta);
            a.add(input);
            assert_eq!(a.current, fb, "for input: {input:02x?}");

            let split = input.len().min(16);
            let mut a = Ghash::new(ta);
            a.add(&input[..split]);
            a.add(&input[split..]);
            assert_eq!(a.current, fb, "for input: {input:02x?}, split");
        }
    }
}
