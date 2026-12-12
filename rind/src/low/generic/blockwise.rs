// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// `used` first, so a context that holds its chaining value then this can
// start the buffer on a 16-byte boundary on 64-bit targets: see
// `copy_lanes`.
#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct Blockwise<const N: usize> {
    used: usize,
    buffer: [u8; N],
}

// All zeroes is empty: nothing used.
impl<const N: usize> crate::low::Zeroable for Blockwise<N> {}

impl<const N: usize> Blockwise<N> {
    pub(crate) const fn new() -> Self {
        Self {
            buffer: [0u8; N],
            used: 0,
        }
    }

    /// Adds `bytes`, passing each run of whole blocks to `state` in order and
    /// holding the rest: what is short of a whole block, or the last whole
    /// block until more follows, so a hash can compress it with its padding
    /// in one call.
    // Inlined for the reason `high::hash::HashContext::update` gives.
    #[inline(always)]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "used <= N always, and bytes.len() <= N - used on the add, so used + bytes.len() <= N"
    )]
    pub(crate) fn update(&mut self, bytes: &[u8], state: &mut impl UpdateBlocks) {
        let used = self.used;
        // A short update, such as a one-byte one, only copies. Storing
        // `used` first, and leaving blocks to another function, lets it
        // save no registers and tail-call the copy.
        if bytes.len() <= N - used {
            self.used = used + bytes.len();
            copy_lanes::<N>(&mut self.buffer[used..used + bytes.len()], bytes);
        } else {
            self.complete_blocks(bytes, state);
        }
    }

    /// As [`Self::update`], for `bytes` longer than the room left.
    #[inline(never)]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "used <= N always; bytes is longer than the N - used bytes of room, so at least one byte follows the head; N is a block size, never 0"
    )]
    fn complete_blocks(&mut self, mut bytes: &[u8], state: &mut impl UpdateBlocks) {
        let used = self.used;
        if used > 0 {
            let (head, rest) = bytes.split_at(N - used);
            self.buffer[used..].copy_from_slice(head);
            state.update_blocks(&self.buffer);
            bytes = rest;
        }

        // Holds the last 1 to N bytes.
        let (whole, rest) = bytes.split_at((bytes.len() - 1) / N * N);
        if !whole.is_empty() {
            state.update_blocks(whole);
        }
        self.buffer[..rest.len()].copy_from_slice(rest);
        self.used = rest.len();
    }

    // Only Poly1305 uses it.
    #[cfg(any(
        rind_backend = "x86_64",
        all(rind_backend = "portable", target_pointer_width = "64"),
        rind_poly1305_32,
        test
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "used <= N always, and take <= space = N - used, so used + take <= N"
    )]
    pub(crate) fn add_leading<'a>(&mut self, bytes: &'a [u8]) -> &'a [u8] {
        if self.used == 0 {
            return bytes;
        }

        let space = N - self.used;
        let take = core::cmp::min(bytes.len(), space);
        let (taken, returned) = bytes.split_at(take);
        self.buffer[self.used..self.used + take].copy_from_slice(taken);
        self.used += take;
        returned
    }

    // Only Poly1305 uses it.
    #[cfg(any(
        rind_backend = "x86_64",
        all(rind_backend = "portable", target_pointer_width = "64"),
        rind_poly1305_32,
        test
    ))]
    pub(crate) fn take(&mut self) -> Option<[u8; N]> {
        if self.used == N {
            self.used = 0;
            Some(self.buffer)
        } else {
            None
        }
    }

    // Only Poly1305's tail reads it.
    #[cfg(any(
        rind_backend = "x86_64",
        all(rind_backend = "portable", target_pointer_width = "64"),
        rind_poly1305_32,
        test
    ))]
    pub(crate) fn peek_remaining(&self) -> Option<&[u8]> {
        if self.used > 0 {
            Some(&self.buffer[..self.used])
        } else {
            None
        }
    }

    /// The bytes [`Self::update`] holds, up to one whole block.
    pub(crate) fn buffered(&self) -> &[u8] {
        &self.buffer[..self.used]
    }

    // Only Poly1305 uses it.
    #[cfg(any(
        rind_backend = "x86_64",
        all(rind_backend = "portable", target_pointer_width = "64"),
        rind_poly1305_32,
        test
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Poly1305 adds its under-N-byte remainder only once used is 0, or when the remainder is empty"
    )]
    pub(crate) fn add_trailing(&mut self, trailing: &[u8]) {
        self.buffer[..trailing.len()].copy_from_slice(trailing);
        self.used += trailing.len();
    }
}

/// Copies `src` into `dst`, which must be as long and at most `N` bytes, in the stores a hash's
/// finish loads it back with: 16-byte lanes, then 8, 4, 2, and 1 bytes.
///
/// A load that spans two stores still in flight cannot take its bytes from
/// them, and waits for both to reach the cache, stalling the finish that
/// follows an update. A `memcpy` of 17 to 63 bytes writes two overlapping
/// stores that SHA-256's 16-byte loads span: on Zen 5 that made a 64-byte
/// `digest::Context` hash 40% slower.
// A loop over whole lanes would become a `memcpy` call; this one, with its
// count bounded and its exit inside, unrolls into the lanes instead.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i <= src.len() = dst.len(): i grows by a lane only after src.len() - i was checked to hold it"
)]
fn copy_lanes<const N: usize>(dst: &mut [u8], src: &[u8]) {
    let mut i = 0;
    for _ in 0..N / 16 {
        if src.len() - i < 16 {
            break;
        }
        dst[i..i + 16].copy_from_slice(&src[i..i + 16]);
        i += 16;
    }
    if src.len() - i >= 8 {
        dst[i..i + 8].copy_from_slice(&src[i..i + 8]);
        i += 8;
    }
    if src.len() - i >= 4 {
        dst[i..i + 4].copy_from_slice(&src[i..i + 4]);
        i += 4;
    }
    if src.len() - i >= 2 {
        dst[i..i + 2].copy_from_slice(&src[i..i + 2]);
        i += 2;
    }
    if src.len() > i {
        dst[i] = src[i];
    }
}

/// A hash's chaining value, which [`Blockwise::update`] passes whole blocks.
///
/// A trait rather than a closure, which Aeneas cannot translate when it
/// borrows the state mutably, so `proofs/` can prove SHA-512.
pub(crate) trait UpdateBlocks {
    /// Adds `blocks`, a whole number of blocks, to the hash computation.
    fn update_blocks(&mut self, blocks: &[u8]);
}

/// Splits the end of `message`, for a Merkle-Damgard hash of `N`-byte blocks
/// closed by an `L`-byte length: the whole blocks to compress first, then the
/// rest, under two blocks, for [`pad`]. Where the padding fits after the
/// message's last whole block, the rest takes that block too, so one call
/// compresses both, and the routine's entry and exit and the chaining value's
/// trip through memory come once fewer.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "N is a block size, never 0, and L < N; tail = len % N, so len - tail is a multiple of N, at least N on the branch that subtracts N"
)]
pub(crate) fn split_tail<const N: usize, const L: usize>(message: &[u8]) -> (&[u8], &[u8]) {
    let tail = message.len() % N;
    let start = if tail + 1 + L <= N && message.len() >= N {
        message.len() - tail - N
    } else {
        message.len() - tail
    };
    message.split_at(start)
}

/// `rest`, under two blocks, padded in `last`, which must be zeroed.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "N is a block size, never 0, and L < N; rest is split_tail's, under one block or one block plus a tail the padding fits after, so rest.len() < padded - L and padded <= 2 * N"
)]
pub(crate) fn pad<'l, const N: usize, const L: usize>(
    rest: &[u8],
    length: [u8; L],
    last: &'l mut [[u8; N]; 2],
) -> &'l [u8] {
    let padded = if rest.len() % N + 1 + L <= N {
        rest.len() / N * N + N
    } else {
        rest.len() / N * N + 2 * N
    };
    let last = &mut last.as_flattened_mut()[..padded];
    last[..rest.len()].copy_from_slice(rest);
    last[rest.len()] = 0x80;
    last[padded - L..].copy_from_slice(&length);
    last
}

/// SHA-256's digest of its chaining value `h`: each word, big-endian.
// Indexes rather than zipping `as_chunks_mut`, which Aeneas cannot translate,
// so `proofs/` can prove the encoding. Inline, so the digest is written where
// its caller keeps it, rather than returned through memory a copy then loads.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < 8 = h.len(), so (i + 1) * 4 <= 32 = r.len()"
)]
pub(crate) fn sha256_digest(h: &[u32; 8]) -> [u8; 32] {
    let mut r = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        r[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    r
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    // Every length a block of either size buffers, so each piece of the
    // copy, alone and after whole lanes, is checked.
    #[test]
    fn copy_lanes_copies() {
        fn check<const N: usize>() {
            let src: Vec<u8> = (1..=N as u8).collect();
            for len in 0..=N {
                let mut dst = [0u8; N];
                copy_lanes::<N>(&mut dst[..len], &src[..len]);
                assert_eq!(dst[..len], src[..len], "{N}-byte block, {len} bytes");
                assert!(dst[len..].iter().all(|&b| b == 0));
            }
        }
        check::<64>();
        check::<128>();
    }
}
