// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ESP32-S3 SHA-512 through the ESP-IDF 5.5 SHA peripheral driver.

#[cfg(not(rind_esp32s3_sha512_hardware))]
use tests::esp32s3_sha512;

use super::{Blockwise, Sha512Context, UpdateBlocks, pad, split_tail};
#[cfg(rind_esp32s3_sha512_hardware)]
use crate::low::esp32s3_sha512;

const BLOCK: usize = Sha512Context::BLOCK_SZ;
const BATCH_BLOCKS: usize = 128;

#[derive(Clone, Copy)]
struct State {
    // The registers expose the digest bytes in little-endian bus words.
    words: [u32; 16],
    blocks: u64,
}

impl State {
    const fn new() -> Self {
        Self {
            words: [0; 16],
            blocks: 0,
        }
    }

    fn digest(self) -> [u8; 64] {
        let mut digest = [0; 64];
        for (bytes, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(self.words) {
            *bytes = word.to_le_bytes();
        }
        digest
    }
}

impl UpdateBlocks for State {
    fn update_blocks(&mut self, blocks: &[u8]) {
        for batch in blocks.as_chunks::<BLOCK>().0.chunks(BATCH_BLOCKS) {
            esp32s3_sha512::compress(&mut self.words, batch, self.blocks == 0);
            self.blocks = self.blocks.saturating_add(batch.len() as u64);
        }
    }
}

/// The public digest's context. Keyed hash users keep their software context.
#[derive(Clone, Copy)]
pub(crate) struct Context {
    state: State,
    buffer: Blockwise<BLOCK>,
}

impl Context {
    pub(crate) const fn new() -> Self {
        Self {
            state: State::new(),
            buffer: Blockwise::new(),
        }
    }

    pub(crate) fn update(&mut self, bytes: &[u8]) {
        self.buffer.update(bytes, &mut self.state);
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "a u64 block count times 128 plus a length, times 8, is under 2^76"
    )]
    pub(crate) fn finish(&self) -> [u8; Sha512Context::OUTPUT_SZ] {
        let mut state = self.state;
        let bytes = self.buffer.buffered();
        let bits = (u128::from(state.blocks) * BLOCK as u128 + bytes.len() as u128) * 8;
        let (blocks, rest) = split_tail::<BLOCK, 16>(bytes);
        state.update_blocks(blocks);
        let mut last = [[0; BLOCK]; 2];
        state.update_blocks(pad(rest, bits.to_be_bytes(), &mut last));
        state.digest()
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::super::Sha512Context;
    use super::{BATCH_BLOCKS, BLOCK, Context};

    /// The driver's contract, in software: it starts from SHA-512's initial
    /// value on the first batch, else from `words`, takes a bounded batch,
    /// and leaves the digest bytes in little-endian bus words.
    pub(super) mod esp32s3_sha512 {
        use super::super::super::Sha512State;
        use super::super::{BATCH_BLOCKS, BLOCK};

        #[expect(
            clippy::arithmetic_side_effects,
            reason = "i < 8 indexes 2 * i + 1 < 16 words"
        )]
        pub(crate) fn compress(words: &mut [u32; 16], blocks: &[[u8; BLOCK]], first: bool) {
            assert!(!blocks.is_empty() && blocks.len() <= BATCH_BLOCKS);
            let mut h = Sha512State::new().h;
            if !first {
                for (i, h) in h.iter_mut().enumerate() {
                    let hi = words[2 * i].to_le_bytes();
                    let lo = words[2 * i + 1].to_le_bytes();
                    *h = u64::from_be_bytes([
                        hi[0], hi[1], hi[2], hi[3], lo[0], lo[1], lo[2], lo[3],
                    ]);
                }
            }
            Sha512State::compress(&mut h, blocks.as_flattened());
            for (i, h) in h.iter().enumerate() {
                let bytes = h.to_be_bytes();
                words[2 * i] = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
                words[2 * i + 1] = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
            }
        }
    }

    fn software(message: &[u8]) -> [u8; 64] {
        let mut ctx = Sha512Context::new();
        ctx.update(message);
        ctx.finish()
    }

    fn message(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i * 31 + 7) as u8).collect()
    }

    #[test]
    fn fips180_abc() {
        let mut ctx = Context::new();
        ctx.update(b"abc");
        assert_eq!(
            ctx.finish()[..8],
            [0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba]
        );
        assert_eq!(Context::new().finish(), software(b""));
    }

    // Padding at 111 and 112 bytes, compression at 127 and 128, and the
    // acquisition boundary, including a message that takes multiple batches.
    #[test]
    fn one_shot_and_split_updates_match_software() {
        let batch = BATCH_BLOCKS * BLOCK;
        let lengths = (0..=3 * BLOCK).chain([
            4095,
            4096,
            4097,
            33 * BLOCK + 5,
            70 * BLOCK,
            batch - 1,
            batch,
            batch + 1,
            2 * batch + 5,
        ]);
        for len in lengths {
            let m = message(len);
            let expected = software(&m);
            let mut ctx = Context::new();
            ctx.update(&m);
            assert_eq!(ctx.finish(), expected, "len {len}");
            for split in [1, 111, 112, 127, 128, 129, 4096, batch] {
                if split > len {
                    continue;
                }
                let (a, b) = m.split_at(split);
                let mut ctx = Context::new();
                ctx.update(a);
                ctx.update(b);
                assert_eq!(ctx.finish(), expected, "len {len} split {split}");
            }
        }
    }

    // Clones and interleaved contexts keep their own chaining values, and
    // finishing leaves a context able to continue.
    #[test]
    fn interleaved_and_cloned_contexts() {
        let a = message(5 * BLOCK + 17);
        let b = message(3 * BLOCK + 111);
        let (mut x, mut y) = (Context::new(), Context::new());
        let (mut pa, mut pb) = (a.chunks(97), b.chunks(61));
        loop {
            match (pa.next(), pb.next()) {
                (None, None) => break,
                (ca, cb) => {
                    x.update(ca.unwrap_or_default());
                    y.update(cb.unwrap_or_default());
                }
            }
        }
        assert_eq!(x.finish(), software(&a));
        assert_eq!(y.finish(), software(&b));

        let mut fork = x;
        fork.update(&b);
        x.update(&a);
        assert_eq!(fork.finish(), software(&[&a[..], &b[..]].concat()));
        assert_eq!(x.finish(), software(&[&a[..], &a[..]].concat()));
    }
}
