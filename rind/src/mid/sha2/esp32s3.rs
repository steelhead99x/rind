// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ESP32-S3 SHA-512 through the ESP-IDF 5.5 SHA peripheral driver.

use super::{Blockwise, Sha512Context, UpdateBlocks, pad, split_tail};
use crate::low::esp32s3_sha512;

const BLOCK: usize = Sha512Context::BLOCK_SZ;

#[derive(Clone, Copy)]
struct State {
    // The registers expose the digest bytes in little-endian bus words.
    words: [u32; 16],
    blocks: u64,
    dma_disabled: bool,
}

impl State {
    const fn new() -> Self {
        Self {
            words: [0; 16],
            blocks: 0,
            dma_disabled: false,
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
        for batch in blocks.as_chunks::<BLOCK>().0.chunks(128) {
            esp32s3_sha512::compress(
                &mut self.words,
                batch,
                self.blocks == 0,
                &mut self.dma_disabled,
            );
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
