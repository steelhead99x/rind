// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ESP32-S3 SHA-512 through the ESP-IDF 5.5 SHA peripheral driver.

use core::ffi::c_int;

use super::{Blockwise, Sha512Context, UpdateBlocks, pad, split_tail};

const BLOCK: usize = Sha512Context::BLOCK_SZ;
const SHA2_512: c_int = 4; // SHA_TYPE in the ESP32-S3 ROM sha.h.
const SHA_H_BASE: usize = 0x6003_b040;
// SOC_DMA_LOW..SOC_DMA_HIGH in the ESP32-S3 soc.h.
const DMA_RAM: core::ops::Range<usize> = 0x3fc8_8000..0x3fd0_0000;

unsafe extern "C" {
    fn esp_sha_acquire_hardware();
    fn esp_sha_release_hardware();
    fn esp_sha_set_mode(mode: c_int);
    fn esp_sha_write_digest_state(mode: c_int, state: *mut u32);
    fn esp_sha_block(mode: c_int, input: *const u8, first: bool);
    fn esp_sha_dma(
        mode: c_int,
        input: *const u8,
        len: u32,
        extra: *const u8,
        extra_len: u32,
        first: bool,
    ) -> c_int;
}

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
        for batch in blocks.chunks(4096) {
            self.compress(batch);
            self.blocks = self.blocks.saturating_add((batch.len() / BLOCK) as u64);
        }
    }
}

#[repr(align(4))]
struct AlignedBlock([u8; BLOCK]);

impl State {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "the SHA state occupies 16 contiguous memory-mapped words"
    )]
    fn compress(&mut self, blocks: &[u8]) {
        let mut first = self.blocks == 0;
        // SAFETY: Blockwise and padding pass nonempty whole blocks in bounded
        // batches. The SDK lock enables the peripheral and serializes all
        // access, including with mbedTLS. All DMA completes before release.
        unsafe {
            esp_sha_acquire_hardware();
            esp_sha_set_mode(SHA2_512);
            if !first {
                esp_sha_write_digest_state(SHA2_512, self.words.as_mut_ptr());
            }
            // Match the SDK's S3 threshold. Limit DMA to aligned internal RAM
            // so flash and external RAM use our synchronous block loop.
            let address = blocks.as_ptr().addr();
            let dma = blocks.len() > 256
                && blocks.as_ptr().align_offset(4) == 0
                && DMA_RAM.contains(&address)
                && blocks.len() <= DMA_RAM.end.saturating_sub(address);
            let retry = dma
                && esp_sha_dma(
                    SHA2_512,
                    blocks.as_ptr(),
                    blocks.len() as u32,
                    core::ptr::null(),
                    0,
                    first,
                ) != 0;
            if !dma || retry {
                // If DMA failed partway through, restart from the saved state.
                if retry {
                    esp_sha_set_mode(SHA2_512);
                    if !first {
                        esp_sha_write_digest_state(SHA2_512, self.words.as_mut_ptr());
                    }
                }
                let mut aligned = AlignedBlock([0; BLOCK]);
                for block in blocks.as_chunks::<BLOCK>().0 {
                    let ptr = if block.as_ptr().align_offset(4) == 0 {
                        block.as_ptr()
                    } else {
                        aligned.0 = *block;
                        aligned.0.as_ptr()
                    };
                    esp_sha_block(SHA2_512, ptr, first);
                    // The SDK waits for idle before setting the mode.
                    esp_sha_set_mode(SHA2_512);
                    first = false;
                }
            }
            // Read all registers, independent of the chaining value. The SDK
            // digest-read helper branches on the first nonzero state word.
            for (index, word) in self.words.iter_mut().enumerate() {
                *word = core::ptr::with_exposed_provenance::<u32>(SHA_H_BASE + 4 * index)
                    .read_volatile();
            }
            esp_sha_release_hardware();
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
