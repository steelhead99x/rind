// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ESP32-S3 SHA-512 through the ESP-IDF 5.5 SHA peripheral driver.

use core::ffi::c_int;
use core::sync::atomic::{AtomicBool, Ordering};

const BLOCK: usize = 128;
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

/// Set when a DMA attempt fails, such as when other peripherals hold every
/// GDMA channel. The SDK can retry the allocation for about a second under
/// the shared crypto lock, so after one failure every digest takes the
/// synchronous block path.
static DMA_DISABLED: AtomicBool = AtomicBool::new(false);

#[repr(align(4))]
struct AlignedBlock([u8; BLOCK]);

#[expect(
    clippy::arithmetic_side_effects,
    reason = "the SHA state occupies 16 contiguous memory-mapped words"
)]
pub(crate) fn compress(words: &mut [u32; 16], blocks: &[[u8; BLOCK]], mut first: bool) {
    let input = blocks.as_flattened();
    // SAFETY: The caller supplies whole blocks in bounded
    // batches. The SDK lock enables the peripheral and serializes all
    // access, including with mbedTLS. All DMA completes before release.
    unsafe {
        esp_sha_acquire_hardware();
        esp_sha_set_mode(SHA2_512);
        if !first {
            esp_sha_write_digest_state(SHA2_512, words.as_mut_ptr());
        }
        // Match the SDK's S3 threshold. Limit DMA to aligned internal RAM
        // so flash and external RAM use our synchronous block loop.
        let address = input.as_ptr().addr();
        let dma = !DMA_DISABLED.load(Ordering::Relaxed)
            && input.len() > 256
            && input.as_ptr().align_offset(4) == 0
            && DMA_RAM.contains(&address)
            && input.len() <= DMA_RAM.end.saturating_sub(address);
        let retry = dma
            && esp_sha_dma(
                SHA2_512,
                input.as_ptr(),
                input.len() as u32,
                core::ptr::null(),
                0,
                first,
            ) != 0;
        if dma && !retry {
            // esp_sha_dma waits for idle in ESP-IDF 5.5.1, and the wait in
            // esp_sha_set_mode keeps the reads below correct if a later SDK
            // returns while the last block is still running.
            esp_sha_set_mode(SHA2_512);
        }
        if !dma || retry {
            // If DMA failed partway through, restart from the saved state.
            if retry {
                // GDMA allocation can wait under the shared crypto lock.
                // Make at most one failed attempt per boot.
                DMA_DISABLED.store(true, Ordering::Relaxed);
                esp_sha_set_mode(SHA2_512);
                if !first {
                    esp_sha_write_digest_state(SHA2_512, words.as_mut_ptr());
                }
            }
            let mut aligned = AlignedBlock([0; BLOCK]);
            for block in blocks {
                let ptr = if block.as_ptr().align_offset(4) == 0 {
                    block.as_ptr()
                } else {
                    aligned.0 = *block;
                    aligned.0.as_ptr()
                };
                esp_sha_block(SHA2_512, ptr, first);
                // ESP-IDF's esp_sha_set_mode waits for idle before writing
                // the mode, including on the last block before the read.
                esp_sha_set_mode(SHA2_512);
                first = false;
            }
        }
        // Constant time: the peripheral's timing does not depend on its
        // input, and every branch above depends only on the input's address
        // and length.
        // Read all registers, independent of the chaining value. The SDK
        // digest-read helper's all-zero fault check branches on the first
        // nonzero word, which may be part of an unfinished digest.
        for (index, word) in words.iter_mut().enumerate() {
            *word =
                core::ptr::with_exposed_provenance::<u32>(SHA_H_BASE + 4 * index).read_volatile();
        }
        esp_sha_release_hardware();
    }
}
