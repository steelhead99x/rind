// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Dedicated image. Linker wrappers would perturb throughput timings.
//! Build in this directory with cargo +esp build --release --features lock-probe
//! and ESP_IDF_SDKCONFIG_DEFAULTS set to the absolute path to sdkconfig.defaults.
//! Flash with espflash flash --monitor and capture through LOCK-END.

use super::{as_bytes, dram, fill, mbedtls, now_us, reference, region, rind, sys};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};
use std::time::Duration;

unsafe extern "C" {
    fn __real_esp_sha_acquire_hardware();
    fn __real_esp_sha_release_hardware();
}

// The peripheral lock serializes the wrappers. Only sample in the single-task
// pass, before the mbedTLS thread exists. The last acquisition is padding.
static SAMPLE: AtomicBool = AtomicBool::new(false);
static START: AtomicU32 = AtomicU32::new(0);
static COUNT: AtomicU32 = AtomicU32::new(0);
static LAST: AtomicU32 = AtomicU32::new(0);
static MAX: AtomicU32 = AtomicU32::new(0);

// SAFETY: the linker redirects the SDK function to this matching ABI once.
#[unsafe(no_mangle)]
extern "C" fn __wrap_esp_sha_acquire_hardware() {
    // SAFETY: forwards the original SDK call before touching shared state.
    unsafe { __real_esp_sha_acquire_hardware() };
    if SAMPLE.load(Relaxed) {
        START.store(now_us() as u32, Relaxed);
    }
}

// SAFETY: the linker redirects the matching SDK release to this function.
#[unsafe(no_mangle)]
extern "C" fn __wrap_esp_sha_release_hardware() {
    if SAMPLE.load(Relaxed) {
        let us = (now_us() as u32).wrapping_sub(START.load(Relaxed));
        LAST.store(us, Relaxed);
        MAX.fetch_max(us, Relaxed);
        COUNT.fetch_add(1, Relaxed);
    }
    // SAFETY: releases the lock held by the caller exactly once.
    unsafe { __real_esp_sha_release_hardware() };
}

pub(super) fn run(mhz: i32) {
    assert_eq!(mhz, 240);
    let mut words = dram(16384);
    let data = &mut as_bytes(&mut words)[..16384];
    assert_eq!(region(data.as_ptr()), "dram");
    fill(data);
    let want = reference(data);
    assert_eq!(rind(data), want);
    let mut padding = 0;
    let mut per_digest = 0;
    for _ in 0..1000 {
        COUNT.store(0, Relaxed);
        SAMPLE.store(true, Relaxed);
        let got = rind(data);
        SAMPLE.store(false, Relaxed);
        assert_eq!(got, want);
        let count = COUNT.load(Relaxed);
        assert!(count >= 2 && (per_digest == 0 || count == per_digest));
        per_digest = count;
        padding = padding.max(LAST.load(Relaxed));
    }
    println!(
        "LOCK digests=1000 acquisitions_per_digest={per_digest} max_us={} padding_max_us={padding}",
        MAX.load(Relaxed)
    );

    // SAFETY: configure the next pthread before spawning it. This dedicated
    // image starts no other threads and idles after the probe.
    unsafe {
        let mut cfg = sys::esp_pthread_get_default_config();
        cfg.prio = 2;
        cfg.pin_to_core = 1;
        cfg.stack_size = 16384;
        assert_eq!(sys::esp_pthread_set_cfg(&cfg), 0);
    }
    let short: [u8; 16] = data[..16].try_into().unwrap();
    let expected = reference(&short);
    for busy in [false, true] {
        let start = now_us() + 100_000;
        let end = start + 3_000_000;
        let waiter = std::thread::spawn(move || {
            let (mut n, mut max) = (0, 0);
            while now_us() < end {
                std::thread::sleep(Duration::from_millis(1));
                let t = now_us();
                if t < start || t >= end {
                    continue;
                }
                let got = mbedtls(&short);
                max = max.max(now_us() - t);
                assert_eq!(got, expected);
                n += 1;
            }
            (n, max)
        });
        let mut digests = 0;
        while now_us() < end {
            if busy {
                assert_eq!(rind(data), want);
                digests += 1;
            } else {
                std::thread::sleep(Duration::from_millis(10));
            }
        }
        let (n, max) = waiter.join().unwrap();
        assert!(n > 0 && (!busy || digests > 0));
        println!("WAITER busy={busy} bytes=16 requests={n} max_us={max} rind_digests={digests}");
    }
    println!("LOCK-END");
    loop {
        std::thread::sleep(Duration::from_secs(60));
    }
}
