// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind's `digest::SHA512` on the ESP32-S3 under ESP-IDF, with
//! `esp32s3-sha512-hardware` on (the `hw` feature) or off.
//!
//! Phase 1, after any reset but a software one: known answers, differential
//! checks against RustCrypto's `sha2`, a concurrent mbedTLS task, then
//! `RIND_FW_ROUNDS` rounds of throughput windows. Then it restarts.
//! Phase 2, after that software restart: with every GDMA TX channel held, so
//! the SDK's DMA channel allocation fails, it times and checks three 16 KiB
//! digests, then prints `DONE` and idles. admin/hw/esp32s3-sha512-hw.sh reads
//! every line; each starts with a fixed keyword.

#[cfg(feature = "lock-probe")]
mod lock_probe;

use std::ffi::{c_int, c_void};
use std::hint::black_box;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use esp_idf_sys as sys;
use rind::digest::{Context, SHA512, digest};
use sha2::Digest as _;

unsafe extern "C" {
    // Declared in ESP-IDF's private clock header, outside esp-idf-sys's bindings.
    fn esp_clk_cpu_freq() -> i32;
    // mbedTLS 3's one-shot SHA-512, on the SHA peripheral in ESP-IDF.
    fn mbedtls_sha512(input: *const u8, ilen: usize, output: *mut u8, is384: c_int) -> c_int;
    // esp_private/gdma.h, ESP-IDF 5.5.1.
    fn gdma_new_ahb_channel(config: *const GdmaAllocConfig, chan: *mut *mut c_void) -> c_int;
    fn gdma_del_channel(chan: *mut c_void) -> c_int;
}

/// `gdma_channel_alloc_config_t`: sibling handle, direction (0 is TX), and a
/// flags word whose bits stay clear.
#[repr(C)]
struct GdmaAllocConfig {
    sibling: *mut c_void,
    direction: c_int,
    flags: u32,
}

const HW: bool = cfg!(feature = "hw");
const SIZES: [usize; 4] = [16, 243, 1500, 16384];
/// The most rind hashes per acquisition of the SHA peripheral: `BATCH_BLOCKS`
/// (128) blocks, in rind/src/mid/sha2/esp32s3.rs.
const BATCH: usize = 128 * 128;
const PATTERN_LEN: usize = 2 * BATCH + 64;

/// FIPS 180-4's SHA-512 examples (the two-block one is 896 bits) and the
/// million `a`s, which goes through 1,000-byte updates.
const KATS: [(&str, &[u8], &str); 3] = [
    (
        "empty",
        b"",
        "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
         47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e",
    ),
    (
        "abc",
        b"abc",
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
         2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
    ),
    (
        "two-block",
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
          ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
        "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018\
         501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909",
    ),
];
const MILLION_A: &str = "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb\
                         de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b";

/// Python's hashlib's SHA-512 of `bytes((i * 31 + 7) & 255 for i in range(n))`
/// at each timed size, the same inputs as admin/hw/esp32s3-idf-sha512.
const SIZE_KATS: [&str; 4] = [
    "363cdc413e8e4c320480c157b2a8192b327c588257fab846788e9906e04a3e33\
     d6c74c71a1ecb52bb21365f30fc9a9ee10e66d41d0cf9d73e8dba1aa86d4c950",
    "80273283e866b30782c5ffa27afb70b5a9164cbabf777eaadf726f94dbb666ab\
     aae35a8f9e95808433ed3828bc7a39d5f291641062760209567be20ebb593e37",
    "72089755b510be6c5701ddd517234a7bdb7e4ec0fe53a60a4119ace8b8d54909\
     fb32a6fd90628320de76ae62cb0491f195b8bb9a978a98716b0ec6a31b91a15c",
    "c7a92b2e9c51d6a9f11737ac58fb4d6478d51f2454d02883f985b041d6a4dfb8\
     26ca99bdbf4c515786b4c8f238789aef8e4d7d4d83a038285604a649f92fc356",
];

const fn pattern<const N: usize>() -> [u8; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        out[i] = (i * 31 + 7) as u8;
        i += 1;
    }
    out
}

/// The same pattern in flash (`.rodata`), which the SHA DMA cannot read.
static FLASH: [u8; 16384] = pattern();

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn now_us() -> i64 {
    // SAFETY: esp_timer is started by ESP-IDF before app_main.
    unsafe { sys::esp_timer_get_time() }
}

fn reference(data: &[u8]) -> [u8; 64] {
    sha2::Sha512::digest(data).into()
}

/// The reference digest of every prefix `buf[..len]` for ascending `lens`,
/// cloning one running hasher, since RustCrypto's software SHA-512 is slow
/// on Xtensa.
fn prefix_refs(buf: &[u8], lens: &[usize]) -> Vec<[u8; 64]> {
    let mut h = sha2::Sha512::new();
    let mut pos = 0;
    lens.iter()
        .map(|&len| {
            assert!(len >= pos, "lengths ascend");
            h.update(&buf[pos..len]);
            pos = len;
            h.clone().finalize().into()
        })
        .collect()
}

/// Compares rind's one-shot digest of each prefix with the reference.
fn check_prefixes(c: &mut Check, buf: &[u8], lens: &[usize], what: &str) {
    for (&len, want) in lens.iter().zip(prefix_refs(buf, lens)) {
        c.eq(rind(&buf[..len]), want, || format!("{what} len {len}"));
    }
}

fn rind(data: &[u8]) -> [u8; 64] {
    digest(&SHA512, data).as_ref().try_into().unwrap()
}

fn mbedtls(data: &[u8]) -> [u8; 64] {
    let mut out = [0; 64];
    // SAFETY: the pointers cover `data` and the 64-byte output.
    let rc = unsafe { mbedtls_sha512(data.as_ptr(), data.len(), out.as_mut_ptr(), 0) };
    assert_eq!(rc, 0, "mbedtls_sha512 returned {rc}");
    out
}

/// A 4-byte-aligned buffer in internal DRAM, the memory the SHA DMA reads.
fn dram(len: usize) -> Vec<u32> {
    vec![0u32; len.div_ceil(4) + 1]
}

fn as_bytes(words: &mut [u32]) -> &mut [u8] {
    // SAFETY: u8 has no alignment or validity requirement.
    unsafe { std::slice::from_raw_parts_mut(words.as_mut_ptr().cast(), words.len() * 4) }
}

fn fill(buf: &mut [u8]) {
    for (i, b) in buf.iter_mut().enumerate() {
        *b = (i * 31 + 7) as u8;
    }
}

fn region(p: *const u8) -> &'static str {
    match p.addr() {
        0x3fc8_8000..0x3fd0_0000 => "dram",
        0x3c00_0000..0x3e00_0000 => {
            // SAFETY: a pure address test.
            if unsafe { sys::esp_ptr_external_ram(p.cast()) } {
                "psram"
            } else {
                "flash"
            }
        }
        _ => "other",
    }
}

/// Counts cases and keeps the first failure's description.
struct Check {
    name: &'static str,
    cases: u32,
    failure: Option<String>,
    start: i64,
}

impl Check {
    fn new(name: &'static str) -> Self {
        Self {
            name,
            cases: 0,
            failure: None,
            start: now_us(),
        }
    }

    fn eq(&mut self, got: [u8; 64], want: [u8; 64], what: impl FnOnce() -> String) {
        self.cases += 1;
        if got != want && self.failure.is_none() {
            self.failure = Some(format!(
                "{} got {} want {}",
                what(),
                hex(&got[..8]),
                hex(&want[..8])
            ));
        }
    }

    fn report(self, totals: &mut (u32, u32), note: &str) {
        let note = format!("{note} ms={}", (now_us() - self.start) / 1000);
        match self.failure {
            None => {
                totals.0 += 1;
                println!("DIFF {} PASS cases={}{note}", self.name, self.cases);
            }
            Some(f) => {
                totals.1 += 1;
                println!(
                    "DIFF {} FAIL cases={} first: {f}{note}",
                    self.name, self.cases
                );
            }
        }
    }
}

/// Every length to 1,024 bytes, then the DMA chunk (3,968), batch (16,384),
/// and multi-batch edges.
fn lengths() -> Vec<usize> {
    (0..=1024)
        .chain([
            2047,
            2048,
            2049,
            3967,
            3968,
            3969,
            4095,
            4096,
            4097,
            33 * 128 + 5,
            8191,
            8192,
            70 * 128,
            BATCH - 1,
            BATCH,
            BATCH + 1,
            2 * BATCH + 5,
        ])
        .collect()
}

fn kats(totals: &mut (u32, u32)) {
    let mut line = |name: &str, ok: bool| {
        if ok {
            totals.0 += 1
        } else {
            totals.1 += 1
        }
        println!("KAT {name} {}", if ok { "PASS" } else { "FAIL" });
    };
    for (name, msg, want) in KATS {
        line(name, hex(&rind(msg)) == want);
    }
    let chunk = [b'a'; 1000];
    let mut ctx = Context::new(&SHA512);
    for _ in 0..1000 {
        ctx.update(&chunk);
    }
    line("million-a", hex(ctx.finish().as_ref()) == MILLION_A);
    let mut buf = dram(16384);
    let buf = &mut as_bytes(&mut buf)[..16384];
    fill(buf);
    for (n, want) in SIZES.into_iter().zip(SIZE_KATS) {
        line(&format!("bench-{n}B"), hex(&rind(&buf[..n])) == want);
        line(
            &format!("bench-{n}B-flash"),
            hex(&rind(&FLASH[..n])) == want,
        );
    }
}

fn differential(totals: &mut (u32, u32)) {
    let mut words = dram(PATTERN_LEN + 3);
    let all = as_bytes(&mut words);
    fill(all);

    // One-shot from aligned internal DRAM and at byte offsets 1 to 3.
    let lens = lengths();
    for offset in 0..4 {
        let name = [
            "one-shot-dram-aligned",
            "one-shot-dram-offset1",
            "one-shot-dram-offset2",
            "one-shot-dram-offset3",
        ][offset];
        let mut c = Check::new(name);
        check_prefixes(&mut c, &all[offset..], &lens, "");
        c.report(totals, &format!(" at={}", region(all[offset..].as_ptr())));
    }

    // From flash, where the driver takes the block path.
    let mut c = Check::new("one-shot-flash");
    let flash_lens: Vec<usize> = (0..=1024).chain([4095, 4096, 4097, 16383]).collect();
    check_prefixes(&mut c, &FLASH, &flash_lens, "offset 0");
    check_prefixes(&mut c, &FLASH[1..], &flash_lens, "offset 1");
    c.report(totals, &format!(" at={}", region(FLASH.as_ptr())));

    // From the stack, internal DRAM again.
    let mut stack = [0u8; 5000];
    fill(&mut stack);
    let mut c = Check::new("one-shot-stack");
    check_prefixes(
        &mut c,
        &stack,
        &[0, 1, 127, 128, 129, 257, 1500, 3968, 4096, 4097, 5000],
        "",
    );
    c.report(totals, &format!(" at={}", region(stack.as_ptr())));

    // From external PSRAM, when the board has it.
    let psram_len = 20000;
    // SAFETY: plain heap call; the buffer is freed below.
    let p = unsafe {
        sys::heap_caps_calloc(1, psram_len, sys::MALLOC_CAP_SPIRAM | sys::MALLOC_CAP_8BIT)
    }
    .cast::<u8>();
    if p.is_null() {
        println!("DIFF one-shot-psram SKIP no PSRAM");
    } else {
        // SAFETY: `p` is a fresh zeroed allocation of psram_len bytes.
        let ext = unsafe { std::slice::from_raw_parts_mut(p, psram_len) };
        fill(ext);
        let mut c = Check::new("one-shot-psram");
        let psram_lens: Vec<usize> = (0..=600).chain([4095, 4096, 4097, 16384, 19997]).collect();
        check_prefixes(&mut c, ext, &psram_lens, "offset 0");
        check_prefixes(&mut c, &ext[3..], &psram_lens, "offset 3");
        c.report(totals, &format!(" at={}", region(p)));
        // SAFETY: allocated above.
        unsafe { sys::heap_caps_free(p.cast()) };
    }

    // Two updates at the padding (111, 112), compression (127 to 129), DMA
    // threshold (256, 257), DMA chunk (3968), and batch (16384) edges.
    let m = &all[..PATTERN_LEN];
    let mut c = Check::new("split-updates");
    let split_lens = [
        0,
        1,
        111,
        112,
        113,
        127,
        128,
        129,
        255,
        256,
        257,
        300,
        3968,
        4095,
        4096,
        4097,
        4096 + 128 * 3 + 5,
        8192,
        BATCH - 1,
        BATCH,
        BATCH + 1,
        2 * BATCH + 5,
        PATTERN_LEN,
    ];
    let wants = [
        prefix_refs(&all[..], &split_lens),
        prefix_refs(&all[1..], &split_lens),
    ];
    for (i, len) in split_lens.into_iter().enumerate() {
        for split in [
            0,
            1,
            63,
            111,
            112,
            127,
            128,
            129,
            256,
            257,
            3968,
            4096,
            4097,
            BATCH,
            BATCH + 1,
        ] {
            if split > len {
                continue;
            }
            for offset in [0, 1] {
                let (a, b) = all[offset..offset + len].split_at(split);
                let want = wants[offset][i];
                let mut ctx = Context::new(&SHA512);
                ctx.update(a);
                ctx.update(b);
                c.eq(ctx.finish().as_ref().try_into().unwrap(), want, || {
                    format!("len {len} split {split} offset {offset}")
                });
            }
        }
    }
    c.report(totals, "");

    // Many updates of one chunk size.
    let mut c = Check::new("chunked-updates");
    let want = reference(m);
    for chunk in [
        1,
        3,
        64,
        111,
        127,
        128,
        129,
        300,
        1500,
        3968,
        4096,
        4097,
        BATCH,
        BATCH + 1,
    ] {
        let mut ctx = Context::new(&SHA512);
        for piece in m.chunks(chunk) {
            ctx.update(piece);
        }
        c.eq(ctx.finish().as_ref().try_into().unwrap(), want, || {
            format!("chunk {chunk}")
        });
    }
    c.report(totals, &format!(" len={PATTERN_LEN}"));

    // Interleaved contexts keep their own chaining values; clones fork.
    let mut c = Check::new("clone-interleave");
    let a = &all[..5 * 128 + 17];
    let b = &all[7..7 + 40 * 128 + 111];
    let (mut x, mut y) = (Context::new(&SHA512), Context::new(&SHA512));
    let (mut pa, mut pb) = (a.chunks(97), b.chunks(613));
    loop {
        match (pa.next(), pb.next()) {
            (None, None) => break,
            (ca, cb) => {
                x.update(ca.unwrap_or_default());
                y.update(cb.unwrap_or_default());
            }
        }
    }
    let mut fork = x.clone();
    c.eq(
        x.clone().finish().as_ref().try_into().unwrap(),
        reference(a),
        || "x".into(),
    );
    c.eq(
        y.finish().as_ref().try_into().unwrap(),
        reference(b),
        || "y".into(),
    );
    fork.update(b);
    x.update(a);
    c.eq(
        fork.finish().as_ref().try_into().unwrap(),
        reference(&[a, b].concat()),
        || "fork".into(),
    );
    c.eq(
        x.finish().as_ref().try_into().unwrap(),
        reference(&[a, a].concat()),
        || "x then a".into(),
    );
    c.report(totals, "");
}

/// rind on this task and mbedTLS on another, both on the SHA peripheral's
/// lock, for a bounded time; every digest of either is checked.
fn concurrent_mbedtls(totals: &mut (u32, u32)) {
    let mut words = dram(16384);
    let data: Arc<Vec<u8>> = {
        let b = &mut as_bytes(&mut words)[..16384];
        fill(b);
        Arc::new(b.to_vec())
    };
    let stop = Arc::new(AtomicBool::new(false));
    let (d, s) = (data.clone(), stop.clone());
    let lens = [16usize, 243, 1500, 4097, 16384];
    let wants: Vec<[u8; 64]> = lens.iter().map(|&n| reference(&data[..n])).collect();
    let w = wants.clone();
    // The main task is pinned to CPU 0 at priority 1. Put the mbedTLS task
    // on CPU 1 at the same priority, so neither starves the other of a CPU
    // and the two meet only at the SHA lock; it stops on its own deadline
    // too, a little after this task's.
    // SAFETY: plain configuration calls before the spawn.
    unsafe {
        let mut cfg = sys::esp_pthread_get_default_config();
        cfg.prio = 1;
        cfg.pin_to_core = 1;
        cfg.stack_size = 16384;
        assert_eq!(sys::esp_pthread_set_cfg(&cfg), 0);
    }
    let deadline = now_us() + 4_000_000;
    let other = std::thread::Builder::new()
        .stack_size(16384)
        .spawn(move || {
            let (mut n, mut bad) = (0u32, 0u32);
            while !s.load(Ordering::Relaxed) && now_us() < deadline {
                let i = n as usize % lens.len();
                if mbedtls(&d[..lens[i]]) != w[i] {
                    bad += 1;
                }
                n += 1;
            }
            (n, bad)
        })
        .unwrap();
    let mut c = Check::new("mbedtls-concurrent");
    let end = now_us() + 3_000_000;
    let mut i = 0usize;
    while now_us() < end {
        let k = i % lens.len();
        let len = lens[k];
        if i % 3 == 0 {
            c.eq(rind(&data[..len]), wants[k], || format!("rind len {len}"));
        } else {
            let mut ctx = Context::new(&SHA512);
            for piece in data[..len].chunks(1 + i % 700) {
                ctx.update(piece);
            }
            c.eq(ctx.finish().as_ref().try_into().unwrap(), wants[k], || {
                format!("rind split len {len}")
            });
        }
        i += 1;
    }
    stop.store(true, Ordering::Relaxed);
    let (n, bad) = other.join().unwrap();
    // SAFETY: restores the defaults for any later thread.
    unsafe {
        let cfg = sys::esp_pthread_get_default_config();
        sys::esp_pthread_set_cfg(&cfg);
    }
    if n == 0 && c.failure.is_none() {
        c.failure = Some("the mbedTLS task hashed nothing".into());
    }
    if bad != 0 && c.failure.is_none() {
        c.failure = Some(format!("{bad} of {n} mbedTLS digests wrong"));
    }
    c.report(totals, &format!(" mbedtls={n} mbedtls_bad={bad}"));
}

/// Digests of `f` per second over one window, reading the clock every 16.
fn window(f: &dyn Fn(&[u8]) -> [u8; 64], data: &[u8], ms: i64) -> (u64, i64) {
    let start = now_us();
    let end = start + ms * 1000;
    let mut n = 0u64;
    loop {
        for _ in 0..16 {
            black_box(f(black_box(data)));
        }
        n += 16;
        let t = now_us();
        if t >= end {
            return (n, t - start);
        }
    }
}

fn bench(rounds: u32, ms: i64) {
    let mut words = dram(16384);
    let buf = &mut as_bytes(&mut words)[..16384];
    fill(buf);
    let rows: [(&str, &dyn Fn(&[u8]) -> [u8; 64], bool); 3] = [
        ("rind", &rind, false),
        ("mbedtls", &mbedtls, false),
        ("rind-flash", &rind, true),
    ];
    for round in 1..=rounds {
        for n in SIZES {
            for (name, f, flash) in rows {
                if flash && n != 16384 {
                    continue;
                }
                let data = if flash { &FLASH[..n] } else { &buf[..n] };
                let (count, us) = window(f, data, ms);
                let rate = count as f64 * 1e6 / us as f64;
                println!(
                    "BENCH round={round} provider={name} bytes={n} digests={count} us={us} rate={rate:.1}"
                );
            }
        }
        println!("ROUND-END {round}");
    }
}

/// Holds every GDMA TX channel, so the SDK's allocation for the SHA DMA
/// fails after its retries, and times three 16 KiB DRAM digests.
fn dma_retry() {
    let mut held = Vec::new();
    for _ in 0..8 {
        let config = GdmaAllocConfig {
            sibling: std::ptr::null_mut(),
            direction: 0,
            flags: 0,
        };
        let mut chan = std::ptr::null_mut();
        // SAFETY: valid config and out-pointer.
        if unsafe { gdma_new_ahb_channel(&config, &mut chan) } != 0 {
            break;
        }
        held.push(chan);
    }
    println!("DMA held-tx={}", held.len());
    let mut words = dram(16384);
    let buf = &mut as_bytes(&mut words)[..16384];
    fill(buf);
    let want = reference(buf);
    for call in ["first", "second", "third"] {
        let t0 = now_us();
        let got = rind(buf);
        let us = now_us() - t0;
        println!(
            "DMA call={call} us={us} {}",
            if got == want { "PASS" } else { "FAIL" }
        );
    }
    for chan in held {
        // SAFETY: allocated above.
        unsafe { gdma_del_channel(chan) };
    }
    let t0 = now_us();
    let got = rind(buf);
    let us = now_us() - t0;
    println!(
        "DMA call=released us={us} {}",
        if got == want { "PASS" } else { "FAIL" }
    );
}

fn main() {
    esp_idf_sys::link_patches();
    // Time for the host to open the console after flashing or a restart.
    std::thread::sleep(Duration::from_secs(3));
    let label = option_env!("RIND_FW_LABEL").unwrap_or("unlabelled");
    let rounds: u32 = option_env!("RIND_FW_ROUNDS")
        .and_then(|r| r.parse().ok())
        .unwrap_or(3);
    let ms: i64 = option_env!("RIND_FW_WINDOW_MS")
        .and_then(|r| r.parse().ok())
        .unwrap_or(5000);
    // SAFETY: ESP-IDF sets the CPU clock before app_main.
    let mhz = unsafe { esp_clk_cpu_freq() } / 1_000_000;
    // SAFETY: plain queries.
    let (reason, psram) = unsafe {
        (
            sys::esp_reset_reason(),
            sys::heap_caps_get_total_size(sys::MALLOC_CAP_SPIRAM),
        )
    };
    let phase = if reason == sys::esp_reset_reason_t_ESP_RST_SW {
        2
    } else {
        1
    };
    println!(
        "SHA512-HW v1 label={label} hw={} mhz={mhz} psram={psram} phase={phase} rounds={rounds} window_ms={ms}",
        u8::from(HW)
    );
    #[cfg(feature = "lock-probe")]
    lock_probe::run(mhz);
    if phase == 1 {
        let mut totals = (0, 0);
        kats(&mut totals);
        differential(&mut totals);
        concurrent_mbedtls(&mut totals);
        println!("CHECKS-END pass={} fail={}", totals.0, totals.1);
        bench(rounds, ms);
        println!("RESTART");
        std::thread::sleep(Duration::from_millis(200));
        // SAFETY: restarts the chip into phase 2.
        unsafe { sys::esp_restart() };
    }
    dma_retry();
    println!("DONE");
    loop {
        std::thread::sleep(Duration::from_secs(60));
    }
}
