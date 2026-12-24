#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn main() {
    println!("only for x86_64 and aarch64 architectures");
}

#[cfg(target_arch = "x86_64")]
#[path = "../../rind/src/low/x86_64/cpuid.rs"]
mod cpuid;

#[cfg(target_arch = "x86_64")]
fn main() {
    let regs = cpuid::registers();
    let features = cpuid::decode(regs);
    let has = |bit: u32| features & bit == bit;

    let intel = has(cpuid::INTEL);
    // Family 19h CPUs with AVX-512 IFMA are Zen 4's.
    let zen4 = has(cpuid::FAMILY_19H | cpuid::AVX512IFMA);
    // Family 19h without AVX-512 is Zen 3's, or a Zen 4 whose hypervisor
    // hides AVX-512.
    let zen3 = has(cpuid::FAMILY_19H) && !has(cpuid::AVX512F);
    // Family 1Ah is Zen 5's, whose AES-GCM runs verified-garbage's AVX-512
    // code for long messages.
    let zen5 = has(cpuid::FAMILY_1AH);
    // Family 1Ah model 44h, Zen 5's Granite Ridge die, where RSA-2048's CRT
    // takes verified-garbage's form for two 512-bit multipliers.
    let desktop_zen5 = regs.amd && regs.eax1 & 0x0fff_0ff0 == 0x00b4_0f40;

    // Every feature `rind/src/low/x86_64/cpu.rs` reads, via the shared decoder,
    // plus `sha512`, which rind records and does not dispatch on.
    let mut cpuid = vec![
        ("intel", intel),
        ("zen3", zen3),
        ("zen4", zen4),
        ("zen5", zen5),
        ("desktop_zen5", desktop_zen5),
    ];
    cpuid.extend(cpuid::NAMED.iter().map(|&(bit, name)| (name, has(bit))));
    cpuid.push(("sha512", is_x86_feature_detected!("sha512")));

    let avx512_aes_gcm = has(cpuid::AVX512F
        | cpuid::AVX512BW
        | cpuid::AVX512VL
        | cpuid::VAES
        | cpuid::VPCLMULQDQ
        | cpuid::BMI2);

    let cpuid = cpuid
        .iter()
        .map(|(name, v)| format!("\"{name}\": {}", *v as u8))
        .collect::<Vec<_>>()
        .join(", ");
    println!(
        "{{ \"cpuid\": {{ {cpuid} }}, \"supports_avx512_aes_gcm\": {} }}",
        avx512_aes_gcm as u8,
    );
}

#[cfg(target_arch = "aarch64")]
fn main() {
    use std::arch::is_aarch64_feature_detected;

    let aes = is_aarch64_feature_detected!("aes");
    let dit = is_aarch64_feature_detected!("dit");
    let neon = is_aarch64_feature_detected!("neon");
    let pmull = is_aarch64_feature_detected!("pmull");
    let sha2 = is_aarch64_feature_detected!("sha2");
    let sha3 = is_aarch64_feature_detected!("sha3");
    let sve2 = is_aarch64_feature_detected!("sve2");

    println!(
        "{{ \"cpuid\": {{ \"aes\": {}, \"dit\": {}, \"neon\": {}, \"pmull\": {}, \
        \"sha2\": {}, \"sha3\": {}, \"sve2\": {} }} }}",
        aes as u8, dit as u8, neon as u8, pmull as u8, sha2 as u8, sha3 as u8, sve2 as u8,
    );
}
