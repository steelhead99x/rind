// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

fn main() {
    embuild::espidf::sysenv::output();
    if cfg!(feature = "lock-probe") {
        for op in ["acquire", "release"] {
            println!("cargo:rustc-link-arg=-Wl,--wrap=esp_sha_{op}_hardware");
        }
    }
    println!("cargo::rerun-if-env-changed=RIND_FW_LABEL");
    println!("cargo::rerun-if-env-changed=RIND_FW_ROUNDS");
    println!("cargo::rerun-if-env-changed=RIND_FW_WINDOW_MS");
}
