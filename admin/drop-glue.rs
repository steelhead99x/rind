//! Instantiate the actual downstream drop glue and capture its target layout.
//!
//! Each `glue!` entry has a certificate per architecture, and
//! `admin/drop-manifest` checks that they cover every key type. An enum with
//! no drop of its own has a `variant!` line per variant, whose accessor
//! admin/drop-glue lifts to learn, from rustc's own `match`, which tag values
//! select it and where its payload is.
#![no_std]

macro_rules! glue {
    ($name:ident, $size:ident, $ty:ty) => {
        #[unsafe(no_mangle)]
        pub static $size: usize = size_of::<$ty>();

        #[unsafe(no_mangle)]
        pub unsafe fn $name(value: *mut $ty) {
            // SAFETY: proof entry points take one live, exclusively owned value.
            unsafe { core::ptr::drop_in_place(value) }
        }
    };
}

glue!(drop_private, SIZE_PRIVATE, rind::agreement::PrivateKey);
glue!(drop_secret, SIZE_SECRET, rind::agreement::SharedSecret);
glue!(drop_ed25519, SIZE_ED25519, rind::ed25519::KeyPair);
glue!(drop_ed25519_seed, SIZE_ED25519_SEED, rind::ed25519::Seed);
glue!(drop_hmac, SIZE_HMAC, rind::hmac::Key);
glue!(drop_aead_key, SIZE_AEAD_KEY, rind::aead::Key);
glue!(drop_aead_randomized_nonce_key, SIZE_AEAD_RANDOMIZED_NONCE_KEY, rind::aead::RandomizedNonceKey);
glue!(drop_aead_sealer, SIZE_AEAD_SEALER, rind::aead::Sealer<'static>);
glue!(drop_gcm_key, SIZE_GCM_KEY, rind::aead::gcm::Key);
glue!(drop_quic_header_protection_key, SIZE_QUIC_HEADER_PROTECTION_KEY, rind::aead::quic::HeaderProtectionKey);
glue!(drop_agreement_scalar, SIZE_AGREEMENT_SCALAR, rind::agreement::Scalar);
glue!(drop_argon2_secret, SIZE_ARGON2_SECRET, rind::argon2::Secret);
glue!(drop_aes, SIZE_AES, rind::cipher::Aes);
glue!(drop_aes_cbc_decrypting_key, SIZE_AES_CBC_DECRYPTING_KEY, rind::cipher::AesCbcDecryptingKey);
glue!(drop_aes_cbc_encrypting_key, SIZE_AES_CBC_ENCRYPTING_KEY, rind::cipher::AesCbcEncryptingKey);
glue!(drop_aes_ctr, SIZE_AES_CTR, rind::cipher::AesCtr);
glue!(drop_chacha20, SIZE_CHACHA20, rind::cipher::ChaCha20);
glue!(drop_ecdsa_key_pair, SIZE_ECDSA_KEY_PAIR, rind::ecdsa::KeyPair);
glue!(drop_ecdsa_scalar, SIZE_ECDSA_SCALAR, rind::ecdsa::Scalar);
glue!(drop_pkcs8, SIZE_PKCS8, rind::encoding::Pkcs8);
glue!(drop_sec1, SIZE_SEC1, rind::encoding::Sec1);
glue!(drop_hkdf_prk, SIZE_HKDF_PRK, rind::hkdf::Prk);
glue!(drop_hkdf_salt, SIZE_HKDF_SALT, rind::hkdf::Salt);
glue!(drop_hmac_context, SIZE_HMAC_CONTEXT, rind::hmac::Context);
glue!(drop_hpke_exporter, SIZE_HPKE_EXPORTER, rind::hpke::Exporter);
glue!(drop_hpke_private_key_bytes, SIZE_HPKE_PRIVATE_KEY_BYTES, rind::hpke::PrivateKeyBytes);
glue!(drop_hpke_recipient, SIZE_HPKE_RECIPIENT, rind::hpke::Recipient);
glue!(drop_hpke_sender, SIZE_HPKE_SENDER, rind::hpke::Sender);
glue!(drop_aes_kek, SIZE_AES_KEK, rind::key_wrap::AesKek);
glue!(drop_pbkdf2_secret, SIZE_PBKDF2_SECRET, rind::pbkdf2::Secret);
glue!(drop_rsa_decrypting_key, SIZE_RSA_DECRYPTING_KEY, rind::rsa::DecryptingKey);
glue!(drop_rsa_key_pair, SIZE_RSA_KEY_PAIR, rind::rsa::KeyPair);
glue!(drop_kem_message, SIZE_KEM_MESSAGE, rind::kem::Message);
glue!(drop_ml_dsa_seed, SIZE_ML_DSA_SEED, rind::ml_dsa::Seed);
glue!(drop_boxed_rsa_key_pair, SIZE_BOXED_RSA_KEY_PAIR, rind::Boxed<rind::rsa::KeyPair>);
glue!(drop_kem_seed_512, SIZE_KEM_SEED_512, rind::kem::Seed<rind::kem::MlKem512>);
glue!(drop_kem_seed_768, SIZE_KEM_SEED_768, rind::kem::Seed<rind::kem::MlKem768>);
glue!(drop_kem_seed_1024, SIZE_KEM_SEED_1024, rind::kem::Seed<rind::kem::MlKem1024>);
glue!(drop_kem_seed_xwing, SIZE_KEM_SEED_XWING, rind::kem::Seed<rind::kem::XWing>);
glue!(drop_kem_decapsulation_key_512, SIZE_KEM_DECAPSULATION_KEY_512, rind::kem::DecapsulationKey<rind::kem::MlKem512>);
glue!(drop_kem_decapsulation_key_768, SIZE_KEM_DECAPSULATION_KEY_768, rind::kem::DecapsulationKey<rind::kem::MlKem768>);
glue!(drop_kem_decapsulation_key_1024, SIZE_KEM_DECAPSULATION_KEY_1024, rind::kem::DecapsulationKey<rind::kem::MlKem1024>);
glue!(drop_kem_decapsulation_key_xwing, SIZE_KEM_DECAPSULATION_KEY_XWING, rind::kem::DecapsulationKey<rind::kem::XWing>);
glue!(drop_kem_encapsulation_key_512, SIZE_KEM_ENCAPSULATION_KEY_512, rind::kem::EncapsulationKey<rind::kem::MlKem512>);
glue!(drop_kem_encapsulation_key_768, SIZE_KEM_ENCAPSULATION_KEY_768, rind::kem::EncapsulationKey<rind::kem::MlKem768>);
glue!(drop_kem_encapsulation_key_1024, SIZE_KEM_ENCAPSULATION_KEY_1024, rind::kem::EncapsulationKey<rind::kem::MlKem1024>);
glue!(drop_kem_encapsulation_key_xwing, SIZE_KEM_ENCAPSULATION_KEY_XWING, rind::kem::EncapsulationKey<rind::kem::XWing>);
glue!(drop_kem_shared_secret_512, SIZE_KEM_SHARED_SECRET_512, rind::kem::SharedSecret<rind::kem::MlKem512>);
glue!(drop_kem_shared_secret_768, SIZE_KEM_SHARED_SECRET_768, rind::kem::SharedSecret<rind::kem::MlKem768>);
glue!(drop_kem_shared_secret_1024, SIZE_KEM_SHARED_SECRET_1024, rind::kem::SharedSecret<rind::kem::MlKem1024>);
glue!(drop_kem_shared_secret_xwing, SIZE_KEM_SHARED_SECRET_XWING, rind::kem::SharedSecret<rind::kem::XWing>);
glue!(drop_kem_decapsulation_key_bytes_512, SIZE_KEM_DECAPSULATION_KEY_BYTES_512, rind::kem::DecapsulationKeyBytes<rind::kem::MlKem512>);
glue!(drop_kem_decapsulation_key_bytes_768, SIZE_KEM_DECAPSULATION_KEY_BYTES_768, rind::kem::DecapsulationKeyBytes<rind::kem::MlKem768>);
glue!(drop_kem_decapsulation_key_bytes_1024, SIZE_KEM_DECAPSULATION_KEY_BYTES_1024, rind::kem::DecapsulationKeyBytes<rind::kem::MlKem1024>);
glue!(drop_slh_dsa_sha2_128f, SIZE_SLH_DSA_SHA2_128F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128f>);
glue!(drop_slh_dsa_sha2_192f, SIZE_SLH_DSA_SHA2_192F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192f>);
glue!(drop_slh_dsa_sha2_256f, SIZE_SLH_DSA_SHA2_256F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256f>);
glue!(drop_slh_dsa_shake128f, SIZE_SLH_DSA_SHAKE128F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128f>);
glue!(drop_slh_dsa_shake192f, SIZE_SLH_DSA_SHAKE192F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192f>);
glue!(drop_slh_dsa_shake256f, SIZE_SLH_DSA_SHAKE256F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256f>);
glue!(drop_hpke_private_key, SIZE_HPKE_PRIVATE_KEY, rind::hpke::PrivateKey);
glue!(drop_boxed_ml_dsa_44, SIZE_BOXED_ML_DSA_44, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>>);
glue!(drop_boxed_ml_dsa_65, SIZE_BOXED_ML_DSA_65, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>>);
glue!(drop_boxed_ml_dsa_87, SIZE_BOXED_ML_DSA_87, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>>);
glue!(drop_ml_dsa_key_pair_44, SIZE_ML_DSA_KEY_PAIR_44, rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>);
glue!(drop_ml_dsa_key_pair_65, SIZE_ML_DSA_KEY_PAIR_65, rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>);
glue!(drop_ml_dsa_key_pair_87, SIZE_ML_DSA_KEY_PAIR_87, rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>);

// The variant `$variant` of the enum whose drop `$entry` is, holding a `$ty`:
// its size, and the payload rustc's `match` finds, or null for another variant.
macro_rules! variant {
    ($entry:ident, $name:ident, $size:ident, $variant:path, $ty:ty) => {
        #[unsafe(no_mangle)]
        pub static $size: usize = size_of::<$ty>();

        #[unsafe(no_mangle)]
        pub fn $name(value: &rind::KeyPair) -> *const $ty {
            match value {
                $variant(payload) => payload,
                _ => core::ptr::null(),
            }
        }
    };
}

// `rind::KeyPair` has no drop of its own, so a caller can move a key out: its
// drop wipes the active variant's key, or frees a `Boxed` one's block, and
// leaves its tag.
glue!(drop_key_pair, SIZE_KEY_PAIR, rind::KeyPair);
variant!(drop_key_pair, variant_key_pair_ecdsa_p256, SIZE_VARIANT_KEY_PAIR_ECDSA_P256, rind::KeyPair::EcdsaP256, rind::ecdsa::KeyPair);
variant!(drop_key_pair, variant_key_pair_ecdsa_p384, SIZE_VARIANT_KEY_PAIR_ECDSA_P384, rind::KeyPair::EcdsaP384, rind::ecdsa::KeyPair);
variant!(drop_key_pair, variant_key_pair_ecdsa_p521, SIZE_VARIANT_KEY_PAIR_ECDSA_P521, rind::KeyPair::EcdsaP521, rind::ecdsa::KeyPair);
variant!(drop_key_pair, variant_key_pair_ed25519, SIZE_VARIANT_KEY_PAIR_ED25519, rind::KeyPair::Ed25519, rind::ed25519::KeyPair);
variant!(drop_key_pair, variant_key_pair_rsa, SIZE_VARIANT_KEY_PAIR_RSA, rind::KeyPair::Rsa, rind::Boxed<rind::rsa::KeyPair>);
variant!(drop_key_pair, variant_key_pair_ml_dsa_44, SIZE_VARIANT_KEY_PAIR_ML_DSA_44, rind::KeyPair::MlDsa44, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>>);
variant!(drop_key_pair, variant_key_pair_ml_dsa_65, SIZE_VARIANT_KEY_PAIR_ML_DSA_65, rind::KeyPair::MlDsa65, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>>);
variant!(drop_key_pair, variant_key_pair_ml_dsa_87, SIZE_VARIANT_KEY_PAIR_ML_DSA_87, rind::KeyPair::MlDsa87, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_sha2_128s, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHA2_128S, rind::KeyPair::SlhDsaSha2_128s, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128s>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_sha2_128f, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHA2_128F, rind::KeyPair::SlhDsaSha2_128f, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128f>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_sha2_192s, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHA2_192S, rind::KeyPair::SlhDsaSha2_192s, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192s>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_sha2_192f, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHA2_192F, rind::KeyPair::SlhDsaSha2_192f, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192f>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_sha2_256s, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHA2_256S, rind::KeyPair::SlhDsaSha2_256s, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256s>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_sha2_256f, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHA2_256F, rind::KeyPair::SlhDsaSha2_256f, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256f>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_shake128s, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHAKE128S, rind::KeyPair::SlhDsaShake128s, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128s>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_shake128f, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHAKE128F, rind::KeyPair::SlhDsaShake128f, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128f>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_shake192s, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHAKE192S, rind::KeyPair::SlhDsaShake192s, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192s>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_shake192f, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHAKE192F, rind::KeyPair::SlhDsaShake192f, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192f>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_shake256s, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHAKE256S, rind::KeyPair::SlhDsaShake256s, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256s>);
variant!(drop_key_pair, variant_key_pair_slh_dsa_shake256f, SIZE_VARIANT_KEY_PAIR_SLH_DSA_SHAKE256F, rind::KeyPair::SlhDsaShake256f, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256f>);
