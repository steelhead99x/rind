#!/usr/bin/env bash
# Run the portable backend's tests under Miri for TARGET, as `just miri`
# runs it in the dev shell's `miri` shell: x86_64-unknown-linux-gnu, with the
# backend forced, s390x-unknown-linux-gnu, which is big-endian, or
# i686-unknown-linux-gnu, which runs 32-bit limbs and pointers. Miri fails a
# test on undefined behavior, such as an invalid value left for a drop, a
# misaligned or out-of-bounds pointer, or a data race.
set -euo pipefail

target=${1:-}
if [[ -z "$target" ]]; then
    echo "usage: sh/miri.sh TARGET" >&2
    exit 1
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Tests too slow for Miri that repeat what a kept test runs: vector sets and
# long loops over inputs, RSA key generation and private-key operations beyond
# one for each key type, and many scalar multiplications. Each primitive keeps a quicker test
# that reaches the same unsafe code and builds, uses, and drops its key types,
# and the native runs keep these.
slow=(
    aead::gcm::tests::cavp
    aead::tests::from_sequence_rfc9180
    fips::tests::ml_kem_and_ml_dsa_keys_match_acvp
    high::agreement::tests::agrees
    high::agreement::tests::cavp_ecdh
    high::agreement::tests::decompresses_points
    high::agreement::tests::loads_in_constant_time
    high::agreement::tests::round_trips
    high::agreement::tests::wycheproof_p256
    high::agreement::tests::wycheproof_p384
    high::agreement::tests::wycheproof_p521
    high::agreement::tests::wycheproof_x25519
    high::agreement::tests::wycheproof_x25519_pkcs8
    high::blind_rsa::tests::finalize_refuses_bad_replies
    high::blind_rsa::tests::generated_keys_round_trip
    high::blind_rsa::tests::rfc9474_vectors
    high::blind_rsa::tests::round_trip
    high::blind_rsa::tests::signatures_are_bound_to_their_variant
    high::blind_rsa::tests::stays_secret
    high::curve::tests::cavp_keypair
    high::digest::tests::cavp
    high::ecdsa::tests::aws_lc_sign
    high::ecdsa::tests::aws_lc_verify
    high::ecdsa::tests::cavp_sigver
    high::ecdsa::tests::digest_signing_matches_message_signing
    high::ecdsa::tests::rfc6979_p521_test_vectors
    high::ecdsa::tests::rfc6979_test_vectors
    high::ecdsa::tests::smoke_test_ecdsa_sign
    high::ecdsa::tests::smoke_test_loading_keys
    high::frost::tests::any_threshold_signs
    high::frost::tests::bad_shares_are_identified
    high::frost::tests::refuses_altered_signatures
    high::hmac::tests::cavp
    high::hmac_drbg::tests::cavp
    high::hpke::tests::derives_from_any_length
    high::hpke::tests::every_suite_round_trips
    high::hpke::tests::opens_compressed_enc
    high::hpke::tests::rfc9180
    high::hpke::tests::secret_decapsulation
    high::hpke::tests::wycheproof_decrypt
    high::hpke::tests::wycheproof_sequence
    high::kem::tests::boringssl
    high::kem::tests::cctv_accumulated
    high::kem::tests::cctv_modulus
    high::kem::tests::wycheproof_decaps
    high::kem::tests::wycheproof_semi_expanded_decaps
    high::kem::tests::wycheproof_encaps
    high::kem::tests::wycheproof_keygen
    high::oaep::tests::every_failure_is_the_same
    high::oaep::tests::round_trip
    high::oaep::tests::stays_secret
    high::opaque::tests::account_presence_stays_secret
    high::opaque::tests::context_mismatch_fails_both_sides
    high::opaque::tests::load_record_selects_stored_or_fake
    high::opaque::tests::loaded_presence_stays_secret
    high::opaque::tests::refuses_bad_sessions_and_passwords
    high::opaque::tests::refuses_other_suites
    high::opaque::tests::refuses_tampered_messages
    high::opaque::tests::refuses_wrong_password_and_sessions
    high::opaque::tests::rfc9807_vectors
    high::opaque::tests::round_trip
    high::opaque::tests::setup_encoding
    high::opaque::tests::stays_secret
    high::opaque::tests::unknown_account_is_refused
    high::oprf::tests::rfc9497_oprf_vectors
    high::oprf::tests::stays_secret
    high::oprf::voprf::tests::refuses_altered_proofs
    high::oprf::voprf::tests::refuses_bad_batches
    high::oprf::voprf::tests::rfc9497_voprf_vectors
    high::oprf::voprf::tests::stays_secret
    high::pbkdf2::tests::vg_matches_rind
    high::rsa::tests::key_generation_known_answer
    high::rsa::tests::loads_d_above_lcm
    high::rsa::tests::loads_q_above_p
    high::rsa::tests::loads_secret_integers_in_constant_time
    high::rsa::tests::loads_unbalanced_primes
    high::rsa::tests::pairwise_key_formatting
    high::rsa::tests::pairwise_odd_size_sign_verify
    high::rsa::tests::pairwise_rsa2048_sign_verify
    high::rsa::tests::pairwise_rsa2048_sign_verify_pkcs8
    high::rsa::tests::pairwise_rsa2560_sign_verify
    high::rsa::tests::pairwise_rsa3072_sign_verify
    high::rsa::tests::pairwise_rsa4096_sign_verify
    high::rsa::tests::pairwise_rsa6144_sign_verify
    high::rsa::tests::pairwise_rsa8192_sign_verify
    high::rsa::tests::pss_salt_must_fit_modulus
    high::rsa::tests::refuses_a_faulty_signature
    high::rsa::tests::refuses_mismatched_private_key
    high::rsa::tests::signs_with_crt_half_above_p
    high::rsa::tests::verify_rejects_signature_not_modulus_length
    high::signature::any::tests::accepts_exactly_what_each_type_does
    high::signature::any::tests::loads_each_type_as_its_own_loader_does
    high::signature::tests::ecdsa_generated_public_key_agrees_whichever_reads_first
    high::signature::tests::ecdsa_private_key_round_trips
    high::signature::tests::ecdsa_signs_and_verifies_any_digest
    high::signature::tests::ecdsa_verifies_only_under_its_algorithm
    high::signature::tests::encodings_fit_the_largest_keys
    high::signature::tests::keys_shared_across_threads
    high::signature::tests::post_quantum_clones_verify
    high::signature::tests::rsa_public_key_components
    high::signature::tests::slh_dsa_rfc9909
    high::spake2plus::tests::connectedhomeip
    high::spake2plus::tests::draft01
    high::spake2plus::tests::exceptional_peer_share_follows_rfc9383
    high::spake2plus::tests::zero_residue_fails_closed
    high::vrf::tests::refuses_altered_proofs
    low::generic::ct_equal::tests::matches_eq
    low::generic::mldsa_poly::tests::backend_matches_port
    low::generic::mul16::tests::matches_the_wide_product
    low::generic::poly1305_32::tests::matches_hacl_and_generic
    low::posint::tests::aws_lc_mod_exp
    low::posint::tests::aws_lc_mod_mul
    low::posint::tests::mont_exp_matches_square_and_multiply
    low::posint::tests::pub_montifier
    mid::aes::tests::cavp
    mid::argon2::tests::matches_rustcrypto
    mid::argon2::tests::reference_kat
    mid::blake2b::tests::matches_rustcrypto
    mid::aes::tests::srtp_aes_cm
    mid::mldsa::tests::wycheproof
    mid::p256::tests::base_point_precomp
    mid::p256::tests::spake2plus_precomp
    mid::p256::tests::generate_key_1
    mid::p256::tests::generate_key_2
    mid::p256::tests::multiply_matches_double_and_add
    mid::p256::tests::twin_multiply_exceptional
    mid::p384::tests::base_point_precomp_comb
    mid::p384::tests::generate_key_1
    mid::p384::tests::generate_key_2
    mid::p384::tests::generate_key_3
    mid::p384::tests::generate_key_99999999
    mid::p384::tests::multiply_matches_double_and_add
    mid::p384::tests::twin_multiply_exceptional
    mid::p521::tests::base_point_precomp_comb
    mid::p521::tests::multiplications_match_double_and_add
    mid::p521::tests::twin_multiply_exceptional
    mid::rsa_priv::generate::tests::aws_lc_miller_rabin
    mid::rsa_priv::generate::tests::test_invalid_primes
    mid::rsa_priv::generate::tests::test_phi_not_coprime_e
    mid::rsa_priv::generate::tests::test_p_q_close
    mid::rsa_priv::generate::tests::test_p_q_equal
    mid::rsa_priv::generate::tests::test_valid_primes
    mid::sha2::tests::sha256_all_lengths
    mid::sha2::tests::sha512_all_lengths
    mid::sha3::tests::cavp_shake
    mid::sha3::tests::sha3_256_all_lengths
    low::portable::aes_nohw::tests::configurations_agree
    mid::sha3::tests::sha3_512_all_lengths
    mid::slhdsa::tests::sign_verify_round_trip
    mid::x25519::tests::rfc7748_3
)
filter=$(printf 'test(=%s) | ' "${slow[@]}")
# NIST's ACVP sample vectors are vector sets too, each test too slow for Miri.
filter="not (${filter}test(/::acvp/))"

# `--cfg rind_portable` forces the portable backend on x86_64, and dalek's
# serial backend is the one the targets that need it run. The tests read the
# vector files, which Miri's isolation forbids. `tests/zeroing.rs` reads a
# dropped value on purpose, and `tests/wycheproof.rs` and `tests/aws_lc.rs`
# are vector sets too slow for Miri, so only the unit tests and the CPU and
# Debug tests run.
export RUSTFLAGS='--cfg rind_portable --cfg curve25519_dalek_backend="serial"'
export MIRIFLAGS=-Zmiri-disable-isolation
# Where the replayed tests below record their cases: a path fixed for the
# target, since cargo-miri runs a test with the environment it was built in,
# which wins over the run's.
export RIND_REPLAY=$PWD/target/miri-replay/$target
args=(-p rind --locked --target "$target" --lib --test cpu --test debug)

# A 32-bit target checks what its width changes: the arithmetic on 32-bit
# limbs and the lengths below `high`, and the encodings `high` parses.
# `high`'s other tests compose those primitives, which the 64-bit runs check
# whole, and would add hours. Miri gives each allocation a fresh address
# unless it reuses a freed one, which by default it does half the time, so a
# long test runs out of a 32-bit address space; reusing every one keeps it
# within, while Miri still tells each allocation apart.
if [[ $(rustc --print cfg --target "$target") == *'target_pointer_width="32"'* ]]; then
    filter="$filter and not (test(/^high::/) and not test(/^high::(asn1|pkcs1|pkcs8|sec1|spki)::/))"
    MIRIFLAGS+=" -Zmiri-address-reuse-rate=1"
    # i686 enables SSE2, which would take AES off the 32-bit words only this
    # run checks under Miri.
    RUSTFLAGS+=' --cfg rind_no_sse2'
fi

# A slow entry that names no test, such as one a rename left behind, would let
# the renamed test back into the run unnoticed. The listing builds what the
# run then reuses, under the same flags and `cfg(miri)`. Uncoloured, since
# CI sets CARGO_TERM_COLOR=always, which would colour the names.
tests=$(cargo miri nextest list "${args[@]}" --message-format oneline --color never | cut -d' ' -f2)
stale=0
for name in "${slow[@]}"; do
    if ! grep -qxF -- "$name" <<<"$tests"; then
        echo "miri: slow entry matches no test: $name" >&2
        stale=1
    fi
done
if ((stale)); then
    exit 1
fi

# Tests whose oracle or checks Miri would spend nearly all their time on.
# Each runs natively first, drawing its cases, checking them, and recording
# them with the answers in `RIND_REPLAY`; under Miri it checks rind's answers
# against those (rind/src/test/replay.rs). Their values are the same on every
# target, so the host records for each. A test missing here fails under Miri
# for want of a recording.
replayed=(
    low::generic::limb64::safegcd::tests::gcd_one
    low::generic::limb64::safegcd::tests::inverse
    low::generic::naf::tests::naf
    mid::p521::hash_to_curve::tests::crosscheck
)
rm -rf "$RIND_REPLAY"
mkdir -p "$RIND_REPLAY"
cargo nextest run -p rind --locked --lib -E "$(printf 'test(=%s) | ' "${replayed[@]}")none()"
# A name that matches no test records nothing, so it fails here rather than
# letting Miri skip what it replaced.
for name in "${replayed[@]}"; do
    if [[ ! -s "$RIND_REPLAY/rind::$name" ]]; then
        echo "miri: replayed test recorded no cases: $name" >&2
        exit 1
    fi
done

cargo miri nextest run "${args[@]}" --no-fail-fast -E "$filter"
