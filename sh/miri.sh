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
    unit::aead::gcm::cavp
    aead::tests::from_sequence_rfc9180
    unit::high::agreement::agrees
    high::agreement::tests::cavp_ecdh
    high::agreement::tests::decompresses_points
    high::agreement::tests::loads_in_constant_time
    unit::high::agreement::round_trips
    high::agreement::tests::wycheproof_p256
    high::agreement::tests::wycheproof_p384
    high::agreement::tests::wycheproof_p521::
    high::agreement::tests::wycheproof_montgomery
    high::agreement::tests::wycheproof_montgomery_pkcs8
    high::curve::tests::cavp_keypair
    unit::high::digest::cavp
    high::ecdsa::tests::aws_lc_sign
    high::ecdsa::tests::aws_lc_verify
    high::ecdsa::tests::cavp_sigver
    high::ecdsa::tests::digest_signing_matches_message_signing
    high::ecdsa::tests::rfc6979_p521_test_vectors
    high::ecdsa::tests::rfc6979_test_vectors
    high::ecdsa::tests::smoke_test_loading_keys
    unit::high::hmac::cavp
    high::hmac_drbg::tests::cavp
    high::hpke::tests::derives_from_any_length
    high::hpke::tests::every_suite_round_trips
    high::hpke::tests::hpke_pq
    high::hpke::tests::opens_noncanonical_enc
    high::hpke::tests::rfc9180
    unit::high::hpke::secret_decapsulation
    high::hpke::tests::wycheproof_decrypt
    high::hpke::tests::wycheproof_encap
    high::hpke::tests::wycheproof_sequence
    high::kem::tests::boringssl
    high::kem::tests::cctv_accumulated
    high::kem::tests::cctv_modulus
    high::kem::tests::hpke_pq_kem_vectors
    high::kem::tests::wycheproof_decaps
    unit::high::kem::wycheproof_semi_expanded_decaps
    unit::high::kem::wycheproof_encaps
    unit::high::kem::wycheproof_keygen
    unit::high::oaep::every_failure_is_the_same
    high::oaep::tests::round_trip
    unit::high::oaep::stays_secret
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
    unit::high::signature::ecdsa_generated_public_key_agrees_whichever_reads_first
    high::signature::tests::ecdsa_private_key_round_trips
    unit::high::signature::ecdsa_pins_the_digest_hash
    unit::high::signature::ecdsa_verifies_only_under_its_algorithm
    high::signature::tests::encodings_fit_the_largest_keys
    unit::high::signature::keys_shared_across_threads
    unit::high::signature::ml_dsa_streams
    unit::high::signature::post_quantum_clones_verify
    high::signature::tests::rsa_public_key_components
    unit::high::signature::slh_dsa_context
    unit::high::signature::slh_dsa_rfc9909
    low::generic::ct_equal::tests::matches_eq
    low::generic::mul16::tests::matches_the_wide_product
    low::generic::poly1305_32::tests::add_s_split_matches_wide
    low::generic::poly1305_32::tests::matches_hacl_and_generic
    low::generic::poly1305_32::tests::split_matches_wide
    low::generic::poly1305_32::tests::through_split
    low::generic::mldsa_poly::tests::backend_matches_port
    low::posint::tests::aws_lc_mod_exp
    low::posint::tests::aws_lc_mod_mul
    low::posint::tests::mont_exp_matches_square_and_multiply
    low::posint::tests::pub_montifier
    mid::argon2::tests::matches_rustcrypto
    mid::argon2::tests::reference_kat
    mid::blake2b::tests::matches_rustcrypto
    mid::aes::tests::srtp_aes_cm
    mid::mldsa::tests::wycheproof
    mid::p256::test::base_point_precomp
    mid::p256::test::multiply_matches_double_and_add
    mid::p256::test::twin_multiply_exceptional
    mid::p384::test::base_point_precomp_comb
    mid::p384::test::multiply_matches_double_and_add
    mid::p384::test::twin_multiply_exceptional
    mid::p521::test::base_point_precomp_comb
    mid::p521::test::multiplications_match_double_and_add::
    mid::p521::test::twin_multiply_exceptional
    mid::rsa_priv::generate::tests::aws_lc_miller_rabin
    mid::rsa_priv::generate::tests::test_invalid_primes
    mid::rsa_priv::generate::tests::test_phi_not_coprime_e
    mid::rsa_priv::generate::tests::test_p_q_close
    mid::rsa_priv::generate::tests::test_p_q_equal
    mid::rsa_priv::generate::tests::test_valid_primes
    mid::sha3::tests::cavp_shake
    mid::slhdsa::tests::sign_verify_round_trip
    mid::x25519::tests::rfc7748_3
    mid::x448::test::iterations
)
# An entry ending in `::` names its module's every test.
filter=
for name in "${slow[@]}"; do
    case "$name" in
        *::) filter+="test(/^$name/) | " ;;
        *) filter+="test(=$name) | " ;;
    esac
done
# NIST's ACVP sample vectors are vector sets too, each test too slow for Miri.
filter="not (${filter}test(/::acvp/))"

args=(-p rind -p rind-tests --locked --target "$target" --lib --test it)

# Dependents running Miri on x86_64 compile rind without `--cfg rind_portable`,
# selecting the x86_64 backend alongside `mcdt_none.rs` under `cfg(miri)`.
# Verify that default build (both `rind` as a library dependency and its unit
# tests) compiles cleanly before forcing the portable backend for the test run.
if [[ "$target" == x86_64-* ]]; then
    env -u RUSTFLAGS cargo miri test --no-run "${args[@]}"
fi

# `--cfg rind_portable` forces the portable backend on x86_64, and dalek's
# serial backend is the one the targets that need it run. The tests read the
# vector files, which Miri's isolation forbids. `tests/zeroing.rs` reads a
# dropped value on purpose, and `tests/it/wycheproof.rs` and
# `tests/it/aws_lc.rs` are vector sets too slow for Miri, so only the unit
# tests and `tests/it`'s CPU and Debug tests run.
RUSTFLAGS=$(grep -v '^#' sh/portable-rustflags)
export RUSTFLAGS
export MIRIFLAGS=-Zmiri-disable-isolation
# Where the replayed tests below record their cases: a path fixed for the
# target, since cargo-miri runs a test with the environment it was built in,
# which wins over the run's.
export RIND_REPLAY=$PWD/target/miri-replay/$target
filter="$filter and (kind(lib) | test(/^(unit|cpu|debug)::/))"

# A 32-bit target checks what its width changes: the arithmetic on 32-bit
# limbs and the lengths below `high`, and the encodings `high` parses.
# `high`'s other tests compose those primitives, which the 64-bit runs check
# whole, and would add hours. Miri gives each allocation a fresh address
# unless it reuses a freed one, which by default it does half the time, so a
# long test runs out of a 32-bit address space; reusing every one keeps it
# within, while Miri still tells each allocation apart.
if [[ $(rustc --print cfg --target "$target") == *'target_pointer_width="32"'* ]]; then
    filter="$filter and not (test(/^(unit::)?high::/) and not test(/^(unit::)?high::(asn1|pkcs1|pkcs8|sec1|spki)::/))"
    MIRIFLAGS+=" -Zmiri-address-reuse-rate=1"
fi

# A slow entry that names no test, such as one a rename left behind, would let
# the renamed test back into the run unnoticed. The listing builds what the
# run then reuses, under the same flags and `cfg(miri)`. Uncoloured, since
# CI sets CARGO_TERM_COLOR=always, which would colour the names.
tests=$(cargo miri nextest list "${args[@]}" --message-format oneline --color never | cut -d' ' -f2)
stale=0
for name in "${slow[@]}"; do
    [[ "$name" == *:: ]] && pattern="^$name" || pattern="^$name\$"
    if ! grep -q -- "$pattern" <<<"$tests"; then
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
