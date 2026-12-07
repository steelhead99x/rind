// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use serde_json::Value;

use super::*;

// Keep the real group's arithmetic and real point conversion. Only the
// hash output is forced to an opposite-point sum: finding such a message
// would require a hash preimage, which is unsuitable for a regression test.
nist_group!(
    IdentityP256,
    p256,
    Sha256Context,
    b"P256-SHA256",
    P256_SHA256,
    p256::hash_to_curve::hash_to_infinity
);
nist_group!(
    IdentityP384,
    p384,
    Sha384Context,
    b"P384-SHA384",
    P384_SHA384,
    p384::hash_to_curve::hash_to_infinity
);
nist_group!(
    IdentityP521,
    p521,
    Sha512Context,
    b"P521-SHA512",
    P521_SHA512,
    p521::hash_to_curve::hash_to_infinity
);

fn refuses_identity_hash<G: Group>() {
    let _entry = Entry::new_secret();
    // `hash_to_infinity` ignores this message and returns an opposite-point
    // sum. `opposite_sum` taints those coordinates; tainting the message
    // would not reach the hash.
    let input = b"identity";
    let mut key = vec![0; G::SCALAR_LEN];
    key[G::SCALAR_LEN - 1] = 2;
    ct::secret_slice(&mut key);
    for mode in [Mode::Oprf, Mode::Voprf] {
        assert_eq!(
            ClientState::<G>::blind(mode, input, scalar::<G>(&key)).err(),
            Some(IDENTITY_ERROR.into())
        );
        assert_eq!(
            evaluate::<G>(mode, &scalar::<G>(&key), input).err(),
            Some(IDENTITY_ERROR.into())
        );
    }
}

#[test]
fn p256_refuses_identity_hash_at_oprf_boundaries() {
    refuses_identity_hash::<IdentityP256>();
}

#[test]
fn p384_refuses_identity_hash_at_oprf_boundaries() {
    refuses_identity_hash::<IdentityP384>();
}

#[test]
fn p521_refuses_identity_hash_at_oprf_boundaries() {
    refuses_identity_hash::<IdentityP521>();
}

pub(super) fn h(hex: &str) -> Vec<u8> {
    hex::decode(hex).unwrap()
}

/// RFC 9497 Appendix A's vectors for `mode`: each suite's entry, with its
/// identifier.
pub(super) fn suites(mode: u64) -> Vec<Value> {
    let path = format!(
        "{}/../thirdparty/vectors/rfc9497/allVectors.json",
        env!("CARGO_MANIFEST_DIR")
    );
    let all: Vec<Value> = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let suites: Vec<Value> = all.into_iter().filter(|s| s["mode"] == mode).collect();
    assert_eq!(suites.len(), 4);
    suites
}

/// A vector's field, hex, split at the commas a batch's values have.
pub(super) fn field(v: &Value, name: &str) -> Vec<Vec<u8>> {
    v[name].as_str().unwrap().split(',').map(h).collect()
}

pub(super) fn str_field(v: &Value, name: &str) -> Vec<u8> {
    h(v[name].as_str().unwrap())
}

pub(super) fn suite_of(identifier: &str) -> &'static Suite {
    match identifier {
        "ristretto255-SHA512" => &RISTRETTO255_SHA512,
        "P256-SHA256" => &P256_SHA256,
        "P384-SHA384" => &P384_SHA384,
        "P521-SHA512" => &P521_SHA512,
        _ => unreachable!("{identifier}"),
    }
}

/// The vector's suite's group, to run a step in.
pub(super) trait Run {
    fn run<G: Group>(self, suite: &Value)
    where
        KeyInner: From<Key<G>>,
        BlindInner: From<ClientState<G>>,
        voprf::BlindInner: From<voprf::VerifiableState<G>> + Pick<voprf::VerifiableState<G>>,
        voprf::PublicInner: From<voprf::Public<G>>;
}

pub(super) fn run(suite: &Value, step: impl Run) {
    let identifier = suite["identifier"].as_str().unwrap();
    with_group!(suite_of(identifier), G => {
        assert_eq!(G::NAME, identifier.as_bytes());
        step.run::<G>(suite)
    })
}

/// The suite's key, by `DeriveKeyPair` over its seed and info.
pub(super) fn derived<G: Group>(mode: Mode, suite: &Value) -> G::Scalar {
    let _entry = Entry::new_secret();
    let k = derive_scalar::<G>(
        mode,
        &str_field(suite, "seed"),
        &str_field(suite, "keyInfo"),
    )
    .unwrap();
    assert_eq!(
        ct::into_public(scalar_bytes::<G>(&k)).as_ref(),
        str_field(suite, "skSm")
    );
    k
}

pub(super) fn scalar<G: Group>(bytes: &[u8]) -> G::Scalar {
    G::scalar_from_bytes(bytes).unwrap()
}

/// RFC 9497 A's OPRF vectors, step by step with their blinds, then through
/// the public API from the derived key.
#[test]
fn rfc9497_oprf_vectors() {
    struct Steps;
    impl Run for Steps {
        fn run<G: Group>(self, suite: &Value)
        where
            KeyInner: From<Key<G>>,
            BlindInner: From<ClientState<G>>,
        {
            let _entry = Entry::new_secret();
            let k = derived::<G>(Mode::Oprf, suite);
            let key = Key::<G> { k };
            for v in suite["vectors"].as_array().unwrap() {
                let input = str_field(v, "Input");
                let blind = scalar::<G>(&str_field(v, "Blind"));
                let (state, _, blinded) =
                    ClientState::<G>::blind(Mode::Oprf, &input, blind).unwrap();
                assert_eq!(blinded.as_ref(), str_field(v, "BlindedElement"));
                let evaluated = encode::<G>(&key.mul(&decode::<G>(blinded.as_ref()).unwrap()));
                assert_eq!(
                    ct::into_public(evaluated.clone()).as_ref(),
                    str_field(v, "EvaluationElement")
                );
                let output = state.finalize(&decode::<G>(evaluated.as_ref()).unwrap());
                assert_eq!(
                    ct::into_public(output.0.clone()).as_ref(),
                    str_field(v, "Output")
                );

                let output = Blind(state.into())
                    .finalize(&str_field(v, "EvaluationElement"))
                    .unwrap();
                assert_eq!(
                    ct::into_public(output.0.clone()).as_ref(),
                    str_field(v, "Output")
                );
            }

            let suite_ref = G::suite();
            let server = ServerKey::derive(
                suite_ref,
                &str_field(suite, "seed"),
                &str_field(suite, "keyInfo"),
            )
            .unwrap();
            assert_eq!(server.suite(), suite_ref);
            assert_eq!(
                ct::into_public(server.to_scalar().0.clone()).as_ref(),
                str_field(suite, "skSm")
            );
            for v in suite["vectors"].as_array().unwrap() {
                let evaluated = server
                    .blind_evaluate(&str_field(v, "BlindedElement"))
                    .unwrap();
                assert_eq!(evaluated.as_ref(), str_field(v, "EvaluationElement"));
                let output = server.evaluate(&str_field(v, "Input")).unwrap();
                assert_eq!(
                    ct::into_public(output.0.clone()).as_ref(),
                    str_field(v, "Output")
                );
            }
        }
    }
    for suite in suites(0) {
        run(&suite, Steps);
    }
}

/// A random blind round-trips through the server for every suite, and
/// matches the server's direct evaluation.
#[test]
fn round_trips() {
    for suite in [
        &RISTRETTO255_SHA512,
        &P256_SHA256,
        &P384_SHA384,
        &P521_SHA512,
    ] {
        let server = ServerKey::generate(suite).unwrap();
        let encoded = server.to_scalar();
        assert_eq!(format!("{encoded:?}"), "Scalar(..)");
        let loaded = ServerKey::from_scalar(suite, encoded.as_ref()).unwrap();
        for input in [&b""[..], b"input", &[0x5a; MAX_INPUT]] {
            let (blind, blinded) = Blind::new(suite, input).unwrap();
            assert_eq!(blind.suite(), suite);
            assert!(format!("{blind:?}").starts_with("Blind"));
            let evaluated = loaded.blind_evaluate(blinded.as_ref()).unwrap();
            let output = blind.finalize(evaluated.as_ref()).unwrap();
            let direct = server.evaluate(input).unwrap();
            // `as_ref` is the output's bytes. Compare them with the direct
            // evaluation, which a replaced `as_ref` does not return. Both
            // copies are declassified before `assert_eq` reads them.
            let got = ct::public_bytes(output.as_ref());
            let expect = ct::into_public(direct.0.clone());
            assert_eq!(got.as_ref(), expect.as_ref());
            assert_eq!(format!("{output:?}"), "Output(..)");
        }
        assert!(format!("{server:?}").starts_with("ServerKey"));
    }
}

/// RFC 9497 5.1's limit: inputs and key info of `2^16 - 1` bytes or more
/// are refused.
#[test]
fn refuses_long_inputs() {
    let long = vec![0u8; MAX_INPUT + 1];
    for suite in [
        &RISTRETTO255_SHA512,
        &P256_SHA256,
        &P384_SHA384,
        &P521_SHA512,
    ] {
        assert_eq!(Blind::new(suite, &long).unwrap_err(), Error::WrongLength);
        let server = ServerKey::generate(suite).unwrap();
        assert_eq!(server.evaluate(&long).unwrap_err(), Error::WrongLength);
        assert_eq!(
            ServerKey::derive(suite, &[0; 32], &long).unwrap_err(),
            Error::WrongLength
        );
        ServerKey::derive(suite, &[0; 32], &long[1..]).unwrap();
        assert_eq!(
            voprf::Blind::new(suite, &long).unwrap_err(),
            Error::WrongLength
        );
    }
}

/// Keys of the wrong length, zero, or not below the group order are
/// refused.
#[test]
fn refuses_bad_keys() {
    let orders = [
        (
            &RISTRETTO255_SHA512,
            "edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010",
        ),
        (
            &P256_SHA256,
            "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        ),
        (
            &P384_SHA384,
            "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
        ),
        (
            &P521_SHA512,
            "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
        ),
    ];
    for (suite, order) in orders {
        let order = h(order);
        let zero = vec![0; order.len()];
        for bad in [&order[..], &zero, &order[1..], &[&order[..], &[0]].concat()] {
            assert!(matches!(
                ServerKey::from_scalar(suite, bad).unwrap_err(),
                Error::KeyRejected(_)
            ));
            assert!(matches!(
                voprf::ServerKey::from_scalar(suite, bad).unwrap_err(),
                Error::KeyRejected(_)
            ));
        }
        // The order less one is the largest key.
        let mut largest = order.clone();
        match suite.id {
            SuiteId::Ristretto255Sha512 => largest[0] -= 1,
            _ => *largest.last_mut().unwrap() -= 1,
        }
        ServerKey::from_scalar(suite, &largest).unwrap();
    }
}

/// Elements of the wrong length, off the curve, or the identity are refused
/// on both sides.
#[test]
fn refuses_bad_elements() {
    for suite in [
        &RISTRETTO255_SHA512,
        &P256_SHA256,
        &P384_SHA384,
        &P521_SHA512,
    ] {
        let server = ServerKey::generate(suite).unwrap();
        let (_, blinded) = Blind::new(suite, b"input").unwrap();
        let good = blinded.as_ref();
        let zero = vec![0u8; good.len()];
        let mut off_curve = good.to_vec();
        // A negative ristretto255 encoding, or an X9.62 tag no point has.
        off_curve[0] ^= if suite == &RISTRETTO255_SHA512 {
            1
        } else {
            0x80
        };
        let cases: [(&[u8], KeyFormatError); 4] = [
            // Zeros encode ristretto255's identity, and no NIST point.
            (
                &zero,
                match suite == &RISTRETTO255_SHA512 {
                    true => KeyFormatError::SmallOrder,
                    false => KeyFormatError::NotOnCurve,
                },
            ),
            (&off_curve, KeyFormatError::NotOnCurve),
            (&good[1..], KeyFormatError::WrongLength),
            (&[good, &[0]].concat(), KeyFormatError::WrongLength),
        ];
        for (bad, error) in cases {
            assert_eq!(server.blind_evaluate(bad).unwrap_err(), Error::from(error));
            let (blind, _) = Blind::new(suite, b"input").unwrap();
            assert_eq!(blind.finalize(bad).unwrap_err(), Error::from(error));
        }
    }
}

/// Blinding, evaluation, and finalization take no branch or memory index
/// on the input, the blind, or the server's key.
#[test]
fn stays_secret() {
    struct Steps;
    impl Run for Steps {
        fn run<G: Group>(self, suite: &Value)
        where
            KeyInner: From<Key<G>>,
            BlindInner: From<ClientState<G>>,
        {
            let mut seed = str_field(suite, "seed");
            ct::secret_slice(&mut seed);
            let server =
                ServerKey::derive(G::suite(), &seed, &str_field(suite, "keyInfo")).unwrap();
            for v in suite["vectors"].as_array().unwrap() {
                let mut input = str_field(v, "Input");
                ct::secret_slice(&mut input);
                let (blind, blinded) = Blind::new(G::suite(), &input).unwrap();
                let evaluated = server.blind_evaluate(blinded.as_ref()).unwrap();
                let output = blind.finalize(evaluated.as_ref()).unwrap();
                assert_eq!(
                    ct::into_public(output.0.clone()).as_ref(),
                    str_field(v, "Output")
                );
                let output = server.evaluate(&input).unwrap();
                assert_eq!(
                    ct::into_public(output.0.clone()).as_ref(),
                    str_field(v, "Output")
                );
            }
        }
    }
    for suite in suites(0) {
        run(&suite, Steps);
    }
}

/// Debug output shows the public elements and hides the blind, the output,
/// and the key's scalar.
#[test]
fn debug_shows_no_secret() {
    let server = ServerKey::generate(&P256_SHA256).unwrap();
    assert_eq!(format!("{:?}", server.to_scalar()), "Scalar(..)");
    let (blind, blinded) = Blind::new(&P256_SHA256, b"input").unwrap();
    assert_eq!(format!("{blind:?}"), "Blind { suite: P256-SHA256, .. }");
    assert_eq!(
        format!("{blinded:?}"),
        format!("BlindedElement({:?})", blinded.as_ref())
    );
    let evaluated = server.blind_evaluate(blinded.as_ref()).unwrap();
    assert_eq!(
        format!("{evaluated:?}"),
        format!("EvaluatedElement({:?})", evaluated.as_ref())
    );
    let output = blind.finalize(evaluated.as_ref()).unwrap();
    assert_eq!(format!("{output:?}"), "Output(..)");
}

/// Equal and opposite bases exercise addition, doubling and cancellation at infinity.
/// A constant-time base multiplication supplies the expected sum independently of MSM.
#[cfg(not(miri))]
fn check_public_sum<G: Group>(seed: &[u8; 64]) {
    let scalar = G::hash_to_scalar(&[seed], b"public-msm-test").unwrap();
    let zero = G::scalar_from_bytes(&vec![0; G::SCALAR_LEN]).unwrap();
    let point_scalar = G::hash_to_scalar(&[seed], b"public-msm-point").unwrap();
    if G::is_zero(&point_scalar) {
        return;
    }
    let point = G::mul_base(&point_scalar);
    let opposite = G::mul_base(&G::neg(&point_scalar));
    let term = (&point, &scalar);
    let cancel = (&opposite, &scalar);
    assert!(G::public_mul_sum([term, cancel]).is_none());
    assert!(G::public_mul_sum([(&point, &zero)]).is_none());
    let sum = G::public_mul_sum([term, term, cancel, (&point, &zero), term]);
    let product = G::mul_add(&point_scalar, &scalar, &zero);
    let expected = G::mul_add(&point_scalar, &scalar, &product);
    let expected = (!G::is_zero(&expected)).then(|| G::mul_base(&expected));
    assert_eq!(
        sum.as_ref().map(|p| encode::<G>(p).as_ref().to_vec()),
        expected.as_ref().map(|p| encode::<G>(p).as_ref().to_vec()),
    );
}

/// A point of order 8 on Edwards25519, in its compressed encoding.
#[cfg(not(miri))]
const ORDER_8: [u8; 32] = [
    0xc7, 0x17, 0x6a, 0x70, 0x3d, 0x4d, 0xd8, 0x4f, 0xba, 0x3c, 0x0b, 0x76, 0x0d, 0x10, 0x67, 0x0f,
    0x2a, 0x20, 0x53, 0xfa, 0x2c, 0x39, 0xcc, 0xc6, 0x4e, 0xc7, 0xfd, 0x77, 0x92, 0xac, 0x03, 0x7a,
];

/// Batches longer than one pass, each carrying its sum into the next: the
/// first's last pass holds the carry and one term, the second's three.
#[cfg(not(miri))]
const PASS_COUNTS: [usize; 2] = [crate::mid::SUM_PASS + 1, 2 * crate::mid::SUM_PASS + 3];

#[cfg(not(miri))]
fn check_passes<G: Group>() {
    let scalar = G::hash_to_scalar(&[b"passes"], b"public-msm-test").unwrap();
    let point_scalar = G::hash_to_scalar(&[b"passes"], b"public-msm-point").unwrap();
    let point = G::mul_base(&point_scalar);
    for count in PASS_COUNTS {
        let zero = G::scalar_from_bytes(&vec![0; G::SCALAR_LEN]).unwrap();
        let expected = (0..count).fold(zero, |sum, _| G::mul_add(&point_scalar, &scalar, &sum));
        let sum = G::public_mul_sum(core::iter::repeat_n((&point, &scalar), count)).unwrap();
        assert_eq!(
            encode::<G>(&sum).as_ref(),
            encode::<G>(&G::mul_base(&expected)).as_ref()
        );
    }
}

#[cfg(not(miri))]
#[test]
fn public_sums_span_passes() {
    let _entry = Entry::new_public();
    check_passes::<P256>();
    check_passes::<P384>();
    check_passes::<P521>();
    check_passes::<Ristretto255>();

    use crate::mid::edwards25519::{Point, Scalar};
    let scalar = Scalar::from_uniform_bytes(&[7; 64]);
    let point = Point::mul_base(&scalar).add(&Point::from_bytes(&ORDER_8).unwrap());
    for count in PASS_COUNTS {
        let expected = (0..count).fold(
            point.mul(&Scalar::from_canonical_bytes(&[0; 32]).unwrap()),
            |sum, _| sum.add(&point.mul(&scalar)),
        );
        let sum = Point::public_mul_sum(core::iter::repeat_n((&point, &scalar), count));
        assert_eq!(sum.to_bytes(), expected.to_bytes());
    }
}

#[cfg(not(miri))]
proptest::proptest! {
    #[test]
    fn public_sums_match_scalar_arithmetic(seed: [u8; 64]) {
        let _entry = Entry::new_public();
        check_public_sum::<P256>(&seed);
        check_public_sum::<P384>(&seed);
        check_public_sum::<P521>(&seed);
        check_public_sum::<Ristretto255>(&seed);

        use crate::mid::edwards25519::{Point, Scalar};
        let scalar = Scalar::from_uniform_bytes(&seed);
        let point = Point::mul_base(&scalar);
        let opposite = point.neg();
        // Ristretto255's representatives carry torsion, which the sum must keep.
        let torsion = point.add(&Point::from_bytes(&ORDER_8).unwrap());
        let zero = Scalar::from_canonical_bytes(&[0; 32]).unwrap();
        let terms = [(&point, &scalar), (&opposite, &scalar), (&point, &scalar),
                     (&point, &zero), (&torsion, &scalar), (&point, &scalar)];
        let expected = terms.iter().fold(Point::mul_base(&zero), |sum, (p, s)| sum.add(&p.mul(s)));
        assert_eq!(Point::public_mul_sum(terms).to_bytes(), expected.to_bytes());
    }
}
