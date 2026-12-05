#![no_main]

//! OPAQUE's server in both suites, the side that takes hostile input
//! without knowing the password, under a setup, account, and session the
//! fuzzer writes, with the setup, registration request, record, KE1, and
//! KE3 tampered with, and its client, which takes a hostile server's
//! registration response and KE2.
//!
//! No reference implements RFC 9807 on aws-lc, so this checks rind against
//! opaque-ke, which shares no code with it: both load or refuse the same
//! setups, requests, records, and KE1s, but for the P-256 elements in SEC1's
//! compact form that only opaque-ke decodes, and evaluate a request to the
//! same response. An opaque-ke client stretching with the identity function, as
//! the server never sees the stretch, registers and logs in to rind's
//! server. An untampered login agrees on the session key; a tampered one,
//! or one to an account with no record, fails rather than panicking or
//! agreeing, on the client if its KE2 was wrong and on the server if only
//! its KE3 was.
//!
//! Under cargo fuzz's `--cfg fuzzing`, rind's client runs against an
//! opaque-ke server too, in suites that stretch with the identity function,
//! as the shipped ones' 2 GiB of Argon2id would take seconds a call:
//! `rind::opaque::fuzzing_suite` is the one place such a suite is built, and
//! only under that cfg. Its registration response and KE2 are tampered with.
//! Both load or refuse the same ones, but for the P-256 elements in SEC1's
//! compact form that only opaque-ke decodes. Untampered, registration gives
//! a record opaque-ke loads, and login agrees with its server on the session
//! key and with registration on the export key. A tampered response gives a
//! record whose login fails, as does a tampered KE2, or an account the server
//! holds no record of, and none gives a session key.
//!
//! There, too, rind's client and server draw their blinds, nonces, key
//! shares, and fake masking keys from the input's seed through
//! `fuzzing_*` calls that, like `fuzzing_suite`, exist only under that cfg,
//! so a tampered element that decodes on one run decodes on its replay. Each
//! input runs twice, and the two must write the same messages and keys.

use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use opaque_ke::ksf::Identity;
use opaque_ke::{
    CipherSuite, ClientLoginFinishParameters, ClientRegistrationFinishParameters,
    CredentialRequest, CredentialResponse, Identifiers, RegistrationRequest as TheirRequest,
    RegistrationResponse as TheirResponse, Ristretto255, ServerLoginParameters, ServerRegistration,
    TripleDh,
};
use p256_voprf::NistP256;
use rind::Error;
use rind::opaque::*;

mod edit;

struct Ristretto255Sha512;
impl CipherSuite for Ristretto255Sha512 {
    type OprfCs = Ristretto255;
    type KeyExchange = TripleDh<Ristretto255, sha2_opaque::Sha512>;
    type Ksf = Identity;
}

struct P256Sha256;
impl CipherSuite for P256Sha256 {
    type OprfCs = NistP256;
    type KeyExchange = TripleDh<NistP256, sha2_opaque::Sha256>;
    type Ksf = Identity;
}

#[derive(Arbitrary, Debug)]
struct Input {
    p256: bool,
    /// Seeds opaque-ke's setup, client, and server, and under
    /// `--cfg fuzzing` every draw of rind's client and server.
    seed: [u8; 32],
    setup: edit::Edit,
    credential_identifier: Vec<u8>,
    password: Vec<u8>,
    context: Vec<u8>,
    client_identity: Option<Vec<u8>>,
    server_identity: Option<Vec<u8>>,
    request: edit::Edit,
    /// Whether the account has a record, or gets the fake one.
    registered: bool,
    record: edit::Edit,
    ke1: edit::Edit,
    ke3: edit::Edit,
    /// The server's registration response and KE2 to rind's client, which
    /// runs only under `--cfg fuzzing`.
    #[cfg_attr(not(fuzzing), allow(dead_code))]
    response: edit::Edit,
    #[cfg_attr(not(fuzzing), allow(dead_code))]
    ke2: edit::Edit,
}

fuzz_target!(|input: Input| {
    let transcript = both(&input);
    // Under `--cfg fuzzing` rind draws only from the input's seed, so a
    // saved input replays: running it again writes the same messages and
    // keys. Elsewhere rind's server draws from the system.
    #[cfg(fuzzing)]
    assert_eq!(both(&input), transcript, "a replay drew other randomness");
    #[cfg(not(fuzzing))]
    drop(transcript);
});

/// Runs both halves on `input`, returning what rind wrote: its messages,
/// keys, and errors, in order.
fn both(input: &Input) -> Vec<Vec<u8>> {
    let mut transcript = Vec::new();
    // Closures, so one half's early returns do not skip the other.
    #[cfg(fuzzing)]
    (|| match input.p256 {
        false => client!(Ristretto255Sha512, input, &mut transcript),
        true => client!(P256Sha256, input, &mut transcript),
    })();
    (|| match input.p256 {
        false => run!(
            Ristretto255Sha512,
            &RISTRETTO255_SHA512_ARGON2ID,
            input,
            &mut transcript
        ),
        true => run!(P256Sha256, &P256_SHA256_ARGON2ID, input, &mut transcript),
    })();
    transcript
}

/// Records `result`'s value, by its bytes, or its error in `transcript`.
fn note<T: AsRef<[u8]>, E: core::fmt::Debug>(transcript: &mut Vec<Vec<u8>>, result: Result<T, E>) {
    transcript.push(match result {
        Ok(value) => value.as_ref().to_vec(),
        Err(e) => format!("{e:?}").into_bytes(),
    });
}

/// Runs `input` against rind's server in `$suite` and opaque-ke's in `$cs`,
/// recording rind's output in `$transcript`.
macro_rules! run {
    ($cs:ty, $suite:expr, $input:expr, $transcript:expr) => {{
        type Cs = $cs;
        let suite: &'static Suite = $suite;
        let input: &Input = $input;
        let transcript: &mut Vec<Vec<u8>> = $transcript;
        let mut rng = Rng::new(&input.seed);

        // Both load the same setups.
        let mut setup = opaque_ke::ServerSetup::<Cs>::new(&mut rng)
            .serialize()
            .to_vec();
        input.setup.apply(&mut setup);
        let theirs = opaque_ke::ServerSetup::<Cs>::deserialize(&setup);
        let ours = ServerSetup::from_bytes(suite, &setup);
        assert_eq!(
            ours.is_ok(),
            theirs.is_ok() && !compact(input.p256, &setup, &[64])
        );
        let (Ok(theirs), Ok(ours)) = (theirs, ours) else {
            return;
        };
        assert_eq!(ours.to_bytes().as_ref(), &setup[..]);
        assert_eq!(
            ours.public_key(),
            &theirs.keypair().public().serialize()[..]
        );

        let session = Session {
            context: &input.context,
            client_identity: input.client_identity.as_deref(),
            server_identity: input.server_identity.as_deref(),
        };
        let identifiers = Identifiers {
            client: session.client_identity,
            server: session.server_identity,
        };
        let context = (!input.context.is_empty()).then_some(&input.context[..]);
        let password = &input.password[..];
        // opaque-ke's blinding refuses a password longer than a `u16`.
        if password.len() > usize::from(u16::MAX) {
            return;
        }
        let identifier = &input.credential_identifier[..];

        // An opaque-ke client registers, through a request both load or
        // refuse alike and evaluate to the same response.
        let start = opaque_ke::ClientRegistration::<Cs>::start(&mut rng, password).unwrap();
        let mut request = start.message.serialize().to_vec();
        let mut tampered = input.request.apply(&mut request);
        let theirs_request = TheirRequest::<Cs>::deserialize(&request);
        let ours_request = RegistrationRequest::new(suite, &request);
        assert_eq!(
            ours_request.is_ok(),
            theirs_request.is_ok() && !compact(input.p256, &request, &[0])
        );
        let (Ok(theirs_request), Ok(ours_request)) = (theirs_request, ours_request) else {
            return;
        };
        let response = ours.register(&ours_request, identifier).unwrap();
        transcript.push(response.as_ref().to_vec());
        let theirs_response =
            ServerRegistration::<Cs>::start(&theirs, theirs_request, identifier).unwrap();
        assert_eq!(response.as_ref(), &theirs_response.message.serialize()[..]);
        let Ok(finish) = start.state.finish(
            &mut rng,
            password,
            TheirResponse::deserialize(response.as_ref()).unwrap(),
            ClientRegistrationFinishParameters::new(identifiers, Some(&Identity)),
        ) else {
            // opaque-ke refuses a reflected element, or the identities its
            // envelope cannot encode, which rind's session refuses too.
            assert!(tampered || session_refused(&session));
            return;
        };
        let mut record = finish.message.serialize().to_vec();
        tampered |= input.record.apply(&mut record);
        let theirs_record = ServerRegistration::<Cs>::deserialize(&record);
        let ours_record = RegistrationRecord::new(suite, &record);
        assert_eq!(
            ours_record.is_ok(),
            theirs_record.is_ok() && !compact(input.p256, &record, &[0])
        );
        let (Ok(theirs_record), Ok(ours_record)) = (theirs_record, ours_record) else {
            return;
        };

        // The client logs in, through a KE1 both load or refuse alike.
        let start = opaque_ke::ClientLogin::<Cs>::start(&mut rng, password).unwrap();
        let mut ke1 = start.message.serialize().to_vec();
        tampered |= input.ke1.apply(&mut ke1);
        let theirs_ke1 = CredentialRequest::<Cs>::deserialize(&ke1);
        let ours_ke1 = Ke1::new(suite, &ke1);
        assert_eq!(
            ours_ke1.is_ok(),
            theirs_ke1.is_ok() && !compact(input.p256, &ke1, &[0, 33 + 32])
        );
        let (Ok(theirs_ke1), Ok(ours_ke1)) = (theirs_ke1, ours_ke1) else {
            return;
        };
        // `load_record` loads the same record from the same bytes as `new`
        // or `fake_record` would.
        let fake = ours.fake_record();
        let loaded = ours.load_record(&record, input.registered).unwrap();
        let expected = match input.registered {
            true => &ours_record,
            false => &fake,
        };
        assert_eq!(loaded.as_ref(), expected.as_ref());
        let credential = Credential {
            identifier,
            record: &loaded,
        };
        #[cfg(fuzzing)]
        let ours_login = ours.fuzzing_login(&ours_ke1, &credential, &session, &mut |out| {
            rand_core_voprf::RngCore::fill_bytes(&mut rng, out)
        });
        #[cfg(not(fuzzing))]
        let ours_login = ours.login(&ours_ke1, &credential, &session);
        note(transcript, ours_login.as_ref().map(|(_, ke2)| ke2));
        if session_refused(&session) {
            assert_eq!(ours_login.err(), Some(Error::WrongLength));
            return;
        }
        let (server, ke2) = ours_login.unwrap();
        // opaque-ke's server answers the same KE1 and record.
        opaque_ke::ServerLogin::<Cs>::start(
            &mut rng,
            &theirs,
            input.registered.then_some(theirs_record),
            theirs_ke1,
            identifier,
            ServerLoginParameters {
                context,
                identifiers,
            },
        )
        .unwrap();

        let finish = start.state.finish(
            &mut rng,
            password,
            CredentialResponse::deserialize(ke2.as_ref()).unwrap(),
            ClientLoginFinishParameters::new(context, identifiers, Some(&Identity)),
        );
        let Ok(finish) = finish else {
            assert!(tampered || !input.registered);
            return;
        };
        assert!(
            input.registered && !tampered,
            "a client logged in to a tampered account"
        );
        let mut ke3 = finish.message.serialize().to_vec();
        let tampered = input.ke3.apply(&mut ke3);
        match Ke3::new(suite, &ke3) {
            Ok(ke3) => match server.finish(&ke3) {
                Ok(key) => {
                    transcript.push(key.as_ref().to_vec());
                    assert!(!tampered, "the server accepted a tampered KE3");
                    assert_eq!(key.as_ref(), &finish.session_key[..]);
                }
                Err(e) => {
                    assert!(tampered);
                    assert_eq!(e, Error::BadSignature);
                }
            },
            Err(e) => {
                assert!(tampered);
                assert!(matches!(e, Error::KeyRejected(_)));
            }
        }
    }};
}
use run;

/// Runs `input` against rind's client in the identity-stretch suite of `$cs`
/// and opaque-ke's server, recording rind's output in `$transcript`.
#[cfg(fuzzing)]
macro_rules! client {
    ($cs:ty, $input:expr, $transcript:expr) => {{
        type Cs = $cs;
        let input: &Input = $input;
        let transcript: &mut Vec<Vec<u8>> = $transcript;
        let p256 = input.p256;
        let suite = rind::opaque::fuzzing_suite(p256);
        let mut rng = Rng::new(&input.seed);
        let theirs = opaque_ke::ServerSetup::<Cs>::new(&mut rng);
        // rind's client draws from its own stream of the seed, so that its
        // draws and opaque-ke's server's do not shift each other.
        let mut ours_rng = Rng::new(&input.seed);
        ours_rng.counter = 1 << 63;
        let fill = &mut |out: &mut [u8]| rand_core_voprf::RngCore::fill_bytes(&mut ours_rng, out);
        let session = Session {
            context: &input.context,
            client_identity: input.client_identity.as_deref(),
            server_identity: input.server_identity.as_deref(),
        };
        let identifiers = Identifiers {
            client: session.client_identity,
            server: session.server_identity,
        };
        let context = (!input.context.is_empty()).then_some(&input.context[..]);
        let password = &input.password[..];
        let identifier = &input.credential_identifier[..];
        // rind refuses a password of 2^16-1 bytes or more, RFC 9807's `blind`
        // limit; opaque-ke takes 65535, so only rind's refusal is checked.
        if password.len() >= usize::from(u16::MAX) {
            assert_eq!(
                ClientRegistration::fuzzing_start(suite, password, fill).err(),
                Some(Error::WrongLength)
            );
            return;
        }

        // The client registers with a server whose response we tamper with.
        let (client, request) = ClientRegistration::fuzzing_start(suite, password, fill).unwrap();
        transcript.push(request.as_ref().to_vec());
        let theirs_request = TheirRequest::<Cs>::deserialize(request.as_ref()).unwrap();
        let mut response = ServerRegistration::<Cs>::start(&theirs, theirs_request, identifier)
            .unwrap()
            .message
            .serialize()
            .to_vec();
        let tampered_response = input.response.apply(&mut response);
        let theirs_response = TheirResponse::<Cs>::deserialize(&response);
        let ours_response = RegistrationResponse::new(suite, &response);
        // The server's public key follows its evaluated element.
        assert_eq!(
            ours_response.is_ok(),
            theirs_response.is_ok() && !compact(input.p256, &response, &[0, element_len(p256)])
        );
        let (Ok(_), Ok(ours_response)) = (theirs_response, ours_response) else {
            return;
        };
        let finish = client.fuzzing_finish(&ours_response, &session, fill);
        note(transcript, finish.as_ref().map(|(record, _)| record));
        note(
            transcript,
            finish.as_ref().map(|(_, export_key)| export_key),
        );
        if session_refused(&session) {
            assert_eq!(finish.err(), Some(Error::WrongLength));
            return;
        }
        let Ok((record, export_key)) = finish else {
            // A tampered element can be one rind refuses to register with.
            assert!(tampered_response);
            return;
        };
        // The record is well formed whatever the response held.
        let record = ServerRegistration::<Cs>::finish(
            opaque_ke::RegistrationUpload::deserialize(record.as_ref()).unwrap(),
        );

        // The client logs in, to a KE2 we tamper with.
        let (client, ke1) = ClientLogin::fuzzing_start(suite, password, fill).unwrap();
        transcript.push(ke1.as_ref().to_vec());
        let server = opaque_ke::ServerLogin::<Cs>::start(
            &mut rng,
            &theirs,
            input.registered.then_some(record),
            CredentialRequest::deserialize(ke1.as_ref()).unwrap(),
            identifier,
            ServerLoginParameters {
                context,
                identifiers,
            },
        )
        .unwrap();
        let mut ke2 = server.message.serialize().to_vec();
        let tampered_ke2 = input.ke2.apply(&mut ke2);
        let theirs_ke2 = CredentialResponse::<Cs>::deserialize(&ke2);
        let ours_ke2 = Ke2::new(suite, &ke2);
        // The server's key share follows its masked credential response and
        // nonces: the nonce, the masked response (a public key, a nonce, and
        // a MAC), and the server's nonce.
        let (nonce, hash) = (32, if p256 { 32 } else { 64 });
        let keyshare = element_len(p256) + nonce + (element_len(p256) + nonce + hash) + nonce;
        assert_eq!(
            ours_ke2.is_ok(),
            theirs_ke2.is_ok() && !compact(input.p256, &ke2, &[0, keyshare])
        );
        let (Ok(_), Ok(ours_ke2)) = (theirs_ke2, ours_ke2) else {
            return;
        };
        let tampered = tampered_response | tampered_ke2;
        let finish = client.finish(&ours_ke2, &session);
        note(transcript, finish.as_ref().map(|(ke3, _, _)| ke3));
        note(
            transcript,
            finish.as_ref().map(|(_, session_key, _)| session_key),
        );
        match finish {
            Ok((ke3, session_key, login_export_key)) => {
                assert!(
                    input.registered && !tampered,
                    "a client logged in to a tampered account"
                );
                assert_eq!(login_export_key.as_ref(), export_key.as_ref());
                let theirs_key = server
                    .state
                    .finish(
                        opaque_ke::CredentialFinalization::deserialize(ke3.as_ref()).unwrap(),
                        ServerLoginParameters {
                            context,
                            identifiers,
                        },
                    )
                    .unwrap()
                    .session_key;
                assert_eq!(session_key.as_ref(), &theirs_key[..]);
            }
            Err(e) => {
                assert!(tampered || !input.registered, "{e}");
                assert!(
                    matches!(e, Error::BadSignature | Error::KeyRejected(_)),
                    "{e}"
                );
            }
        }
    }};
}
#[cfg(fuzzing)]
use client;

/// An encoded element's length in `p256`'s suite or ristretto255's.
#[cfg(fuzzing)]
fn element_len(p256: bool) -> usize {
    if p256 { 33 } else { 32 }
}

/// Whether a P-256 element at one of `at` in `bytes` takes SEC1's compact
/// form, tag 5, which opaque-ke's P-256 decodes but RFC 9497's
/// `DeserializeElement`, and so rind, refuses.
fn compact(p256: bool, bytes: &[u8], at: &[usize]) -> bool {
    p256 && at.iter().any(|&i| bytes.get(i) == Some(&5))
}

/// Whether rind refuses `session`: an empty identity, which RFC 9807's
/// `<1..2^16-1>` excludes, or a field too long for its two-byte length.
fn session_refused(session: &Session<'_>) -> bool {
    let long = |field: &[u8]| field.len() > usize::from(u16::MAX);
    let bad = |id: Option<&[u8]>| id.is_some_and(|id| id.is_empty() || long(id));
    long(session.context) || bad(session.client_identity) || bad(session.server_identity)
}

/// SHA-256 of a seed and a counter, so opaque-ke's draws replay from the
/// input.
struct Rng {
    seed: [u8; 32],
    counter: u64,
}

impl Rng {
    fn new(seed: &[u8; 32]) -> Self {
        Self {
            seed: *seed,
            counter: 0,
        }
    }
}

impl rand_core_voprf::RngCore for Rng {
    fn next_u32(&mut self) -> u32 {
        rand_core_voprf::impls::next_u32_via_fill(self)
    }

    fn next_u64(&mut self) -> u64 {
        rand_core_voprf::impls::next_u64_via_fill(self)
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        use sha2::Digest;
        for chunk in dest.chunks_mut(32) {
            let block = sha2::Sha256::new()
                .chain_update(self.seed)
                .chain_update(self.counter.to_le_bytes())
                .finalize();
            self.counter += 1;
            chunk.copy_from_slice(&block[..chunk.len()]);
        }
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand_core_voprf::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

// Seeded from the fuzzer's input, as a reference's test only needs.
impl rand_core_voprf::CryptoRng for Rng {}
