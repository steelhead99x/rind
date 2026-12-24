//! Base-mode vectors, composing the server's KEM, schedule and AEAD requests.
use super::{Run, Value, Vector, hex, jh, jn, js, label, read_vector_string, unhex, wycheproof};

pub(super) fn run(run: &mut Run) {
    for _ in 0..run.random {
        random(run, false);
    }
    for file in ["rfc9180/test-vectors.json", "hpke-pq/test-vectors.json"] {
        run.source(file);
        let text = read_vector_string(&run.path(file));
        for (i, t) in serde_json::Deserializer::from_str(&text)
            .into_iter::<Value>()
            .enumerate()
        {
            let t = t.unwrap();
            let kem = jn(&t, "kem_id");
            // The draft's SHAKE-based key schedules are outside this suite set.
            if matches!(jn(&t, "kdf_id"), 17 | 19) {
                continue;
            }
            assert_eq!(jn(&t, "mode"), 0);
            let label = format!("{file} #{i}");
            let suite = [
                kem.to_string(),
                t["kdf_id"].to_string(),
                t["aead_id"].to_string(),
            ];
            run.check(
                Vector,
                &label,
                &["hpke", "derive", &suite[0], &jh(&t, "ikmR")],
                &jh(&t, "skRm"),
            );
            let [k, d, a] = &suite;
            run.check(
                Vector,
                &label,
                &["hpke", k, d, a, &jh(&t, "shared_secret"), &jh(&t, "info")],
                &format!(
                    "{} {} {}",
                    jh(&t, "key"),
                    jh(&t, "base_nonce"),
                    jh(&t, "exporter_secret")
                ),
            );
            for e in t["exports"].as_array().unwrap() {
                run.check(
                    Vector,
                    &label,
                    &[
                        "hpke",
                        "export",
                        k,
                        d,
                        a,
                        &jh(&t, "exporter_secret"),
                        &jh(e, "exporter_context"),
                        &e["L"].to_string(),
                    ],
                    &jh(e, "exported_value"),
                );
            }
            for (seq, e) in t["encryptions"].as_array().unwrap().iter().enumerate() {
                run.check(
                    Vector,
                    &label,
                    &["hpke", "nonce", &jh(&t, "base_nonce"), &seq.to_string()],
                    &jh(e, "nonce"),
                );
                seal(run, &label, a, &jh(&t, "key"), &jh(e, "nonce"), e);
            }
        }
    }
    wycheproof_suites(run, &["x25519"]);
}

/// Compose the SymCrypt KEM with the same schedule and AEAD as the DH suites.
pub(super) fn run_pq(run: &mut Run) {
    for _ in 0..run.random {
        random(run, true);
    }
    wycheproof_suites(run, &["mlkem512", "mlkem768", "mlkem1024"]);
}

fn wycheproof_suites(run: &mut Run, kems: &[&str]) {
    for kem in kems {
        for op in ["encap", "decrypt", "sequence"] {
            let file = format!("hpke_{kem}_{op}_test");
            for (g, t) in wycheproof(run, &file) {
                let label = label(&file, &t);
                let sender = op == "encap";
                let Some((ss, enc)) = kem_secret(run, &g, &t, sender) else {
                    assert_eq!(js(&t, "result"), "invalid", "{label}");
                    continue;
                };
                let a = g["aeadId"].to_string();
                let keys = run.ask(
                    Vector,
                    &[
                        "hpke",
                        &g["kemId"].to_string(),
                        &g["kdfId"].to_string(),
                        &a,
                        &ss,
                        &jh(&t, "info"),
                    ],
                );
                let [key, base, _] = keys.split(' ').collect::<Vec<_>>()[..] else {
                    panic!("{label}")
                };
                if sender {
                    assert_ne!(js(&t, "result"), "invalid", "{label}");
                    assert_eq!(enc, jh(&t, "enc"), "{label}");
                    seal(run, &label, &a, key, base, &t);
                    continue;
                }
                let mut seq = 0u64;
                let messages = t["decryptions"]
                    .as_array()
                    .map_or(std::slice::from_ref(&t), Vec::as_slice);
                for msg in messages {
                    let nonce = run.ask(Vector, &["hpke", "nonce", base, &seq.to_string()]);
                    let ct = unhex(js(msg, "ct"));
                    let got = ct.len().checked_sub(16).and_then(|n| {
                        let (c, tag) = ct.split_at(n);
                        let op = if a == "3" {
                            "chacha20poly1305-open"
                        } else {
                            "aes-gcm-open"
                        };
                        let answer = run.ask(
                            Vector,
                            &[op, key, &nonce, &jh(msg, "aad"), &hex(c), &hex(tag)],
                        );
                        let (pt, ok) = answer.split_once(' ').unwrap();
                        assert!(
                            pt == "-"
                                || (pt.len() == 2 * n && pt.bytes().all(|b| b.is_ascii_hexdigit())),
                            "{label}: {answer}"
                        );
                        match ok {
                            "1" => Some(pt.to_owned()),
                            "0" => None,
                            _ => panic!("{label}: {answer}"),
                        }
                    });
                    match (js(msg, "result"), got) {
                        ("valid" | "acceptable", Some(pt)) => {
                            assert_eq!(pt, jh(msg, "pt"), "{label} at {seq}");
                            seq += 1;
                        }
                        ("invalid" | "acceptable", None) => {}
                        (expected, got) => {
                            panic!("{label} at {seq}: expected {expected}, got {got:?}")
                        }
                    }
                }
            }
        }
    }
}

fn seal(run: &mut Run, label: &str, a: &str, key: &str, nonce: &str, t: &Value) {
    let op = if a == "3" {
        "chacha20poly1305-seal"
    } else {
        "aes-gcm-seal"
    };
    let ct = unhex(js(t, "ct"));
    let (c, tag) = ct.split_at(ct.len() - 16);
    run.check(
        Vector,
        label,
        &[op, key, nonce, &jh(t, "aad"), &jh(t, "pt")],
        &format!("{} {}", hex(c), hex(tag)),
    );
}

/// Recompute the Wycheproof KEM result, retaining the exact transmitted enc in kem_context.
fn kem_secret(run: &mut Run, g: &Value, t: &Value, sender: bool) -> Option<(String, String)> {
    let pk = jh(t, "pkRm");
    let (set, pk_len, ct_len) = match jn(g, "kemId") {
        32 => {
            let (sk, enc) = if sender {
                let sk = run.ask(Vector, &["hpke", "derive", "32", &jh(t, "ikmE")]);
                let enc = run.ask(Vector, &["x25519", &sk, "09"]);
                (sk, enc)
            } else {
                (jh(t, "skRm"), jh(t, "enc"))
            };
            if pk.len() != 64 || enc.len() != 64 {
                return None;
            }
            let dh = run.ask(Vector, &["x25519", &sk, if sender { &pk } else { &enc }]);
            if dh == "00".repeat(32) {
                return None;
            }
            return Some((run.ask(Vector, &["hpke", "dh", &dh, &enc, &pk]), enc));
        }
        64 => ("512", 800, 768),
        65 => ("768", 1184, 1088),
        66 => ("1024", 1568, 1568),
        _ => panic!("unknown KEM"),
    };
    if sender {
        if pk.len() != 2 * pk_len {
            return None;
        }
        let got = run.ask(Vector, &["mlkem-encaps", set, &pk, &jh(t, "ikmE")]);
        if got == "badkey" {
            return None;
        }
        let (ss, enc) = got.split_once(' ').unwrap();
        Some((ss.to_owned(), enc.to_owned()))
    } else {
        let enc = jh(t, "enc");
        if enc.len() != 2 * ct_len {
            return None;
        }
        let (d, z) = js(t, "skRm").split_at(64);
        let keys = run.ask(Vector, &["mlkem-keygen", set, d, z]);
        let (_, dk) = keys.split_once(' ').unwrap();
        Some((run.ask(Vector, &["mlkem-decaps", set, dk, &enc]), enc))
    }
}

/// Have rind open the spec's first message and export from the resulting context.
pub(super) fn random(run: &mut Run, pq: bool) {
    use rind::hpke;

    use super::Rind;
    if !pq {
        for (kem, id) in [
            (&hpke::DHKEM_P256_HKDF_SHA256, "16"),
            (&hpke::DHKEM_P384_HKDF_SHA384, "17"),
            (&hpke::DHKEM_P521_HKDF_SHA512, "18"),
        ] {
            let ikm = run.rng.bytes(64);
            let key = hpke::PrivateKey::derive(kem, &ikm).unwrap();
            let bytes = key.to_bytes();
            run.check(
                Rind,
                "derive",
                &["hpke", "derive", id, &hex(&ikm)],
                &hex(bytes.as_ref()),
            );
            let loaded = hpke::PrivateKey::from_bytes(kem, bytes.as_ref()).unwrap();
            assert_eq!(loaded.public_key().as_ref(), key.public_key().as_ref());
        }
    }
    // Exercise both AEADs in each section, independently of the mix in the vectors.
    let suites = if pq {
        &[
            (&hpke::ML_KEM_512, "64", &hpke::AES_128_GCM, "1", "aes-gcm"),
            (
                &hpke::ML_KEM_512,
                "64",
                &hpke::CHACHA20_POLY1305,
                "3",
                "chacha20poly1305",
            ),
        ][..]
    } else {
        &[
            (
                &hpke::DHKEM_X25519_HKDF_SHA256,
                "32",
                &hpke::AES_128_GCM,
                "1",
                "aes-gcm",
            ),
            (
                &hpke::DHKEM_X25519_HKDF_SHA256,
                "32",
                &hpke::CHACHA20_POLY1305,
                "3",
                "chacha20poly1305",
            ),
        ][..]
    };
    for &(kem, id, aead, alg, cipher) in suites {
        let ikm = run.rng.bytes(64);
        let sk = hpke::PrivateKey::derive(kem, &ikm).unwrap();
        let seed = hex(sk.to_bytes().as_ref());
        run.check(Rind, "derive", &["hpke", "derive", id, &hex(&ikm)], &seed);
        let pk = hex(sk.public_key().as_ref());
        let coins = hex(&run.rng.bytes(32));
        let (ss, enc) = if id == "32" {
            let enc = run.ask(Rind, &["x25519", &coins, "09"]);
            let dh = run.ask(Rind, &["x25519", &coins, &pk]);
            (run.ask(Rind, &["hpke", "dh", &dh, &enc, &pk]), enc)
        } else {
            let (d, z) = seed.split_at(64);
            let keys = run.ask(Rind, &["mlkem-keygen", "512", d, z]);
            let (ek, dk) = keys.split_once(' ').unwrap();
            assert_eq!(ek, pk);
            let pair = run.ask(Rind, &["mlkem-encaps", "512", ek, &coins]);
            let (ss, enc) = pair.split_once(' ').unwrap();
            run.check(Rind, "decapsulate", &["mlkem-decaps", "512", dk, enc], ss);
            (ss.to_owned(), enc.to_owned())
        };
        let info = run.rng.bytes(20);
        let keys = run.ask(Rind, &["hpke", id, "1", alg, &ss, &hex(&info)]);
        let [key, iv, ex] = keys.split(' ').collect::<Vec<_>>()[..] else {
            panic!("{keys}")
        };
        let aad = run.rng.bytes(11);
        let pt = run.rng.bytes(35);
        let sealed = run.ask(
            Rind,
            &[&format!("{cipher}-seal"), key, iv, &hex(&aad), &hex(&pt)],
        );
        let (ct, tag) = sealed.split_once(' ').unwrap();
        let mut buf = unhex(&format!("{ct}{tag}"));
        let suite = hpke::Suite {
            kdf: &hpke::HKDF_SHA256,
            aead,
        };
        let mut receiver = hpke::Recipient::new(suite, &sk, &unhex(&enc), &info).unwrap();
        let opened = receiver.open_in_place(&aad, &mut buf).unwrap();
        assert_eq!(opened, pt);
        run.check(
            Rind,
            "open",
            &[&format!("{cipher}-open"), key, iv, &hex(&aad), ct, tag],
            &format!("{} 1", hex(opened)),
        );
        let mut exported = [0; 32];
        receiver.export(&aad, &mut exported).unwrap();
        run.check(
            Rind,
            "export",
            &["hpke", "export", id, "1", alg, ex, &hex(&aad), "32"],
            &hex(&exported),
        );
    }
}
