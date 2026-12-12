"""Wycheproof's vectors through pyrind, so that every malformed input raises a
`pyrind.Error` rather than crashing, and every valid one passes.

rind runs the full suites itself; these check the binding's mapping of inputs
and errors. A vector Wycheproof calls acceptable may go either way.
"""

import json
import pathlib
import unittest

import pyrind
from pyrind import aead, agreement, cipher, ecdsa, ed25519, hkdf, hmac, kem, key_wrap, rsa

VECTORS = pathlib.Path(__file__).resolve().parents[2] / "thirdparty" / "vectors" / "wycheproof" / "testvectors_v1"


def load(name):
    path = VECTORS / f"{name}_test.json"
    if not path.exists():
        raise FileNotFoundError(f"{path} is missing; run: admin/sync-vectors")
    return json.loads(path.read_text())


class Wycheproof(unittest.TestCase):
    def assert_counted(self, name, file, ran, skipped, why):
        """Fails unless `name`'s tests, `file`, were each run or skipped for
        `why`, and some ran, and reports the skips."""
        self.assertGreater(ran, 0, name)
        if skipped:
            print(f"skipped: {name}: {skipped} tests: {why}")
        self.assertEqual(ran + skipped, file["numberOfTests"], f"{name}: ran {ran}, skipped {skipped}")

    def run_vectors(self, name, check, select=lambda group: True, why=None):
        """Runs `check` on each test of `name` in a group `select` takes,
        counting the other groups' tests as skipped for `why`."""
        file = load(name)
        count = skipped = 0
        for group in file["testGroups"]:
            if not select(group):
                skipped += len(group["tests"])
                continue
            for test in group["tests"]:
                with self.subTest(file=name, tcId=test["tcId"]):
                    try:
                        check(group, test)
                    except pyrind.Error:
                        self.assertNotEqual(test["result"], "valid", test.get("comment"))
                    else:
                        self.assertNotEqual(test["result"], "invalid", test.get("comment"))
                count += 1
        self.assert_counted(name, file, count, skipped, why)

    def test_aead(self):
        def check(algorithm):
            def run(group, test):
                key = aead.Key(algorithm[group["keySize"]], bytes.fromhex(test["key"]))
                nonce, aad = bytes.fromhex(test["iv"]), bytes.fromhex(test["aad"])
                msg = bytes.fromhex(test["msg"])
                sealed = bytes.fromhex(test["ct"] + test["tag"])
                self.assertEqual(key.open(nonce, sealed, aad=aad), msg)
                self.assertEqual(key.seal(nonce, msg, aad=aad), sealed)

            return run

        # rind takes only 96-bit nonces, which these files' other groups vary.
        def standard(group):
            return group["ivSize"] == 96 and group["tagSize"] == 128

        gcm = {128: aead.AES_128_GCM, 192: aead.AES_192_GCM, 256: aead.AES_256_GCM}
        why = "another nonce or tag size"
        self.run_vectors("aes_gcm", check(gcm), standard, why)
        self.run_vectors("chacha20_poly1305", check({256: aead.CHACHA20_POLY1305}), standard, why)

    def test_xchacha20_poly1305(self):
        def run(group, test):
            key = aead.RandomizedNonceKey(bytes.fromhex(test["key"]))
            sealed = bytes.fromhex(test["ct"] + test["tag"])
            opened = key.open(bytes.fromhex(test["iv"]), sealed, aad=bytes.fromhex(test["aad"]))
            self.assertEqual(opened, bytes.fromhex(test["msg"]))

        self.run_vectors("xchacha20_poly1305", run, lambda group: group["tagSize"] == 128, "a short tag")

    def test_aes_cbc(self):
        sizes = {128: cipher.AES_128, 192: cipher.AES_192, 256: cipher.AES_256}

        def run(group, test):
            size, key = sizes[group["keySize"]], bytes.fromhex(test["key"])
            iv, ct = bytes.fromhex(test["iv"]), bytes.fromhex(test["ct"])
            plain = cipher.AesCbcDecryptingKey(size, key).decrypt_blocks(iv, ct)
            self.assertEqual(cipher.AesCbcEncryptingKey(size, key).encrypt_blocks(iv, plain), ct)
            msg = bytes.fromhex(test["msg"])
            self.assertEqual(plain[: len(msg)], msg)

        # These blocks carry PKCS#7 padding, which the binding leaves to its
        # caller, so only the valid vectors say what the blocks decrypt to.
        file = load("aes_cbc_pkcs5")
        count = skipped = 0
        for group in file["testGroups"]:
            for test in group["tests"]:
                if test["result"] == "valid":
                    with self.subTest(tcId=test["tcId"]):
                        run(group, test)
                    count += 1
                else:
                    skipped += 1
        self.assert_counted("aes_cbc_pkcs5", file, count, skipped, "padding the binding leaves to its caller")

    def test_key_wrap(self):
        sizes = {128: key_wrap.AES_128, 192: key_wrap.AES_192, 256: key_wrap.AES_256}

        def check(mode):
            def run(group, test):
                kek = key_wrap.AesKek(sizes[group["keySize"]], bytes.fromhex(test["key"]))
                msg, ct = bytes.fromhex(test["msg"]), bytes.fromhex(test["ct"])
                self.assertEqual(kek.unwrap_key(mode, ct), msg)
                self.assertEqual(kek.wrap_key(mode, msg), ct)

            return run

        self.run_vectors("aes_wrap", check(key_wrap.Mode.KW))
        self.run_vectors("aes_kwp", check(key_wrap.Mode.KWP))

    def test_hmac(self):
        def run(group, test):
            key = hmac.Key(hmac.HMAC_SHA256, bytes.fromhex(test["key"]))
            hmac.verify(key, bytes.fromhex(test["msg"]), bytes.fromhex(test["tag"]))

        # rind verifies whole tags only.
        self.run_vectors("hmac_sha256", run, lambda group: group["tagSize"] == 256, "a truncated tag")

    def test_hkdf(self):
        def run(group, test):
            prk = hkdf.Salt(hkdf.HKDF_SHA256, bytes.fromhex(test["salt"])).extract(bytes.fromhex(test["ikm"]))
            self.assertEqual(prk.expand(bytes.fromhex(test["info"]), test["size"]), bytes.fromhex(test["okm"]))

        self.run_vectors("hkdf_sha256", run)

    def test_x25519(self):
        def run(group, test):
            key = agreement.PrivateKey.from_scalar(agreement.X25519, bytes.fromhex(test["private"]))
            self.assertEqual(key.agree(bytes.fromhex(test["public"])), bytes.fromhex(test["shared"]))

        self.run_vectors("x25519", run)

    def test_ecdh_p256(self):
        def run(group, test):
            key = agreement.PrivateKey.from_scalar(agreement.ECDH_P256, int(test["private"], 16).to_bytes(32, "big"))
            self.assertEqual(key.agree(bytes.fromhex(test["public"])), bytes.fromhex(test["shared"]))

        self.run_vectors("ecdh_secp256r1_ecpoint", run)

    def verify_vectors(self, name, verifier_of):
        """Runs `name`'s signature vectors through `verifier_of(group)`, a
        function of the message and signature."""

        def run(group, test):
            verify = verifier_of(group)
            verify(bytes.fromhex(test["msg"]), bytes.fromhex(test["sig"]))

        self.run_vectors(name, run)

    def test_ed25519(self):
        self.verify_vectors(
            "ed25519",
            lambda group: ed25519.PublicKey(bytes.fromhex(group["publicKey"]["pk"])).verify,
        )

    def test_ecdsa_p256(self):
        algorithm = ecdsa.verify.P256_SHA256_ASN1
        self.verify_vectors(
            "ecdsa_secp256r1_sha256",
            lambda group: ecdsa.PublicKey.from_spki(algorithm, bytes.fromhex(group["publicKeyDer"])).verify,
        )

    def rsa_vectors(self, name, algorithm):
        def verifier_of(group):
            key = rsa.PublicKey.from_spki(bytes.fromhex(group["publicKeyDer"]))
            return lambda message, signature: key.verify(algorithm, message, signature)

        self.verify_vectors(name, verifier_of)

    def test_rsa_pkcs1(self):
        self.rsa_vectors("rsa_signature_2048_sha256", rsa.verify.PKCS1_SHA256)

    def test_rsa_pss(self):
        self.rsa_vectors("rsa_pss_2048_sha256_mgf1_32", rsa.verify.PSS_SHA256)

    def test_rsa_oaep(self):
        def run(group, test):
            key = rsa.DecryptingKey.from_pkcs8(rsa.OAEP_SHA256, bytes.fromhex(group["privateKeyPkcs8"]))
            plaintext = key.decrypt(bytes.fromhex(test["ct"]), label=bytes.fromhex(test["label"]))
            self.assertEqual(plaintext, bytes.fromhex(test["msg"]))

        self.run_vectors("rsa_oaep_2048_sha256_mgf1sha256", run)

    def test_ml_kem_encapsulation_keys(self):
        def run(group, test):
            kem.EncapsulationKey(kem.ML_KEM_768, bytes.fromhex(test["ek"]))

        self.run_vectors("mlkem_768_encaps", run)


if __name__ == "__main__":
    unittest.main()
