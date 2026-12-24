"""Shared classification of Lean proof foundations.

Both `admin/lean_dependencies.py` (which enforces ✓ vs ? marks) and `admin/ledger`
(which validates and publishes the TCB & Axiom Ledger) import this module so
the list of unaudited proof trees, non-trivial LLM-written Rust hand-models,
Rind-authored specs awaiting external grounding, and what the maintainer has
signed lives in one place, which `.github/CODEOWNERS` protects.

A definition that a pinned theorem's statement rests on, in a module
admin/lean-reviewed lists, is one of four kinds:

1. It transcribes a standard, down to one check, step or field layout, so that
   a slip in it would have a theorem claim something false of the standard:
   SPECS_AWAITING_GROUNDING lists it, and it blocks a ✓, until a proof shows it
   equal to an audited spec.
2. It says which inputs an API accepts: TRUSTED_API_POLICIES lists it with the
   source of each clause.
3. It models Rust and computes on data, as an XOR, a wipe, a memory, a vector
   store or a cipher loop does: COMPUTING_HAND_MODELS lists it, and it always
   blocks a ✓.
4. It is a routine contract (an invariant, a buffer or limb predicate, how
   rind holds a value, which what makes one and what reads it share, or a
   restatement of a definition classified elsewhere), or a hand-modelled
   wrapper that never touches the data: one that only picks a function, passes
   arguments, maps errors, or retries with fresh randomness. No list here holds
   it.

A ✓ needs the maintainer's signature on every one of these it reaches, in
HUMAN_REVIEWED_FOUNDATIONS: an `api-policy` for the second kind, and a
`routine-contract` or `core-or-shim` for the fourth. The first two lists and
the third name a definition once, in the committed module that holds it, and
cover each copy admin/prove makes of that module.
"""

import datetime
import functools
import hashlib
import itertools
from pathlib import Path
import re
import shutil
import subprocess
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]

# Proof trees that do not count as audited foundations on their own:
# - verified-garbage: LLM-generated ISA models, specs, and proofs; only rests on
#   foundations once refined against an audited ISA (such as Arm ASL via Sail or
#   s2n-bignum's x86.ml) and proven equivalent to Rind/audited specs.
# - curve25519-dalek: Beneficial AI Foundation's Lean proofs, held at ? until
#   externally audited.
# - elliptic-curve: the curve definitions those proofs' statements name.
UNAUDITED_TREES = (
    ("proofs/verified-garbage/", "vendored verified-garbage code"),
    ("proofs/curve25519-dalek/", "Beneficial AI Foundation's unaudited curve25519-dalek proofs"),
    ("proofs/elliptic-curve/", "the elliptic curves Beneficial AI Foundation's specs are stated over, unaudited"),
)

# The leakage policy needs its own audit even when Kraken proves the step.
X86_OBSERVER = "proofs/Foundations/Isa/Observer.lean"

# Non-trivial LLM-written Rust hand-models and SIMD intrinsic models that force
# ? until thinned/eliminated or audited: each computes something itself, as a
# loop does. A quote-checked wrapper that never touches the data does not block
# here: one that only picks a function, passes arguments, maps errors, or retries
# with fresh randomness, as the curve key redraws do (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276). It needs a
# signature below instead, as every other foundation of rind's own does.
# Lists each committed source, whose generated copy for another target counts too.
# COMPUTING_HAND_MODELS lists the ones that share a reviewed module with others.
NON_TRIVIAL_HAND_MODELS = frozenset(
    {
        "proofs/Rind/Portable/Compare.lean",
        "proofs/Rind/ReuseCache.lean",
        "proofs/Rind/X86_64/AesGcmModel.lean",
        "proofs/Rind/X86_64/HkdfExpand.lean",
        "proofs/Rind/X86_64/KemModel.lean",
        "proofs/Rind/X86_64/Simd.lean",
        "proofs/Rind/X86_64/VaesInitBinding.lean",
        "proofs/Rind/X86_64/VgAesGcmModel.lean",
        "proofs/Rind/X86_64/XWingModel.lean",
    }
)


# Rind-authored specs awaiting external grounding. A Rind-authored spec is a
# foundation only when it is audited upstream or proven equal to one, as
# `Rind.Sha3` and `Rind.MlKem` are to SymCrypt's Lean specs, `Rind.Vale` and
# `Rind.S2n*` transliterate Vale's and s2n-bignum's, and `Rind.Spec`'s X25519
# is to `Rind.HolX25519`'s transliteration of HOL Light's; one tested only against
# vectors leaves a row ? at best (maintainer, 2026-12-20,
# https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314). Each entry
# maps a module of `admin/lean-reviewed` to the standard it transcribes and the
# definitions, by name or namespace, that state it, or None for all of its
# definitions. The module's other declarations, such as lemmas and helpers that
# grounded specs share, stay reviewed. Each is grounded by, or waits there on, a quest under
# quest/m2/tcb/spec-grounding/, or on a GitHub issue while no audited spec covers it
# (rind#2446 for the AES modes). An API's outcome that also names rind's errors
# is listed where it says which encodings or keys the standard admits.
SEC1_POINTS = "SEC 1 section 2.3's point encodings (X9.62's, with its hybrid form)"
ECDSA_HASH = "FIPS 186-5 section 6.4's conversion of a digest to an integer"
ECDH = "SP 800-56A section 5.7.1.2's ECDH with a peer's point in SEC 1's encoding"
SPECS_AWAITING_GROUNDING = {
    "Rind.Exec.ChaCha": (
        "RFC 8439's ChaCha20, Poly1305 and AEAD, RFC 9001's ChaCha20 header "
        "protection, and draft-irtf-cfrg-xchacha",
        (
            "rind.spec.chacha20.hchacha20",
            "rind.spec.chacha20.headerProtectionMask",
            "rind.spec.chacha20poly1305.xKeyNonce",
            "rind.spec.chacha20poly1305.xseal",
            "rind.spec.chacha20poly1305.xopen",
        ),
    ),
    "Rind.Nist": (
        "FIPS 186-5's ECDSA on P-384 and P-521 (P-256 is grounded by HACL*'s audited P-256 specification)",
        (
            "rind.spec.ecdsaP384Sign",
            "rind.spec.ecdsaP384Verifies",
            "rind.spec.ecdsaP521Sign",
            "rind.spec.ecdsaP521Verifies",
        ),
    ),
    "Rind.Exec.HashSpec": ("RFC 8018's PBKDF2", ("rind.spec.pbkdf2",)),
    "Rind.Exec.HpkeSpec": (
        "RFC 9180's HPKE suite-ID encodings and ExtractAndExpand, its DHKEM scalar derivation, "
        "and draft-ietf-hpke-pq's labeled SHAKE256 seed derivation",
        (
            "rind.spec.hpke.deriveSeedInput",
            "rind.spec.hpke.extractAndExpand",
            "rind.spec.hpke.deriveX25519",
            "rind.spec.hpke.scalarValue",
            "rind.spec.hpke.candidate",
            "rind.spec.hpke.deriveNist",
            "rind.spec.hpke.kemSuiteId",
            "rind.spec.hpke.hpkeSuiteId",
        ),
    ),
    # Rind.RsaPssHacl proves RSASSA-PSS, with EMSA-PSS, MGF1, OS2IP, I2OSP and
    # RSAVP1, equal to Rind.Hacl.RsaPss, which transliterates HACL*'s
    # specs/Spec.RSAPSS.fst at f557259007db9933442dde10aa995c1b00bd3446, for
    # SHA-256, SHA-384 and SHA-512 with their output length as hLen, the only
    # hashes rind's PSS takes. HACL* signs with d, and Rind.RsaCrt proves the CRT
    # private operation, `rsasp1Crt`, equal to that for prime factors meeting
    # RFC 8017's relations. HACL* specifies neither RSASSA-PKCS1-v1_5 nor
    # RSAES-OAEP, which no quest grounds yet.
    "Rind.Rsa": (
        "RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP",
        (
            "rind.spec.rsa.rsassaPkcs1v15Verify",
            "rind.spec.rsa.rsassaPkcs1v15Sign",
            "rind.spec.rsa.rsaesOaepDecrypt",
            "rind.spec.rsa.rsaesOaepEncrypt",
        ),
    ),
    "Rind.Exec.Rsa": (
        "RFC 8017's RSASSA-PKCS1-v1_5 and RSAES-OAEP",
        (
            "rind.spec.rsa.emsaPkcs1v15Encode",
            "rind.spec.rsa.digestInfoSha1",
            "rind.spec.rsa.digestInfoSha256",
            "rind.spec.rsa.digestInfoSha384",
            "rind.spec.rsa.digestInfoSha512",
            "rind.spec.rsa.emeOaepEncode",
            "rind.spec.rsa.emeOaepDecode",
        ),
    ),
    "Rind.XWing": ("draft-connolly-cfrg-xwing-kem", ("rind.spec.xwing",)),
    "Rind.Exec.SlhDsa": ("FIPS 205's SLH-DSA", ("rind.spec.slhdsa",)),
    "Rind.Exec.Aes": ("RFC 9001's AES header protection", ("rind.vale.aesHeaderMask",)),
    # `aesCtr128`, CTR's 128-bit-counter AES-128 and AES-256 slice below 2^32
    # bytes, is grounded in HACL*'s `Spec.Agile.CTR` (`Rind.HaclAesEq`).
    "Rind.Exec.AesModes": (
        "SP 800-38A's CTR mode at every counter width, its CBC mode, and RFC 5652's PKCS#7 padding",
        tuple(f"rind.vale.{name}" for name in (
            "ctrBlock", "aesCtr", "cbcEncrypt", "cbcDecrypt", "pkcs7Pad", "pkcs7Unpad",
        )),
    ),
    # `kwAE256`, `kwAD256`, `kwpAE256` and `kwpAD256`, which take only the inputs
    # they are proven on, are grounded in the cryptol-specs aws-lc-verification
    # proves aws-lc's AES-256 key wrap against (`Rind.CryptolAesKwEq`).
    "Rind.Exec.AesKw": (
        "SP 800-38F's KW and KWP at every AES key size and length",
        tuple(f"rind.vale.{name}" for name in (
            "wStep", "kwW", "uStep", "kwWInv", "kwAE", "kwAD", "kwpAE", "kwpAD",
        )),
    ),
    "Rind.GcmSpec": ("SP 800-38D's truncated GCM tags", ("rind.vale.gcmDecryptTrunc",)),
    "Rind.Der.EcdsaSig": ("X.690's DER of ECDSA signatures", None),
    "Rind.Der.Keys": ("X.690's DER of RFC 5280, 5915, 5958, 8017 and 9881 key containers", None),
    "Rind.Der.Oid": ("X.690's DER of object identifiers", None),
    "Rind.Argon2.Spec": ("RFC 9106's Argon2id indexing and input lengths", None),
    # `Rind.Argon2.HaclBlakeSpec` grounds the one-shot hash, not the streaming
    # invariant stated over it.
    "Rind.Argon2.BlakeSpec": ("RFC 7693's BLAKE2b streaming invariant", ("Rind.Argon2.Hashes",)),
    "Rind.Argon2.HashSpec": ("RFC 9106's H0 and variable-length hash H'", None),
    "Rind.Argon2.BlockSpec": ("RFC 9106's compression function G", None),
    # BLAKE2b's round, `mix` and `schedule` are grounded through
    # `Rind.Argon2.HaclBlakeSpec`; only the BlaMka permutation awaits.
    "Rind.Argon2.MixingSpec": (
        "RFC 9106's BlaMka permutation P",
        ("Rind.Argon2.blaMka", "Rind.Argon2.modifiedAdd", "Rind.Argon2.permute"),
    ),
    "Rind.Argon2.TraversalSpec": ("RFC 9106's memory traversal and tag", None),
    # The limits on a private key's sizes are rind's, in `PrivKeyOk` below.
    "Rind.RsaCrt": ("RFC 8017 section 3.2's relations between an RSA private key's numbers", ("rind.spec.rsa.CrtRelations",)),
    "Rind.X86_64.P256Field": (SEC1_POINTS, ("rind.x86_64.x962Coords",)),
    "Rind.X86_64.P256": (SEC1_POINTS, ("rind.x86_64.p256PublicKey",)),
    "Rind.X86_64.P256Decompress": (SEC1_POINTS, ("rind.x86_64.P256Decompress.decompress",)),
    "Rind.X86_64.P256Ecdsa": (SEC1_POINTS, ("rind.x86_64.P256.x962Outcome",)),
    "Rind.X86_64.P256Signature": (
        f"{SEC1_POINTS}, and {ECDSA_HASH}",
        ("rind.x86_64.x962Compress", "rind.x86_64.x962Hybrid", "rind.x86_64.sha256E", "rind.x86_64.digestE"),
    ),
    "Rind.X86_64.P256Agreement": (ECDH, ("rind.x86_64.p256Agreement",)),
    "Rind.X86_64.P384": (SEC1_POINTS, ("rind.x86_64.p384Coords",)),
    "Rind.X86_64.P384Keygen": (SEC1_POINTS, ("rind.x86_64.p384PublicKey",)),
    "Rind.X86_64.P384Decompress": (SEC1_POINTS, ("rind.x86_64.P384Decompress.decompress",)),
    "Rind.X86_64.P384Ecdsa": (SEC1_POINTS, ("rind.x86_64.P384.x962Outcome",)),
    "Rind.X86_64.P384Signature": (
        f"{SEC1_POINTS}, and {ECDSA_HASH}",
        ("rind.x86_64.x962Compress384", "rind.x86_64.sha384E"),
    ),
    "Rind.X86_64.P384Agreement": (ECDH, ("rind.x86_64.p384Agreement",)),
    "Rind.X86_64.P521": (SEC1_POINTS, ("rind.x86_64.p521Coords",)),
    "Rind.X86_64.P521Keygen": (SEC1_POINTS, ("rind.x86_64.p521PublicKey",)),
    "Rind.X86_64.P521Ecdsa": (SEC1_POINTS, ("rind.x86_64.P521.x962Outcome",)),
    "Rind.X86_64.P521Signature": (ECDSA_HASH, ("rind.x86_64.sha512E",)),
    "Rind.X86_64.P521Agreement": (ECDH, ("rind.x86_64.p521Agreement",)),
    "Rind.X86_64.EcdsaPublicKey": (
        SEC1_POINTS,
        (
            "rind.x86_64.hybridAgrees",
            "rind.x86_64.P256.sec1Outcome",
            "rind.x86_64.P384.sec1Outcome",
            "rind.x86_64.P521.sec1Outcome",
            "rind.x86_64.P521.decompress",
        ),
    ),
    "Rind.X86_64.HpkeConstructors": (
        "RFC 9180 section 4.1's DHKEM shared secret over its KEM context, and draft-ietf-hpke-pq's seed derivation",
        ("rind.x86_64.constructors.transcript", "rind.x86_64.constructors.seedBytes"),
    ),
    "Rind.X86_64.HpkeSetup": (
        "RFC 9180's key schedule with the export-only AEAD identifier",
        ("rind.x86_64.setup.ExportOnly",),
    ),
    "Rind.X86_64.MlDsaSignFips": (
        "FIPS 204 Algorithm 7's setup and rejection loop, where every iteration rejects",
        ("rind.x86_64.MlDsaSignFips.signMuRejects", "rind.x86_64.MlDsaSignFips.signLoopRejects"),
    ),
    "Rind.X86_64.MlDsaVerifyFips": (
        "FIPS 204 Algorithm 8's checks of a signature's hints and norm",
        ("rind.x86_64.MlDsaVerifyFips.SigShapeOk",),
    ),
    "Rind.X86_64.MlKemDecapKey": (
        "FIPS 203's modulus check (equation 7.1) of a secret vector, and where a decapsulation key holds its encapsulation key",
        ("rind.x86_64.MlKemDecapKey.Reduced", "rind.x86_64.MlKemDecapKey.dkEk"),
    ),
    "Rind.X86_64.MlKemKem": (
        "FIPS 203's key generation seeds, d and z, as one 64-byte seed holds them",
        ("rind.x86_64.MlKemKem.seedD", "rind.x86_64.MlKemKem.seedZ"),
    ),
    "Rind.X86_64.MlKemKeygen": ("FIPS 203 Algorithm 13's seed expansion, G(d ‖ k)", ("rind.x86_64.MlKemKeygen.kgG",)),
}


class Clause(NamedTuple):
    """One limit an API policy sets, and where it comes from."""

    limit: str
    # What sets it, down to the file or section. Name rind where the limit is
    # its own, and never credit aws-lc-rs with a limit of rind's or ring's.
    source: str
    # The release or edition of `source` that was read.
    version: str


class Policy(NamedTuple):
    """Which inputs one of rind's APIs accepts, by its own choice."""

    what: str
    clauses: tuple[Clause, ...]
    # Why it is a choice of the API's, not a transcription of a standard.
    rationale: str


AWS_LC_RSA = "aws-lc, `is_public_component_of_rsa_key_good` in crypto/fipsmodule/rsa/rsa.c"

# Which inputs an API accepts, where rind chooses and no standard says, by the
# `module:declaration` that states it (maintainer, 2026-12-21,
# https://github.com/kixel-ai/rind/issues/2383). A policy grounds nothing: a
# definition it reaches that another list holds still blocks a ✓, and a ✓ that
# reaches the policy itself needs an `api-policy` signature below. Read each
# clause's source again when its pin moves in Cargo.lock.
TRUSTED_API_POLICIES = {
    "Rind.X86_64.RsaKey:rind.x86_64.KeyOk": Policy(
        "The RSA public keys that load, by modulus and exponent",
        (
            Clause("The modulus is odd", AWS_LC_RSA, "aws-lc-sys 0.47.0"),
            Clause("The modulus has at most 8192 bits", "aws-lc-rs, `validate_rsa_key` in src/rsa/key.rs", "aws-lc-rs 1.19.0"),
            Clause(
                "The modulus has at least 1017 bits",
                "rind's own floor for ring compatibility, `MIN_PUBLIC_MODULUS_BITS` in rind/src/mid/rsa_pub.rs: ring "
                "rounds a modulus up to whole bytes before holding it to 1024 bits, in src/rsa/public_modulus.rs. "
                "Each `VerificationAlgorithm` then sets its own floor",
                "ring 0.17.14",
            ),
            Clause("The exponent is odd, is not one, and is below 2^33", AWS_LC_RSA, "aws-lc-sys 0.47.0"),
        ),
        "RFC 8017 section 3.1 sets no size for a modulus and lets an exponent be as long. These limits bound what a "
        "hostile key costs, and load what callers of aws-lc-rs and ring can.",
    ),
    "Rind.X86_64.RsaPrivKey:rind.x86_64.PrivKeyOk": Policy(
        "The RSA private keys that load, by their eight numbers",
        (
            Clause("The public half meets `KeyOk`", "rind, `RsaPrivateKey::new` in rind/src/mid/rsa_priv.rs", "rind 0.6.0"),
            Clause(
                "The modulus has at least 2047 bits",
                "rind's own floor for ring compatibility, `MIN_MODULUS_BITS` in rind/src/mid/rsa_priv.rs: ring takes "
                "2047 bits, in src/rsa/keypair.rs, where aws-lc-rs takes no fewer than 2048",
                "ring 0.17.14",
            ),
            Clause(
                "Both factors are odd, p fills at least 128 bytes and q exceeds one",
                "rind, `RsaPrivateKey::new` in rind/src/mid/rsa_priv.rs, which tests no factor for primality. ring asks "
                "more, equal widths in multiples of 512 bits",
                "rind 0.6.0",
            ),
            Clause(
                "Each factor has at most 4096 bits, and the private exponent at most 8192",
                "rind's storage, `MAX_PRIVATE_MODULUS_BITS` in rind/src/mid/rsa_priv.rs",
                "rind 0.6.0",
            ),
        ),
        "The sizes are rind's choice. The relations between the numbers are RFC 8017's, which its last field takes from "
        "`rind.spec.rsa.CrtRelations`, listed as a spec awaiting grounding.",
    ),
    "Rind.X86_64.RsaLoad:rind.x86_64.CanLoad": Policy(
        "The decoded RSAPrivateKey structures that load",
        (
            Clause(
                "The public exponent's encoding has at most eight bytes, whatever its value",
                "rind, `public_exponent` in rind/src/high/rsa.rs",
                "rind 0.6.0",
            ),
            Clause("The numbers meet `PrivKeyOk`", "rind, `RsaPrivateKey::new` in rind/src/mid/rsa_priv.rs", "rind 0.6.0"),
        ),
        "RFC 8017 and X.690 let an INTEGER be any length. Decoding the structure is `Rind.Der`'s, listed as a spec "
        "awaiting grounding.",
    ),
    "Rind.X86_64.MlKemDecapKey:rind.x86_64.MlKemDecapKey.Accepted": Policy(
        "The encoded ML-KEM decapsulation keys that load",
        (
            Clause(
                "The key passes the hash check of its encapsulation key",
                "FIPS 203 section 7.3, as `Rind.SymCrypt.MlKem` states it",
                "FIPS 203 (August 2024)",
            ),
            Clause(
                "Every coefficient of its encapsulation key and of its secret vector is below q",
                "rind, `DecapKey::parse` in rind/src/mid/mlkem.rs, which runs FIPS 203 section 7.2's check on both, "
                "since Wycheproof's vectors refuse such a key",
                "rind 0.6.0",
            ),
        ),
        "FIPS 203 checks a decapsulation key's length and hash alone, so running the modulus checks is the API's choice. "
        "The check of the secret vector, `Reduced`, and the layout, `dkEk`, are FIPS 203's, listed as specs awaiting "
        "grounding.",
    ),
    "Rind.Argon2.Api:Rind.Argon2.ValidLengths": Policy(
        "The shortest salt Argon2id takes",
        (
            Clause(
                "A salt has at least eight bytes",
                "rind, `check_lengths` in rind/src/high/argon2.rs, as the `argon2` crate's `MIN_SALT_LEN` has it",
                "argon2 0.6.0",
            ),
        ),
        "RFC 9106 only recommends a salt's length, so refusing a short one is the API's choice. Its own limits, "
        "`RfcLengths`, are listed as specs awaiting grounding with `Rind.Argon2.Spec`.",
    ),
}


# Hand models that compute on data, by the `module:declaration` that holds each,
# in a reviewed module whose other declarations do not (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276). Each
# always blocks a ✓, whatever is signed, until Aeneas translates it, a proven
# routine is bound to it, or an audit replaces it. A wrapper that never touches
# the data belongs here never.
COMPUTING_HAND_MODELS = {
    **{
        f"Rind.Argon2.FunsExternal:rind.argon2.low.{name}": what for name, what in {
            "argon2Xor": "the XOR of a block into its destination",
            "generic.zeroise.zeroise": "the wipe of a buffer",
            "generic.argon2.write_word": "a word's store into a block",
            "generic.argon2.Argon2Memory.new": "the allocation of the memory",
            "generic.argon2.Argon2Memory.count": "how many of a lane's blocks are set",
            "generic.argon2.Argon2Memory.write": "a block's store into the memory",
            "generic.argon2.Argon2Memory.push": "a lane's next block",
            "generic.argon2.Argon2Memory.block": "a block's load from the memory",
            "generic.argon2.Argon2Memory.compress": "the memory's compression step, in place",
        }.items()
    },
    "Rind.Argon2.Wipe:rind.argon2.wipe": "the assembly's wipe loop",
    "Rind.X86_64.MlKem.AssemblyExternal:rind.x86_64.low.x86_64.mlkem_sample_poly_ntt_8x.load": "a 512-bit vector load",
    "Rind.X86_64.MlKem.AssemblyExternal:rind.x86_64.low.x86_64.mlkem_sample_poly_ntt_8x.store_low": "a store of half a coefficient vector",
    "Rind.X86_64.Aes.FunsExternal:rind.x86_64.aes.low.x86_64.aes_gcm_vg.VgKey.make": "a GCM key's round keys and hash key, laid out for the routine",
    "Rind.Aarch64.Aes.FunsExternal:rind.aarch64.aes.low.aarch64.aes_gcm_vg.VgKey.make": "a GCM key's round keys and hash key, laid out for the routine",
    "Rind.X86_64.Rsa.AssemblyExternal:rind.x86_64.low.posint.PosInt.mod_inverse": "an inverse, zero past its own words",
}


# What rind asks of the machine and the system it runs on, by name past the
# target's namespace: the entry and data-independent timing guards, each
# dispatch's choice by CPU (and, for ChaCha20-Poly1305, message length), the
# build's target, and the system's random source. Each is opaque to Lean, reads
# no secret and computes no part of a result, so a theorem may assume one
# returns and what: an entry's `cpu` and `os` say where its rows run, and no
# mark covers randomness.
ENVIRONMENT = frozenset({
    "low.entry.Entry.new_secret",
    "low.entry.Entry.new_public",
    "low.entry.Entry.assert_held",
    "low.entry.Entry.assert_secret_held",
    "low.mcdt.Mcdt.enter",
    "build.isLinuxGnu",
    "low.aarch64.cpu.HaveCryptoExt.check",
    "low.aarch64.cpu.HaveSha3.check",
    "low.aarch64.cpu.HaveSha3.check_fast",
    "low.aarch64.cpu.HaveSve2.check",
    "low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check",
    "low.aarch64.curve25519_ifma.Curve25519Ifma.check",
    "low.aarch64.p256_vg.P256.check",
    "low.aarch64.p256_vg.P256.check_public_key",
    "low.aarch64.p384_vg.MulBase.check",
    "low.aarch64.p384_vg.Verify.check",
    "low.arm.cpu.HaveCryptoExt.check",
    "low.arm.cpu.HaveNeon.check",
    "low.x86_64.cpu.HaveAesHardware.check",
    "low.x86_64.cpu.HaveAvx2.check",
    "low.x86_64.cpu.HaveAvx2.check_ed25519_verify",
    "low.x86_64.cpu.HaveAvx2.check_edwards25519",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.check",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere",
    "low.x86_64.cpu.HaveAvx512ForMlKem.check",
    "low.x86_64.cpu.HaveAvx512ForRsa.check",
    "low.x86_64.cpu.HaveAvx512Vl.check",
    "low.x86_64.cpu.HaveAvxMovbeForAesGcm.check",
    "low.x86_64.cpu.HaveBmi2Adx.check",
    "low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open",
    "low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal",
    "low.x86_64.cpu.HaveIfmaForVgPoly1305.check",
    "low.x86_64.cpu.HaveSha256.check",
    "low.x86_64.cpu.HaveSse41.check",
    "low.x86_64.cpu.HaveSsse3.check",
    "low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check",
    "low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check",
    "low.x86_64.curve25519_ifma.Curve25519Ifma.check",
    "low.x86_64.mlkem768_vg.Encaps.check",
    "low.x86_64.mlkem768_vg.KeyPair.check",
    "low.x86_64.p256_vg.P256.check",
    "low.x86_64.p256_vg.P256.check_public_key",
    "low.x86_64.p384_vg.MulBase.check",
    "low.x86_64.p384_vg.Verify.check",
    "low.x86_64.sha1_mux.path",
    "low.x86_64.sha256_mux.path",
    "low.x86_64.sha512.path",
    "getrandom.fill",
    "getrandom.fillBorrowed",
    "mid.p256.PrivateKey.draw",
    "mid.p384.PrivateKey.draw",
    "mid.p521.PrivateKey.draw",
})

# Predicates of rind's own that only restrict a theorem's inputs, by name past
# the target's namespace, and the caller limit each documents. A caller must
# meet it, so no pinned theorem has to prove it. Never list a claim about code:
# that needs a proof, and admin/lean_dependencies.py refuses it here anyway.
INPUT_PRECONDITIONS: dict[str, str] = {
    "chacha20poly1305.JointInputs":
        "the AAD, the message, and Poly1305's state of at least 200 bytes are live at once in armv7's 32-bit "
        "address space, so the two inputs hold at most 2^32 - 200 bytes together, as `jointInputs_iff` proves",
}


class Category(NamedTuple):
    """One kind of foundation the maintainer signs."""

    # Whether it is an axiom, which no other category covers, or a definition.
    axiom: bool
    # The most lines of hand-written Lean, without comments, its closure may
    # hold, so that what is signed stays short enough to read.
    lines: int
    # Whether an entry must say what upstream text, at which commit or
    # version, it restates.
    upstream: bool
    # The `module:declaration` keys an axiom's review may name.
    scope: str | None
    what: str


# Each limit fits the largest closure of its kind, as measured on 2026-12-23,
# and no more (maintainer, 2026-12-22): 171 lines for aarch64's AES-256-GCM
# axiom, 125 for an ABI rule over the generic call descriptor, 216 for HACL*'s
# AES, 95 for CBC, 103 for an X25519 shim and 178 for SHA-3's streaming state.
# So rind's ML-DSA and SLH-DSA specs, at 353 and 461, need an audited source.
CATEGORIES = {
    "generated-hol-axiom": Category(
        True, 200, True, r"Rind\.(X86_64|Aarch64)\.Generated\.\w+:rind\.(x86_64|aarch64)\.\w+",
        "a HOL Light theorem admin/hol-axioms restates"),
    "minimal-abi-axiom": Category(
        True, 150, False, r"Rind\.(X86_64|Aarch64)\.Abi:rind\.(x86_64\.sysv_x86_64_call|aarch64\.aapcs64_call)\.\w+",
        "one family of Rust calls into proven assembly"),
    "transliterated-spec": Category(False, 250, True, None, "an upstream spec rewritten in Lean"),
    "tiny-spec": Category(False, 100, True, None, "a standard's short definition, read against its text"),
    "core-or-shim": Category(False, 150, False, None, "a model of Rust's core or a dispatch Aeneas cannot translate"),
    "api-policy": Category(False, 100, True, None, "which inputs an API accepts"),
    "routine-contract": Category(False, 200, False, None, "what a routine promises its caller"),
}


class Review(NamedTuple):
    """The maintainer's signature on one declaration and everything under it."""

    # The declaration and its module. A definition's covers every target's
    # copy with the same digest. An axiom's covers only the one it names.
    module: str
    declaration: str
    category: str
    reviewer: str
    # The day of the review, as YYYY-MM-DD.
    date: str
    # What `admin/lean_dependencies.py --foundations` prints for it.
    sha256: str
    # Why it says what it should.
    justification: str
    # What it restates and at which commit or version. An API policy names the
    # source and version behind each clause.
    upstream: str = ""

    @property
    def key(self):
        return f"{self.module}:{self.declaration}"


# Everything the maintainer has signed (maintainer, 2026-12-22,
# https://github.com/kixel-ai/rind/pull/2593). A ✓ needs an entry here for each
# declaration of rind's own that its theorems' statements, or the axioms under
# their proofs, rest on. The digest covers the declaration, all it leads to, and
# for a generated HOL Light axiom the Rust it binds, so changing any of that
# voids the entry. Only a pull request @kixelated approves may add one
# (CONTRIBUTING.md#signed-foundations). Never add, edit or re-hash an entry on
# an agent's own judgment.
HUMAN_REVIEWED_FOUNDATIONS: tuple[Review, ...] = ()

# The only account whose reviews count, which .github/CODEOWNERS also names.
REVIEWERS = frozenset({"@kixelated"})

# The theorems behind the ✓ entries that predate the signatures, which keep
# their marks until the maintainer signs what they rest on. Only remove from
# this list: every other ✓ needs its signatures first. It empties with
# quest/m1/foundations/maintainer-review-current-checkmarks.md.
AWAITING_HUMAN_REVIEW = frozenset({
    "rind.aarch64.md5_context_spec",
    "rind.aarch64.md5_digest_api_spec",
    "rind.aarch64.sha3Family_fips202",
    "rind.aarch64.sha3_family_context",
    "rind.aarch64.sha3_family_digest",
    "rind.aarch64.sha3_family_finish_reset",
    "rind.aarch64.x25519_agree",
    "rind.aarch64.x25519_from_scalar",
    "rind.aarch64.x25519_generate",
    "rind.aarch64.x25519_public_key",
    "rind.aarch64.x25519_shared_secret",
    "rind.armv7.md5_context_spec",
    "rind.armv7.md5_digest_api_spec",
    "rind.mcu.md5_context_spec",
    "rind.mcu.md5_digest_api_spec",
    "rind.portable.md5_context_spec",
    "rind.portable.md5_digest_api_spec",
    "rind.portable.sha3Family_fips202",
    "rind.portable.sha3_family_context",
    "rind.portable.sha3_family_digest",
    "rind.portable.sha3_family_finish_reset",
    "rind.x86_64.md5_context_spec",
    "rind.x86_64.md5_digest_api_spec",
    "rind.x86_64.sha3Family_fips202",
    "rind.x86_64.sha3_family_context",
    "rind.x86_64.sha3_family_digest",
    "rind.x86_64.sha3_family_finish_reset",
})

# Lean vendored from upstream, by module, with the digest of the file reviewed
# against upstream's. Each file's header names its source, commit and changes.
# These need no signature, and any edit needs a new digest here.
VENDORED_UPSTREAM = {
    "Rind.SymCrypt.Clmul": "8080f9231f21479380de0f4e1250bd32e38d9f8eac3187e9e6eb5b9c2349d7c6",
    "Rind.SymCrypt.Defs": "3911fb20682663e0340ec35519c74939e8c40d4e9ec5ba9c9815eb7db9e9f0e9",
    "Rind.SymCrypt.MlKem": "4c648e93ad3cef40ad97dd617a2a9cdade6ccae545ae9df6370eb7c7d786e716",
    "Rind.SymCrypt.MlKemNtt": "e437b3659116718a6f2f41104e94db454f9cb6794c26f4696d176bc8c379e3d3",
    "Rind.SymCrypt.MlKemPolynomials": "025651461343039a6650053a26909cf27ed22f0b0b3a799984a6d0994abf516c",
    "Rind.SymCrypt.NatBit": "630c013fe76f9a935afe54526f74477fc93b0ef1f7acf7bca139344be403f362",
    "Rind.SymCrypt.Round": "cced1458225ed87cfb5d18c8f5a3e7d988a1dfbe0b41da018e54405622029c41",
    "Rind.SymCrypt.Sha3": "ca702fd40a370357133b4df35f0df1fa15dd207e61127052e7ffe6f9dc2a8e01",
    "Rind.SymCrypt.Xof": "1441c3d9e1e192530512d793976c3406f1b0950cecec641c0067c947fb36cee2",
}

# What no signature can stand in for: these need a proof against an audited
# source (maintainer, 2026-12-21). Module prefixes, with why.
UNSIGNABLE = (
    ("Rind.Der", "DER specs must be proven equal to an audited one"),
    ("Foundations.Isa", "ISA models must be refined against an audited one"),
    ("RindIsa", "ISA models must be refined against an audited one"),
    ("ArmPilot", "ISA models must be refined against an audited one"),
    ("AvxIfma", "vendored LLM-generated code"),
    ("Cosim", "vendored LLM-generated code"),
    ("VerifiedGarbage", "vendored LLM-generated code"),
    ("VgOwned", "vendored LLM-generated code"),
    ("Curve25519Dalek", "externally unaudited proofs"),
    ("ForHumans", "externally unaudited proofs"),
    ("Proofs", "externally unaudited proofs"),
    ("EllipticCurve", "externally unaudited specs"),
)


def unsignable(module) -> str | None:
    """Why no signature can cover anything in `module`, or None."""
    module = ".".join(map(str, module)) if not isinstance(module, str) else module
    return next((why for prefix, why in UNSIGNABLE if module == prefix or module.startswith(prefix + ".")), None)


def translated(module: tuple) -> bool:
    """Whether Aeneas wrote `module` from rind's Rust. It is the code a theorem
    is about, not something it trusts, so it needs no signature. `admin/ledger`
    checks that no such file is hand-written."""
    return module[0] == "Rind" and module[-1] in ("Funs", "Types")


def check_reviews(reviews=None):
    """Refuse a malformed or forbidden signature."""
    reviews = HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews
    seen = set()
    for r in reviews:
        def fail(why):
            raise ValueError(f"admin/lean_foundations.py: the review of {r.key} {why}")

        if r.category not in CATEGORIES:
            fail(f"has unknown category {r.category!r}")
        if why := unsignable(r.module):
            fail(f"is not allowed: {why}")
        # Else a call's signature could clear an axiom no audited proof backs.
        if (scope := CATEGORIES[r.category].scope) and not re.fullmatch(scope, r.key):
            fail(f"cannot be a {r.category}, which is {CATEGORIES[r.category].what}")
        if translated(tuple(r.module.split("."))) or r.module in VENDORED_UPSTREAM:
            fail("is of a translation or vendored file, which needs none")
        if r.reviewer not in REVIEWERS:
            fail(f"is by {r.reviewer!r}, not {' or '.join(sorted(REVIEWERS))}")
        try:
            if datetime.date.fromisoformat(r.date).isoformat() != r.date:
                raise ValueError
        except ValueError:
            fail(f"has no YYYY-MM-DD date but {r.date!r}")
        if not re.fullmatch(r"[0-9a-f]{64}", r.sha256):
            fail("has no SHA-256 digest")
        if not r.justification.strip():
            fail("gives no justification")
        if CATEGORIES[r.category].upstream and not r.upstream.strip():
            fail(f"names no upstream source, which a {r.category} needs")
        at = tuple(r.module.split(".")), tuple(r.declaration.split("."))
        if model := computing_hand_model(*at):
            fail(f"cannot stand in for {model}, a hand model that computes on data")
        if bool(listing("API policy", *at)) != (r.category == "api-policy"):
            fail("is an api-policy exactly where TRUSTED_API_POLICIES gives its sources")
        if (r.key, r.sha256) in seen:
            fail("is listed twice")
        seen.add((r.key, r.sha256))


def any_target(key):
    """A `module:declaration` key with its target, if any, left open."""
    return re.sub(rf"\b(Rind|rind)\.(?:{_TARGET})(?=\.)", r"\1.*", key)


def signature(key, record, reviews=None):
    """The review that covers a foundation's `record`, or None and why not. A
    changed declaration, or a change to anything under it, has another digest."""
    if "refused" in record:
        return None, f"rests on {record['refused']}"
    why = "has no review"
    for r in HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews:
        category = CATEGORIES[r.category]
        # An axiom speaks for one target's assembly, so no copy shares its review.
        if not (r.key == key if record["axiom"] else any_target(r.key) == any_target(key)):
            continue
        if r.sha256 != record["sha256"]:
            why = f"changed since its review of {r.date}"
        elif category.axiom != record["axiom"]:
            return None, f"is {'an axiom' if record['axiom'] else 'no axiom'}, so it cannot be a {r.category}"
        elif record["lines"] > category.lines:
            return None, f"rests on {record['lines']} lines, more than the {category.lines} a {r.category} may"
        else:
            return r, None
    return None, why


def unsigned(foundations, reviews=None):
    """Why no review covers each of a theorem's `foundations` that none does."""
    return {key: why for key, record in sorted(foundations.items()) if (why := signature(key, record, reviews)[1])}


def full_theorems(entries):
    """The theorems of every Rind entry that claims a ✓."""
    return {t for e in entries if e["library"] == "rind" and e.get("status", "full") == "full" for t in e["theorems"]}


def check_used(foundations, reviews=None):
    """Refuse a review that covers none of the `foundations` a ✓ rests on, as
    one does once anything under what it signed changes."""
    for r in HUMAN_REVIEWED_FOUNDATIONS if reviews is None else reviews:
        why = [signature(key, record, [r])[1] for key, record in foundations.items() if any_target(key) == any_target(r.key)]
        if all(why):
            raise ValueError(f"admin/lean_foundations.py: {r.key}, reviewed {r.date}, " + (why[0] if why else "is nothing a ✓ rests on"))


def check_awaiting(entries, awaiting=None):
    """Refuse a theorem spared a signature that no ✓ needs, which would spare
    whatever later takes its name."""
    awaiting = AWAITING_HUMAN_REVIEW if awaiting is None else awaiting
    if stale := sorted(awaiting - full_theorems(entries)):
        raise ValueError(f"admin/lean_foundations.py's AWAITING_HUMAN_REVIEW names theorems behind no ✓, so remove them: {', '.join(stale)}")


def check_vendored(root: Path):
    """Refuse a vendored upstream file whose content is not the one reviewed."""
    for module, digest in VENDORED_UPSTREAM.items():
        path = root / "proofs" / f"{module.replace('.', '/')}.lean"
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{path} is not the vendored file admin/lean_foundations.py reviewed against upstream")


# The directories under proofs/Rind/ that hold one target's proofs each.
TARGETS = ("X86_64", "Aarch64", "Armv7", "Portable", "Mcu")
_TARGET = "|".join((*TARGETS, *map(str.lower, TARGETS)))


def untargeted(name) -> str:
    """A declaration's name without its target's namespace, `rind.<arch>`, since
    every target's copy of a definition is reviewed once."""
    parts = [str(p) for p in name]
    if parts[0] == "rind" and len(parts) > 2 and parts[1] in ("x86_64", "aarch64", "armv7", "portable", "mcu"):
        parts = parts[2:]
    return ".".join(parts)


@functools.cache
def copies() -> tuple[tuple[str, str], ...]:
    """What admin/lean-copies maps to each copy: a module to a module, or every
    module under a namespace, written `<namespace>.*`, to another namespace."""
    bash = shutil.which("bash") or "bash"
    lines = subprocess.check_output([bash, str(ROOT / "admin/lean-copies"), "--map"], cwd=ROOT, text=True).splitlines()
    return tuple(tuple(line.split()) for line in lines if line)


@functools.cache
def committed() -> frozenset[str]:
    """The proof files this checkout holds as sources, apart from what
    admin/prove generates, which Git ignores."""
    return frozenset(subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "proofs"], cwd=ROOT, text=True).splitlines())


def reviewed_modules():
    """The modules admin/lean-reviewed lists."""
    modules = set()
    for line in (ROOT / "admin/lean-reviewed").read_text().splitlines():
        if fields := line.partition("#")[0].split():
            modules.update(tuple(fields[0].split(".")) + (leaf,) for leaf in fields[1:])
    return modules


def lean_path(module: str) -> str:
    """The repo-relative file of a module of rind's."""
    return f"proofs/{module.replace('.', '/')}.lean"


def lineages(module: str, tracked) -> list[tuple[str, ...]]:
    """The modules admin/prove copies `module` through, from each `tracked` one
    it starts at. A tracked module is no copy, and one that Aeneas writes from
    Rust starts at none."""
    if lean_path(module) in tracked:
        return [(module,)]
    # A line for this module alone says more than one for its whole target.
    sources = [source for source, copy in copies() if copy == module] or [
        source[:-1] + module[len(copy) + 1:] for source, copy in copies()
        if source.endswith(".*") and module.startswith(copy + ".")
    ]
    return [(*chain, module) for source in sources for chain in lineages(source, tracked)]


# Where admin/prove renames a copy's declarations by more than their target:
# the copies' modules, and what replaces what in each name.
COPY_RENAMES = (
    # The portable backend's Rust keeps its own path in every target.
    (r"Rind\.(Armv7|Mcu)\..+", r"\.low\.(armv7|mcu)\.", ".low.portable."),
    (r"Rind\.(Portable|Mcu)\.(AesGcm|AesModesApi|GhashNohw)", r"^(rind\.\w+)\.", r"\1.aes."),
    (r"Rind\.(Portable|Mcu)\.GhashFold", r"\.integer\.", ".aes."),
    (r"Rind\.Armv7\.GhashFold", r"\.integer\.", "."),
    (r"Rind\.Armv7\.Nist\.P384\..+", r"^rind\.armv7\.nist\.", "rind.armv7.nist.P384."),
    (r"Rind\.Armv7\.Nist\.P521\..+", r"^rind\.armv7\.nist\.", "rind.armv7.nist.P521."),
    (r"Rind\.Armv7\.(Nist\.P384\..+|P384Scalar)", "256", "384"),
    (r"Rind\.Armv7\.P521Scalar", "256", "521"),
)

# The listed definitions a copy leaves out with the section that holds them, by
# the copy, and why each is no loss. Every other one must be there, under the
# name `copied` gives, or the full replay fails.
OMITTED_FROM_COPIES = {
    "Rind.Armv7.P384": {
        "Rind.X86_64.P384:rind.x86_64.p384Coords": "Rind.Armv7.P384Field is the copy of the half that holds it",
    },
    "Rind.Armv7.P521EcdsaBase": {
        "Rind.X86_64.P521Ecdsa:rind.x86_64.P521.x962Outcome": "Rind.Armv7.P521Ecdsa is the copy of the half that holds it",
    },
}


def copied(name: str, chain) -> str:
    """What the last module of a chain `lineages` gives calls the declaration
    that the first calls `name`."""
    for source, copy in zip(chain, chain[1:]):
        old, new = source.split(".")[1], copy.split(".")[1]
        name = name.replace(old, new).replace(old.lower(), new.lower())
        for module, pattern, to in COPY_RENAMES:
            if re.fullmatch(module, copy):
                name = re.sub(pattern, to, name)
    return name


def spec_keys(specs=None) -> list[str]:
    """Each entry of `SPECS_AWAITING_GROUNDING`, as `module:name`, or as
    `module` where it lists every definition."""
    specs = SPECS_AWAITING_GROUNDING if specs is None else specs
    return [module if name is None else f"{module}:{name}" for module, (_, names) in specs.items() for name in (names or [None])]


def inventory() -> list[tuple[str, str]]:
    """The kind and key of each definition the three lists name."""
    return [
        *(("spec awaiting grounding", key) for key in spec_keys()),
        *(("computing hand model", key) for key in COMPUTING_HAND_MODELS),
        *(("API policy", key) for key in TRUSTED_API_POLICIES),
    ]


@functools.cache
def listed_in(module: str) -> tuple[tuple[str, str, str], ...]:
    """What the lists name in `module`, as itself or as a copy: each entry's
    kind and key, and its declaration's name here, none for them all."""
    entries = [(kind, key, *key.partition(":")[::2]) for kind, key in inventory()]
    # Every listed module is a committed one (`check_inventory`).
    chains = [(module,)] if any(source == module for *_, source, _ in entries) else lineages(module, committed())
    return tuple((kind, key, copied(name, chain)) for chain in chains for kind, key, source, name in entries if source == chain[0])


def within(name: str, listed: str) -> bool:
    """Whether `name` is the `listed` declaration or lies in its namespace."""
    return not listed or name == listed or name.startswith(listed + ".")


def shown(name: tuple) -> str:
    """A declaration's dotted name. A private one's is `_private.<module>.<n>.<name>`."""
    parts = [str(p) for p in name]
    return ".".join(parts[next(i for i, p in enumerate(parts) if p.isdigit()) + 1:] if parts[0] == "_private" else parts)


def listing(kind: str, module: tuple, name: tuple) -> str | None:
    """The key of the entry of that kind which covers the definition `name`
    declared in `module`, or None."""
    entries = [(key, listed) for of, key, listed in listed_in(".".join(map(str, module))) if of == kind]
    return next((key for key, listed in entries if within(shown(name), listed)), None) if entries else None


def ungrounded_spec(module: tuple, name: tuple) -> str | None:
    """The entry of `SPECS_AWAITING_GROUNDING`, as `module` or `module:name`,
    that a definition `name` declared in `module` states, or None."""
    return listing("spec awaiting grounding", module, name)


def computing_hand_model(module: tuple, name: tuple) -> str | None:
    """The entry of `COMPUTING_HAND_MODELS` that a definition `name` declared
    in `module` is, or None."""
    return listing("computing hand model", module, name)


def check_inventory(reviewed):
    """Refuse a malformed entry of the three lists, or a misplaced one.
    `reviewed` is the modules admin/lean-reviewed lists. No generated copy need
    exist."""
    def fail(key, why):
        raise ValueError(f"admin/lean_foundations.py: {key} {why}")

    for key, policy in TRUSTED_API_POLICIES.items():
        texts = [policy.what, policy.rationale, *(text for clause in policy.clauses for text in clause)]
        if not policy.clauses or not all(text.strip() for text in texts):
            fail(key, "lacks its text, its rationale, or a clause's limit, source or version")
    for key, what in COMPUTING_HAND_MODELS.items():
        if not what.strip():
            fail(key, "does not say what it computes")
    entries = [(kind, key, *key.partition(":")[::2]) for kind, key in inventory()]
    for kind, key, module, name in entries:
        if not name and kind != "spec awaiting grounding":
            fail(key, f"names no declaration, as each {kind} must")
        # Every definition of an unreviewed module blocks a ✓ already. A spec
        # the targets share may be listed before its module is reviewed.
        per_target = module.split(".")[1] in (*TARGETS, "Argon2")
        if (per_target or kind != "spec awaiting grounding") and tuple(module.split(".")) not in reviewed:
            fail(key, "is in a module that admin/lean-reviewed does not list")
    for (kind, key, module, name), (other, taken, held, inner) in itertools.combinations(entries, 2):
        if module == held and (within(name, inner) or within(inner, name)):
            fail(taken, f"is listed as {other} and, by {key}, as {kind}")
    for copy, omitted in OMITTED_FROM_COPIES.items():
        sources = {chain[0] for chain in lineages(copy, committed())}
        for key, why in omitted.items():
            if not why.strip() or key.partition(":")[0] not in sources or all(key != listed for _, listed in inventory()):
                fail(key, f"cannot be left out of {copy}, unless it is listed, {copy} copies its module, and the entry says why")


def check_declared(declared):
    """Refuse an entry of the three lists that a full replay contradicts, given
    each (module, name) it `declared`. Each must name a definition of every
    replayed copy of its module, except where `OMITTED_FROM_COPIES` says
    otherwise, since a copy that renamed it would pass as reviewed."""
    replayed = {}
    for module, name in declared:
        replayed.setdefault(".".join(map(str, module)), set()).add(shown(name))
    found, wrong = set(), []
    for module, names in sorted(replayed.items()):
        for _, key, listed in listed_in(module):
            here = any(within(name, listed) for name in names)
            if here:
                found.add(key)
            if here == (key in OMITTED_FROM_COPIES.get(module, {})):
                wrong.append(f"{module} {'declares' if here else 'does not declare'} {listed}, for {key}")
    wrong += [f"no module declares {key}" for _, key in inventory() if key not in found]
    if wrong:
        raise ValueError(f"admin/lean_foundations.py does not match the kernel replay: {'; '.join(wrong)}")


def of_environment(name) -> bool:
    """Whether `name` is one of `ENVIRONMENT`, in a target's own translation or
    in a family's, `rind.<arch>.<family>`, which translates the same Rust again."""
    name = untargeted(name)
    return name in ENVIRONMENT or name.partition(".")[2] in ENVIRONMENT


def unaudited_reason(relpath: str) -> str | None:
    """Return why a repo-relative Lean path is an unaudited foundation, or None."""
    norm = relpath.replace("\\", "/")
    if norm == X86_OBSERVER:
        return f"unaudited x86_64 leakage observer ({norm})"
    for prefix, label in UNAUDITED_TREES:
        if norm.startswith(prefix):
            return f"{label} ({norm})"
    prefix, _, rest = norm.partition("proofs/Rind/")[2].partition("/")
    alike = {f"proofs/Rind/{target}/{rest}" for target in TARGETS} if prefix in TARGETS else set()
    if not NON_TRIVIAL_HAND_MODELS.isdisjoint(alike | {norm}):
        return f"non-trivial LLM-written Rust or SIMD hand-model ({norm})"
    return None
