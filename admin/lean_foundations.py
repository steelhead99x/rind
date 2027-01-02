"""Shared classification of Lean proof foundations, axioms, and trust footnotes.

Both `admin/lean_dependencies.py` (which classifies pinned theorems from the
kernel replay graph) and `admin/ledger` / `admin/bench-report` (which validate
and publish the TCB & Axiom Ledger and website proof pages) import this module
so upstream foundations, axiom categories, trust-base footnotes, API policies,
and Rind-authored specs/models live in one place.

A `✓` requires a kernel-replayed end-to-end Lean proof with:
- no `sorry`, `native_decide`, or unpinned compiler override;
- every reached Lean `axiom` explicitly allowlisted in
  `proofs/allowed-axioms.jsonl` and published verbatim on the website;
- no open / undischarged hypothesis (`open_assumptions`);
- every non-upstream trust-base dependency (Arm Sail ISA, cosimulated x86-64
  ISA, ABI calling-convention axiom, Rind-authored spec, Rind/forked HOL Light
  proof, or hardware-tested SIMD/Rust hand model) disclosed mechanically via
  `TRUST_FOOTNOTES`.
"""

import functools
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import NamedTuple

import lean_copies
from lean_axioms import load_allowed
from lean_source import strip

ROOT = Path(__file__).resolve().parents[1]

SHA = r"([0-9a-f]{40})"


class Foundation(NamedTuple):
    """An external project rind's proofs build on, publicly maintained with named human reviewers."""

    name: str
    owner: str
    repo: str
    # The file rind pins it in, or a glob of files that must all name one revision.
    pin: str
    # Matches the revision there. None takes admin/audit's pattern for that file.
    pattern: str | None = None
    # What of it counts, or how the pin is held, as Markdown.
    note: str = ""
    # The path below its repository to link at the revision, for one accepted in part.
    path: str = ""
    # Another file and pattern whose match must be a prefix of the revision.
    agrees: tuple[str, str] | None = None
    # The pinned revision expected where a bump needs an explicit update here.
    only: str | None = None
    # For a bundled tool, the release's source commit and the tool commit it pins.
    bundled: tuple[str, str] | None = None


# External foundations rendered into proofs/docs/trust-base.md by `admin/ledger fix`.
AUDITED_FOUNDATIONS = (
    Foundation("Lean", "Lean FRO", "https://github.com/leanprover/lean4",
               "proofs/lean-toolchain", r"^leanprover/lean4:(v\S+)$"),
    Foundation("Mathlib", "Lean community", "https://github.com/leanprover-community/mathlib4",
               "proofs/lake-manifest.json", rf'/mathlib4\.git",[^}}]*?"rev": "{SHA}"',
               "The revision Aeneas requires"),
    Foundation("Aeneas", "AeneasVerif", "https://github.com/AeneasVerif/aeneas",
               "proofs/lakefile.toml", rf'^git = "https://github\.com/AeneasVerif/aeneas"\n(?:#.*\n)*rev = "{SHA}"$',
               "`flake.nix` takes the same revision's release",
               agrees=("flake.nix", r'aeneas-release = "nightly-[0-9.]+-([0-9a-f]{7,})";')),
    # The release ships both. Keep Charon's pin beside the Aeneas release pin so
    # ledger checks remain offline and still render Charon's own revision.
    Foundation("Charon", "AeneasVerif", "https://github.com/AeneasVerif/charon",
               "proofs/lakefile.toml", rf'^git = "https://github\.com/AeneasVerif/aeneas"\n(?:#.*\n)*rev = "{SHA}"$',
               "The release bundles Charon at the revision in Aeneas's `charon-pin`",
               bundled=("b434e6e83413c88a359dd15a2068885ccc4744c2", "d8d7ce8db0d39b017f79d139ecf838134e22c14e")),
    Foundation("Kraken", "AeneasVerif", "https://github.com/AeneasVerif/kraken",
               "proofs/lakefile.toml", rf'^git = "https://github\.com/AeneasVerif/kraken"\nrev = "{SHA}"$',
               agrees=("proofs/lake-manifest.json", rf'"rev": "{SHA}"(?=[^{{}}]*"name": "Kraken")')),
    Foundation("Arm ASL via Sail", "REMS, from Arm's published ASL", "https://github.com/rems-project/sail-arm",
               "admin/import-sail",
               note="Source for Rind's AArch64 `ArmPilot` slice, cosimulated against hardware and QEMU (footnote ¹)"),
    Foundation("HOL Light", "John Harrison", "https://github.com/jrh13/hol-light",
               "flake.nix", rf'rev = "{SHA}";\s*in\s*pkgs\.fetchFromGitHub \{{\s*owner = "jrh13";\s*repo = "hol-light";',
               note="Upstream runs the s2n-bignum and mlkem-native proofs; rind replays only its own and forked ones"),
    Foundation("s2n-bignum", "AWS", "https://github.com/awslabs/s2n-bignum",
               "thirdparty/s2n-bignum/RIND.md",
               note="Forked proofs and routines listed in `RIND.md` carry footnote ⁵"),
    Foundation("mlkem-native", "Post-Quantum Cryptography Alliance", "https://github.com/pq-code-package/mlkem-native",
               "admin/import-mlkem-native"),
    Foundation("HACL* and Vale", "Project Everest", "https://github.com/hacl-star/hacl-star", "admin/import-hacl"),
    Foundation("fiat-crypto", "MIT", "https://github.com/mit-plv/fiat-crypto", "admin/import-fiat"),
    Foundation("aws-lc-verification", "AWS", "https://github.com/awslabs/aws-lc-verification", "admin/import-proof-quotes"),
    Foundation("SymCrypt", "Microsoft", "https://github.com/microsoft/SymCrypt",
               "proofs/Rind/SymCrypt/*.lean", rf"microsoft/SymCrypt\), `[^`]+` at\n-- {SHA}\.",
               "Its Lean specs, each file held to its digest in `admin/lean_foundations.py`"),
    Foundation("Archive of Formal Proofs", "Its editors", "https://github.com/isabelle-prover/mirror-afp-devel",
               "proofs/Rind/AfpSec1.lean", rf"isabelle-prover/mirror-afp-devel/blob/{SHA}/",
               "Only `Crypto_Standards` and `Elliptic_Curves_Group_Law`, and only at this commit", "thys",
               only="0e7ecfb4006aeae4b694816c1d291a710c4367ab"),
    Foundation("EverParse", "Project Everest", "https://github.com/project-everest/everparse",
               "proofs/Rind/EverParseDer.lean", rf"project-everest/everparse/tree/{SHA}/",
               "Only `src/ASN1`, over `src/lowparse`, and only at this commit", "src/ASN1",
               only="de81a0f33893b61309ee78c583f47bf35b7648e8"),
)


class Footnote(NamedTuple):
    """One non-upstream trust-base disclosure attached mechanically to a ✓."""

    id: str
    symbol: str
    short: str
    title: str
    description: str


# Mechanically derived trust-base footnotes shown beside ✓ marks on tables and
# explained on /foundations and /verified/<slug>. An entry with no footnotes
# rests solely on Lean, Mathlib, Aeneas/Charon, and unmodified upstream
# proofs/specs. Keep all descriptions free of banned third-party LLM project
# names (AGENTS.md).
TRUST_FOOTNOTES = (
    Footnote(
        "sail", "¹", "Arm Sail ISA",
        "Arm ASL via Sail (ArmPilot)",
        "Assembly semantics derived from Arm’s official ASL via Sail, cosimulated against hardware and QEMU.",
    ),
    Footnote(
        "cosim-isa", "²", "Cosimulated x86-64 ISA",
        "Cosimulated x86-64 instruction model",
        "Assembly semantics over Rind’s x86-64 instruction model, cosimulated against real CPUs and Intel SDE (partially refined against Kraken).",
    ),
    Footnote(
        "abi", "³", "ABI call axiom",
        "ABI calling-convention axioms",
        "Call-boundary axioms linking Rust wrappers to Lean-verified assembly (System V AMD64 / AAPCS64); entry/exit satisfiability and emitted object bytes are checked in CI.",
    ),
    Footnote(
        "rind-spec", "⁴", "Rind-authored spec",
        "Rind-authored specifications",
        "Theorem or call axiom stated against a Lean transcription of the standard (RFC, FIPS, or X.690 DER) that Rind maintains and nobody has audited, checked against Wycheproof, ACVP/CAVP, RFC vectors, and differential oracles.",
    ),
    Footnote(
        "rind-hol", "⁵", "Rind/forked HOL Light",
        "Rind or forked HOL Light proofs",
        "Uses a HOL Light assembly proof written or modified by Rind, replayed in CI against the emitted object bytes.",
    ),
    Footnote(
        "hand-model", "⁶", "SIMD / Rust hand model",
        "Hand models of SIMD & Rust",
        "Uses a hand-written Lean model of Rust that Aeneas cannot yet translate: a SIMD intrinsic, a standard-library item, a function-pointer dispatch, or the key caches’ concurrency contract. Tests run most of them against the compiled Rust, and CI checks the Rust they quote is unchanged.",
    ),
)
TRUST_FOOTNOTE_BY_ID = {f.id: f for f in TRUST_FOOTNOTES}
TRUST_FOOTNOTE_ORDER = {f.id: i for i, f in enumerate(TRUST_FOOTNOTES)}


class AxiomCategory(NamedTuple):
    """One category of Lean axiom listed on /verified/<slug> and /foundations."""

    id: str
    title: str
    upstream: bool
    description: str


# Display order for Lean axioms: Rind-authored / custom axioms first so readers
# inspect the smallest non-upstream trust surface immediately, followed by
# unmodified upstream theorems.
AXIOM_CATEGORIES = (
    AxiomCategory(
        "abi-call",
        "ABI calling-convention axioms",
        False,
        "Closed per-family call rules connecting Rust wrappers to Lean-verified assembly under System V AMD64 or AAPCS64, with `#check_spec_boundary` satisfiability witnesses and release-byte checks.",
    ),
    AxiomCategory(
        "rind-hol",
        "Rind & forked HOL Light axioms",
        False,
        "Generated from HOL Light proofs written or modified by Rind (replayed in `admin/prove hol-light` against emitted object bytes).",
    ),
    AxiomCategory(
        "upstream-hol",
        "Upstream HOL Light axioms",
        True,
        "Mechanically translated by `admin/hol-axioms` from unmodified upstream s2n-bignum and mlkem-native HOL Light theorems, checked against upstream object bytes. Rind does not rerun upstream’s proofs of them.",
    ),
    AxiomCategory(
        "quoted-upstream",
        "Quoted upstream axioms",
        True,
        "Restated beside machine-checked quotes (`admin/prove quotes`) of upstream fiat-crypto, Vale, SAW, or NSym proofs.",
    ),
)
AXIOM_CATEGORY_BY_ID = {c.id: c for c in AXIOM_CATEGORIES}
AXIOM_CATEGORY_ORDER = {c.id: i for i, c in enumerate(AXIOM_CATEGORIES)}

# Proof trees carrying Rind's cosimulated ISA models and vendored assembly proofs.
UNAUDITED_TREES = (
    ("proofs/verified-garbage/", "cosimulated ISA / vendored assembly proof code"),
)

# The leakage policy needs its own audit even when Kraken proves the step.
X86_OBSERVER = "proofs/Foundations/Isa/Observer.lean"

# Models of Rust or SIMD intrinsics, disclosed via footnote ⁶ (`hand-model`),
# that `models_rust` cannot recognize by their name or their quotes.
UNQUOTED_HAND_MODELS = frozenset({"Rind.X86_64.Simd", "Rind.X86_64.SimdTypes"})


# Rind-authored specifications not yet proven equal to an audited upstream spec.
# Reaching one attaches footnote ⁴ (`rind-spec`) to a ✓ entry rather than
# blocking it; each is tested against Wycheproof, ACVP/CAVP, RFC vectors, and
# differential oracles. Each entry maps a module to the standard it transcribes
# and the definitions (by name or namespace) that state it, or None for all of
# its definitions.
SPECS_AWAITING_GROUNDING = {
    "Rind.Exec.ChaCha": (
        "RFC 9001's ChaCha20 header protection, and draft-irtf-cfrg-xchacha's HChaCha20 and AEAD",
        (
            "rind.spec.chacha20.hchacha20",
            "rind.spec.chacha20.headerProtectionMask",
            "rind.spec.chacha20poly1305.xchacha",
        ),
    ),
    "Rind.Exec.HashSpec": ("RFC 8018's PBKDF2", ("rind.spec.pbkdf2",)),
    "Rind.Exec.HpkeSpec": (
        "RFC 9180's HPKE suite-ID encodings, ExtractAndExpand and export-only key schedule, its DHKEM scalar derivation, "
        "and draft-ietf-hpke-pq's labeled SHAKE256 seed derivation",
        (
            "rind.spec.hpke.deriveSeedInput",
            "rind.spec.hpke.extractAndExpand",
            "rind.spec.hpke.candidate",
            "rind.spec.hpke.deriveNist",
            "rind.spec.hpke.kemSuiteId",
            "rind.spec.hpke.hpkeSuiteId",
            "rind.spec.hpke.exportOnlySuiteId",
            "rind.spec.hpke.exportOnlySecret",
        ),
    ),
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
    "Rind.MlDsaSpec": ("FIPS 204's ML-DSA", None),
    "Rind.XWing": ("draft-connolly-cfrg-xwing-kem", ("rind.spec.xwing",)),
    "Rind.Exec.Aes": ("RFC 9001's AES header protection", ("rind.vale.aesHeaderMask",)),
    "Rind.Exec.AesModes": (
        "SP 800-38A's CTR mode at every counter width, its CBC mode, and RFC 5652's PKCS#7 padding",
        tuple(f"rind.vale.{name}" for name in (
            "ctrBlock", "aesCtr", "cbcEncrypt", "cbcDecrypt", "pkcs7Pad", "pkcs7Unpad",
        )),
    ),
    "Rind.Exec.AesKw": (
        "SP 800-38F's KW and KWP at every AES key size and length",
        tuple(f"rind.vale.{name}" for name in (
            "wStep", "kwW", "uStep", "kwWInv", "kwAE", "kwAD", "kwpAE", "kwpAD",
        )),
    ),
    "Rind.GcmSpec": ("SP 800-38D's truncated GCM tags", ("rind.vale.gcmDecryptTrunc",)),
    # Rind.Der.X690 proves every reader these modules specify equal to
    # Rind.EverParseDer, which transliterates EverParse's src/ASN1 at
    # de81a0f33893b61309ee78c583f47bf35b7648e8. They stay here because the
    # schemas X690 states over it are rind's own: EverParse does not have them.
    "Rind.Der.EcdsaSig": ("X.690's DER of ECDSA signatures", None),
    "Rind.Der.Keys": ("X.690's DER of RFC 5280, 5915, 5958, 8017 and 9881 key containers", None),
    "Rind.Der.Oid": ("X.690's DER of object identifiers", None),
    "Rind.RsaCrt": ("RFC 8017 section 3.2's relations between an RSA private key's numbers", ("rind.spec.rsa.CrtRelations",)),
    "Rind.X86_64.P256Signature": ("X9.62's hybrid point encoding", ("rind.x86_64.x962Hybrid",)),
    "Rind.X86_64.HpkeConstructors": (
        "RFC 9180 section 4.1's DHKEM shared secret over its KEM context",
        ("rind.x86_64.constructors.transcript",),
    ),
}


class Clause(NamedTuple):
    """One limit an API policy sets, and where it comes from."""

    limit: str
    source: str
    version: str


class Policy(NamedTuple):
    """Which inputs one of rind's APIs accepts, by its own choice."""

    what: str
    clauses: tuple[Clause, ...]
    rationale: str


AWS_LC_RSA = "aws-lc, `is_public_component_of_rsa_key_good` in crypto/fipsmodule/rsa/rsa.c"

# Which inputs an API accepts, where rind chooses and no standard says, by the
# `module:declaration` that states it. Published on `/rigor/policies`.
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
        "`rind.spec.rsa.CrtRelations`.",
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
        "RFC 8017 and X.690 let an INTEGER be any length. Decoding the structure is `Rind.Der`'s.",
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
        "Both are `Rind.SymCrypt.MlKem`'s `Encaps.KeyCheck`, the secret vector's on the key's first `384 k + 32` bytes, "
        "of which it reads only the vector.",
    ),
}


# Hand models that compute on data, by `module:declaration`, disclosed via
# footnote ⁶ (`hand-model`).
COMPUTING_HAND_MODELS: dict[str, str] = {}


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
    "low.aarch64.curve25519_ifma.Curve25519Ifma.check",
    "low.aarch64.p384_vg.MulBase.check",
    "low.aarch64.p384_vg.Verify.check",
    "low.x86_64.cpu.HaveAesHardware.check",
    "low.x86_64.cpu.HaveAvx2.check",
    "low.x86_64.cpu.HaveAvx2.check_ed25519_verify",
    "low.x86_64.cpu.HaveAvx2.check_edwards25519",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.check",
    "low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5",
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
    "low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe",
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
})

# Predicates of rind's own that only restrict a theorem's inputs, by name past
# the target's namespace, and the caller limit each documents. Never list a
# claim about code.
INPUT_PRECONDITIONS: dict[str, str] = {}


# Lean vendored from upstream, by module, with the digest of the file reviewed
# against upstream's. Each file's header names its source, commit and changes.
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

# Packages pinned to a specific verified commit in proofs/lake-manifest.json.
PINNED_UPSTREAM = {"Kraken": "2d43729d743c5c28a1f66ccb71de275c95ddcc2e"}

# The directories under proofs/Rind/ that hold one target's proofs each.
TARGETS = ("X86_64", "Aarch64", "Portable", "Mcu")
_TARGET = "|".join((*TARGETS, *map(str.lower, TARGETS)))

# The other modules a pinned theorem's statement may rest on without a footnote,
# past `Rind.` and, for `target`, the target's directory: specs quoted from or
# proven equal to upstream's, and the layouts, invariants and CPU conditions
# that proofs state. List one only after reading what its definitions claim. A
# spec that is Rind's own transcription goes in `SPECS_AWAITING_GROUNDING`. Listing
# a module covers only the definitions `STATED_DEFINITIONS` names in it.
STATED_MODULES = {
    "shared": frozenset("""
Aes AesSbox Bytes BytesLayout ChaChaCursor Ed25519 Exec.Aes Exec.AesInverse Exec.AesKw Exec.AesModes Exec.Clmul
Exec.Ed25519 Exec.Fips256 Exec.Fips512 Exec.Gf128 Exec.HashSpec Exec.HpkeSpec Exec.Keccak Exec.Nist Exec.Prelude
Exec.Rfc8439 Exec.Rsa Exec.S2nSha256 Exec.S2nSha512 Exec.Sha2 Exec.Sha3 Exec.Vale GcmStreamProof Gf128 GhashSpec
Hacl.RsaPss HaclCurve25519 HaclHashSpec HaclHmacHkdf HaclHpke HaclP256 HolInverseMod HolX25519 Lanes MlDsaRounding
MlKemPacking MlKemSample Nist NistGroup P256Group P256Multiples P384Group P384Multiples P521Group Parts Radix25519
Rsa S2nGcm S2nMlDsa S2nMlKem Sha2 Sha3 Spec.Bytes Spec.Nist Spec.X25519 Vale
""".split()),
    "target": frozenset("""
AeadApi AeadVec AesBlockLayout AesGcm AesGcmAead AesGcmApi AesGcmBytes AesGcmClmul AesGcmComposed AesGcmGlue
AesGcmLong AesGcmVaes AesKey AesKw AesModesApi AesModesSpec AesNohw AesNohwCipher AesNohwKey AesNohwRound
AesOps.KeyBits AesQuic AwsLc Blockwise ChaCha20 ChaCha20Cipher ChaCha20Poly1305 ChaCha20Poly1305Api
ChaCha20Poly1305Core ChaCha20Poly1305Separate ChaChaParts ChaChaQuic ChaChaSealerApi CipherBytes Curve25519.Fiat
Curve25519.FiatScalar DigestApi EcdsaPublicKey Ed25519 Ed25519Ifma Edwards.Curve25519.Fiat
Edwards.Curve25519.FiatScalar Edwards.Ed25519 Edwards32.Curve25519.Fiat Edwards32.Curve25519.FiatScalar
Edwards32.Ed25519 Entry GcmBackend GcmSealer GhashClmul GhashDispatch GhashFold GhashPmull Hkdf Hmac HmacApi Hpke
HpkeConstructors HpkeHacl KeccakDispatch KeyLoad LinuxBuild Md5 MlDsaKeyPair MlDsaKeygen MlDsaNatural MlDsaParams
MlDsaRoutines MlDsaSignApi MlDsaSignFips MlDsaTables MlDsaVerify MlDsaVerifyFips MlKemApi MlKemCoding MlKemDecapKey
MlKemEncrypt MlKemKem MlKemKeygen MlKemLayout MlKemPke MlKemPoly MlKemTables OaepApi OaepLoad P256 P256Agree
P256Agreement P256Decompress P256Ecdsa P256Field P256Signature P384 P384Agreement P384Decompress P384Ecdsa
P384Keygen P384Signature P521 P521Agreement P521Ecdsa P521Keygen P521Msm P521Signature Poly1305Unbounded Rejection
Rsa RsaApi RsaIfma RsaKey RsaLoad RsaPrivKey RsaPrivate RsaPss RsaPublic RsaSign S2nBignum S2nCurve25519 Sha
Sha256Padding Sha3 Sha512 Sha512Context Sha512Entry ShaBlocks VaesKey VaesPowers ValeAesGcm VgChaCha20
VpaesFfi VpaesKeyIs VpaesModel VpaesScheduleLayout X25519Agreement XWing XWingApi
""".split()),
}

# The definitions of rind's that statements rest on in the modules above and in
# each target's `Generated`, `Release` and `Abi`, as `module:name` lines. One
# added there later holds back every ✓ that rests on it until its author reads
# it as a possible spec, and lists it here or in `SPECS_AWAITING_GROUNDING`. A
# theorem is there where its statement has a `match`, which Lean names after it.
# `module:*` is every definition of a module that one of `BUILD_WRITERS` writes.
STATED_DEFINITIONS = ROOT / "admin/lean-stated"

# For each folder, the first words of the header of each tool that writes modules
# of machine code, or of calls into it, from the release build, the Rust wrappers or
# VG's checked contracts. `admin/prove` compares each module there that has one,
# whole, with what its tool writes, but none in a folder below.
BUILD_WRITERS = {
    "Aarch64.Release": ("admin/aarch64-words from rind's release build.",),
    "X86_64.Release": ("admin/kraken-objects from the release build of ",),
    **{f"{target}.Generated": ("admin/assembly-wrapper-bindings from Rust operands.\n", "admin/prove from checked VG contracts.\n")
       for target in ("Aarch64", "X86_64")},
}

# What the vendored assembly's x86_64 and AArch64 models share. Each is stated
# only beside one of them, which carries the footnote. `VerifiedGarbage.Impl`
# holds the programs themselves, whose bytes `admin/vg-bytes` compares.
VENDORED_MACHINE = frozenset({"VerifiedGarbage.TCB.Code", "VerifiedGarbage.TCB.Mem", "VerifiedGarbage.TCB.Sig"})

# Modules defining Rind's ABI call-boundary predicates.
ABI_MODULES = frozenset({
    "Rind.Abi",
    "Rind.CallDesc",
    "Rind.CallLayout",
    "Rind.MemoryBytes",
    "Rind.X86_64.AsmLayout",
    "Rind.X86_64.SysV",
    "Rind.X86_64.Kraken.Call",
    "Rind.Aarch64.Aapcs64",
    "Rind.Aarch64.Aapcs64Result",
    "Rind.Aarch64.Machine",
})


@functools.cache
def quoted_axiom_sources() -> dict[tuple[tuple, tuple], tuple[str, str]]:
    """Each quoted upstream axiom (fiat-crypto, Vale, SAW, NSym), as
    `(module, name) -> (source_kind, rust_path)`."""
    allowed = load_allowed(ROOT / "proofs/allowed-axioms.jsonl")
    quotes, declared = {}, {}
    for line in subprocess.check_output([sys.executable, ROOT / "admin/proof-quotes", "list"], text=True).splitlines():
        source, file, leaf, rust, namespace = line.split()
        if source not in {"fiat-crypto", "vale", "saw", "nsym"}:
            raise ValueError(f"unknown quote source {source}")
        name = (*namespace.split("."), leaf)
        if name not in allowed:
            raise ValueError(f"proofs/allowed-axioms.jsonl does not list {'.'.join(name)}, which {file} quotes")
        module = ("Rind", *file.removesuffix(".lean").split("/"))
        quotes[module, name] = (source, rust)
        declared.setdefault(module, []).append(name)
    axioms = dict(quotes)
    for source, copy in copies():
        module = tuple(source.split("."))
        for name in declared.get(module, ()):
            target = tuple(copied(".".join(name), (source, copy)).split("."))
            if target not in allowed:
                raise ValueError(f"proofs/allowed-axioms.jsonl does not list {'.'.join(target)}, which {copy} copies from {source}")
            axioms[tuple(copy.split(".")), target] = quotes[module, name]
    return axioms


@functools.cache
def quoted_axioms() -> dict[tuple[tuple, tuple], str]:
    """The Rust file each quoted upstream axiom speaks for."""
    return {k: rust for k, (_, rust) in quoted_axiom_sources().items()}


def translated(module: tuple) -> bool:
    """Whether Aeneas wrote `module` from rind's Rust. `admin/ledger` checks
    that no such file is hand-written."""
    return module[0] == "Rind" and module[-1] in ("Funs", "Types")


def full_theorems(entries):
    """The theorems of every Rind entry that claims a ✓."""
    return {t for e in entries if e["library"] == "rind" and e.get("status", "full") == "full" for t in e["theorems"]}


def check_vendored(root: Path):
    """Refuse a vendored upstream file whose content is not the one reviewed."""
    for module, digest in VENDORED_UPSTREAM.items():
        path = root / "proofs" / f"{module.replace('.', '/')}.lean"
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{path} is not the vendored file admin/lean_foundations.py pins against upstream")


@functools.cache
def pinned_upstream(root: Path = ROOT):
    """PINNED_UPSTREAM's packages, refusing one that Lake fetches at another commit."""
    fetched = {p["name"]: p.get("rev") for p in json.loads((root / "proofs/lake-manifest.json").read_text())["packages"]}
    for name, approved in PINNED_UPSTREAM.items():
        if fetched.get(name) != approved:
            raise ValueError(f"proofs/lake-manifest.json pins {name} at {fetched.get(name)}, but admin/lean_foundations.py "
                             f"pins {approved} (PINNED_UPSTREAM)")
    return frozenset(PINNED_UPSTREAM)


def untargeted(name) -> str:
    """A declaration's name without its target's namespace, `rind.<arch>`."""
    parts = [str(p) for p in name]
    if parts[0] == "rind" and len(parts) > 2 and parts[1] in ("x86_64", "aarch64", "portable", "mcu"):
        parts = parts[2:]
    return ".".join(parts)


def copies() -> tuple[tuple[str, str], ...]:
    """Each module that proofs/copies.toml makes from another, after that one."""
    return lean_copies.manifest().copies()


@functools.cache
def committed() -> frozenset[str]:
    """The proof files this checkout holds as sources, apart from what
    admin/prove generates, which Git ignores."""
    return frozenset(subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "proofs"], cwd=ROOT, text=True).splitlines())


@functools.cache
def committed_files() -> frozenset[str]:
    """Every file this checkout holds as a source."""
    return frozenset(f for f in subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard"], cwd=ROOT, text=True).splitlines() if (ROOT / f).is_file())


def lean_path(module: str) -> str:
    """The repo-relative file of a module of rind's."""
    return lean_copies.manifest().path(module)


def lineages(module: str, tracked) -> list[tuple[str, ...]]:
    """The modules admin/lean-copies makes `module` through, from each `tracked`
    one it starts at. A tracked module is no copy, and one that Aeneas writes from
    Rust starts at none."""
    if lean_path(module) in tracked:
        return [(module,)]
    return [(*chain, module) for source, copy in copies() if copy == module for chain in lineages(source, tracked)]


# Listed definitions a copy intentionally leaves out.
OMITTED_FROM_COPIES: dict[str, dict[str, str]] = {}


def copied(name: str, chain, renames=None) -> str:
    """What the last module of a chain `lineages` gives calls the declaration
    that the first calls `name`, by the manifest's renames unless given others."""
    renames = lean_copies.manifest().declarations if renames is None else renames
    for source, copy in zip(chain, chain[1:]):
        old, new = source.split(".")[1], copy.split(".")[1]
        name = name.replace(old, new).replace(old.lower(), new.lower())
        for modules, pattern, to in renames:
            if modules.fullmatch(copy):
                name = pattern.sub(to, name)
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
    """What the lists name in `module`, as itself or as a copy."""
    entries = [(kind, key, *key.partition(":")[::2]) for kind, key in inventory()]
    chains = [(module,)] if any(source == module for *_, source, _ in entries) else lineages(module, committed())
    return tuple((kind, key, copied(name, chain, renames=())) for chain in chains for kind, key, source, name in entries if source == chain[0])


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


def check_inventory():
    """Refuse a malformed or overlapping entry in the three lists."""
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
    for (kind, key, module, name), (other, taken, held, inner) in itertools.combinations(entries, 2):
        if module == held and (within(name, inner) or within(inner, name)):
            fail(taken, f"is listed as {other} and, by {key}, as {kind}")
    for copy, omitted in OMITTED_FROM_COPIES.items():
        sources = {chain[0] for chain in lineages(copy, committed())}
        for key, why in omitted.items():
            if not why.strip() or key.partition(":")[0] not in sources or all(key != listed for _, listed in inventory()):
                fail(key, f"cannot be left out of {copy}, unless it is listed, {copy} copies its module, and the entry says why")


def check_stated_modules():
    """Refuse a `STATED_MODULES` entry whose module is gone."""
    exists = lean_copies.manifest().exists
    gone = [m for m in STATED_MODULES["shared"] if not exists(f"Rind.{m}")]
    gone += [m for m in STATED_MODULES["target"] if not any(exists(f"Rind.{target}.{m}") for target in TARGETS)]
    if gone:
        raise ValueError(f"admin/lean_foundations.py lists modules that do not exist: {', '.join(sorted(gone))}")


def check_declared(declared):
    """Refuse an entry of the three lists that a full replay contradicts."""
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


_QUOTE = re.compile(r"^\s*-- quote:", re.M)
_OPAQUE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe)\s+)*opaque\s+(\S+)")


def models_rust(module: str, source: str) -> bool:
    """Whether a hand-written module stands in for Rust that Aeneas does not
    translate: it fills in Aeneas's externals, models the standard library, or
    quotes the Rust it was written from."""
    return module.endswith("External") or module.startswith("Rind.Core.") or module in UNQUOTED_HAND_MODELS or bool(_QUOTE.search(source))


def opaque_names(source: str) -> frozenset[str]:
    """The constants a Lean source declares `opaque`. No proof can see through
    one, so it says nothing of the Rust beyond its type."""
    scope, found = [], set()
    for line in strip(source, keep_lines=True).splitlines():
        if m := re.match(r"(namespace|section)\b\s*(\S*)", re.sub(r"^(?:@\[[^\]]*\]\s*|public\s+|noncomputable\s+)*", "", line)):
            scope.append(m[2] if m[1] == "namespace" else "")
        elif re.match(r"end\b", line) and scope:
            scope.pop()
        elif m := _OPAQUE.match(line):
            found.add(".".join([*filter(None, scope), m[1]]))
    return frozenset(found)


@functools.cache
def hand_model(module: str) -> frozenset[str] | None:
    """The opaque constants of a module that models Rust by hand, as itself or
    as a copy, or None if it is no such module."""
    if module.split(".")[0] != "Rind" or translated(tuple(module.split("."))):
        return None
    opaque, models = set(), False
    for chain in lineages(module, committed()):
        source = (ROOT / lean_path(chain[0])).read_text(encoding="utf-8")
        models |= models_rust(chain[0], source)
        opaque |= {copied(name, chain) for name in opaque_names(source)}
    return frozenset(opaque) if models else None


def hand_model_files() -> list[str]:
    """The committed files that model Rust by hand."""
    return sorted(
        path for path in committed()
        if path.startswith("proofs/Rind/") and path.endswith(".lean") and (ROOT / path).is_file()
        and hand_model(path.removeprefix("proofs/").removesuffix(".lean").replace("/", ".")) is not None
    )


def models_by_hand(module: tuple, name: tuple) -> bool:
    """Whether a definition is a hand-written, transparent model of Rust."""
    opaque = hand_model(".".join(map(str, module)))
    return opaque is not None and shown(name) not in opaque


def unaudited_reason(relpath: str) -> str | None:
    """Return why a repo-relative Lean path is a non-upstream model, or None."""
    norm = relpath.replace("\\", "/")
    if norm == X86_OBSERVER:
        return f"x86_64 leakage observer ({norm})"
    for prefix, label in UNAUDITED_TREES:
        if norm.startswith(prefix):
            return f"{label} ({norm})"
    return None


def unclassified(module: tuple, name: tuple) -> bool:
    """Whether nothing here says what a stated definition of rind's is: Aeneas's
    or another tool's output, upstream's, a disclosed model, spec, or call rule,
    or a module `STATED_MODULES` lists. It could be an ungrounded spec, so a ✓
    may not rest on it until its author lists the module or its footnote. The
    caller has already set aside the modules of a pinned library."""
    if translated(module):
        return False
    dotted = ".".join(map(str, module))
    if module[0] != "Rind":
        observer = X86_OBSERVER if dotted == "Foundations.Isa.Observer" else ""
        return not (module_trust_tags(module, name, "definition", observer) or dotted in VENDORED_MACHINE or module[:2] == ("VerifiedGarbage", "Impl"))
    return not (
        states_by_name(module)
        or dotted in ABI_MODULES or dotted in VENDORED_UPSTREAM or hand_model(dotted) is not None
        or ungrounded_spec(module, name)
    )


def states_by_name(module: tuple) -> bool:
    """Whether `STATED_DEFINITIONS` lists the definitions that statements rest on
    in this module."""
    if module[0] != "Rind" or len(module) < 2 or translated(module):
        return False
    shared = module[1] not in TARGETS
    if not shared and len(module) > 3 and module[2] in ("Generated", "Release", "Abi"):
        return True
    return ".".join(map(str, module[1 if shared else 2:])) in STATED_MODULES["shared" if shared else "target"]


@functools.cache
def written_from_build(module: str) -> bool:
    """Whether one of `BUILD_WRITERS` writes this module, by its header."""
    folder, _, _ = module.removeprefix("Rind.").rpartition(".")
    path = ROOT / lean_path(module)
    if folder not in BUILD_WRITERS or not path.is_file():
        return False
    return path.read_text(encoding="utf-8").startswith(tuple(f"module\n-- Generated by {writer}" for writer in BUILD_WRITERS[folder]))


@functools.cache
def stated_definitions() -> dict[str, tuple[str, ...]]:
    """The names `STATED_DEFINITIONS` lists, by module."""
    lines = [line for line in STATED_DEFINITIONS.read_text(encoding="utf-8").splitlines() if not line.startswith("#")]
    if lines != sorted(set(lines)):
        raise ValueError(f"{STATED_DEFINITIONS.name}: sort the lines and remove duplicates")
    listed = {}
    for line in lines:
        module, colon, name = line.partition(":")
        if not (colon and name and states_by_name(tuple(module.split(".")))):
            raise ValueError(f"{STATED_DEFINITIONS.name}: {line!r} names no definition of a module it covers")
        if (name == "*") != written_from_build(module):
            raise ValueError(f"{STATED_DEFINITIONS.name}: {line!r}: `*` is for a module that one of BUILD_WRITERS writes, and the only name for one")
        listed.setdefault(module, []).append(name)
    return {module: tuple(names) for module, names in listed.items()}


@functools.cache
def stated_in(module: str) -> dict[str, str]:
    """What `STATED_DEFINITIONS` lists in `module`, as itself or as a copy, each
    with its line there."""
    listed = stated_definitions()
    chains = {(module,), *lineages(module, committed())}
    return {copied(name, chain): f"{chain[0]}:{name}" for chain in chains for name in listed.get(chain[0], ())}


# What Lean derives from a definition or type, which states nothing more.
_DERIVED = re.compile(r"(?:match|proof|eq)_\d+(?:_\d+)?|_.*|\d+|mk|rec|recOn|casesOn|brecOn|binductionOn|below|ibelow|noConfusion|noConfusionType|ctorIdx|toCtorIdx")


def declares(name: tuple) -> str:
    """The source declaration a definition comes from, by its dotted name."""
    parts = shown(name).split(".")
    while len(parts) > 1 and _DERIVED.fullmatch(parts[-1]):
        parts.pop()
    return ".".join(parts)


def unlisted(module: tuple, name: tuple) -> bool:
    """Whether a stated definition in a module that `STATED_DEFINITIONS` covers
    is neither there nor in another list here."""
    if not states_by_name(module) or listed_in(".".join(map(str, module))) and any(
        listing(kind, module, name) for kind in ("spec awaiting grounding", "computing hand model", "API policy")
    ):
        return False
    listed = stated_in(".".join(map(str, module)))
    return not ("*" in listed or shown(name) in listed or declares(name) in listed or models_by_hand(module, name))


def stated_lines(found, declared) -> tuple[set[str], set[str]]:
    """The lines `STATED_DEFINITIONS` lacks for the `found` definitions, each a
    module and name, and the lines that nothing `declared` matches. A copy's
    definition is listed once, as its source declares it, and a module that
    `written_from_build` covers once, as a whole."""
    names = {}
    for module, name in declared:
        names.setdefault(".".join(map(str, module)), set()).add(declares(name))
    lines = set()
    for module, name in found:
        if written_from_build(module):
            lines.add(f"{module}:*")
            continue
        sources = [f"{chain[0]}:{source}" for chain in lineages(module, committed())
                   for source in names.get(chain[0], ()) if copied(source, chain) == name]
        lines.add(min(sources, default=f"{module}:{name}"))
    used = {line for module, here in names.items() for name, line in stated_in(module).items()
            if name == "*" or name in here}
    return lines, {f"{module}:{name}" for module, here in stated_definitions().items() for name in here} - used


def module_trust_tags(module: tuple, name: tuple, kind: str, relpath: str) -> set[str]:
    """Trust-base footnote IDs triggered by a stated definition or axiom."""
    tags = set()
    dotted = ".".join(map(str, module))
    if module[0] == "ArmPilot":
        tags.add("sail")
    elif module[0] == "VerifiedGarbage" and len(module) >= 3 and module[1] == "TCB":
        if module[2] == "AArch64":
            tags.add("sail")
        elif module[2] == "X86_64":
            tags.add("cosim-isa")
    elif module[0] == "RindIsa" and len(module) >= 2:
        if module[1] in ("AArch64", "AArch64Proven") or (module[1] == "Proven" and len(module) >= 3 and module[2] == "AArch64"):
            tags.add("sail")
        elif module[1] in ("X86_64", "X86_64Proven") or (module[1] == "Proven" and len(module) >= 3 and module[2] == "X86_64"):
            tags.add("cosim-isa")
    elif module[0] in ("AvxIfma", "Cosim") or relpath == X86_OBSERVER:
        tags.add("cosim-isa")
    if dotted in ABI_MODULES or (len(module) >= 3 and module[0] == "Rind" and module[2] == "Abi"):
        tags.add("abi")
    if dotted in ("Rind.X86_64.SysV", "Rind.X86_64.AsmLayout"):
        tags.add("cosim-isa")
    if len(module) >= 4 and module[0] == "Rind" and module[2] == "Generated" and module[3].startswith("Vg"):
        if module[1] == "Aarch64":
            tags.add("sail")
        elif module[1] == "X86_64":
            tags.add("cosim-isa")
    if kind == "definition":
        # The vendored assembly's own specs, which nobody has audited either.
        if ungrounded_spec(module, name) or (module[0] in ("VerifiedGarbage", "RindIsa") and module[1:2] == ("Spec",)):
            tags.add("rind-spec")
        if computing_hand_model(module, name) or models_by_hand(module, name):
            tags.add("hand-model")
    return tags


def module_upstream(module: tuple) -> set[str]:
    """Upstream audited foundations referenced by a Lean module (beyond baseline
    Lean, Mathlib, Aeneas, and Charon)."""
    if not module:
        return set()
    top = module[0]
    if top == "Kraken":
        return {"Kraken"}
    if top == "ArmPilot":
        return {"Arm ASL via Sail"}
    if top != "Rind" or len(module) < 2:
        return set()
    second = module[1]
    if second == "SymCrypt":
        return {"SymCrypt"}
    if second == "AfpSec1":
        return {"Archive of Formal Proofs"}
    if second == "EverParseDer":
        return {"EverParse"}
    if second in ("Hacl", "Vale") or second.startswith("Hacl"):
        return {"HACL* and Vale"}
    if second.startswith("CryptolAes"):
        return {"aws-lc-verification"}
    if second.startswith("Hol"):
        return {"HOL Light"}
    if second.startswith("S2n"):
        return {"s2n-bignum"}
    if second == "Exec" and len(module) >= 3:
        leaf = module[2]
        if leaf in ("Keccak", "S2nSha256", "S2nSha512", "S2nChaCha20Poly1305"):
            return {"s2n-bignum"}
        if leaf == "Vale":
            return {"HACL* and Vale"}
    return set()
