import type { Page } from "./pages";
import { report } from "./benchmarks";
import { builtBy, ref } from "./landing";
import { repoUrl } from "./repo";

const title = "Rigor";
const testing = (anchor: string) => `${repoUrl}/blob/main/TESTING.md#${anchor}`;

export const intro = [
	"**LLMs wrote Rind, and you should not blindly trust it.**",
	"An operation marked **✓** is proven on audited work, publicly maintained with named human reviewers, and is correct provided that work and what’s [also assumed](#foundations) are. Most operations aren’t there yet: the [coverage page](/verified) shows what each one still lacks.",
	"Traditional testing backs the proofs up as defense in depth.",
];

export interface Tool {
	name: string;
	href: string;
	role: string;
}

export interface Group {
	name: string;
	lead: string;
	tools: Tool[];
}

// The audited foundations a ✓ may rest on, matching AGENTS.md and
// benchmarks/verified.toml, grouped by what they supply.
const foundations: Group[] = [
	{
		name: "Proof checkers",
		lead: "Check that every proof is valid.",
		tools: [
			{ name: "Lean", href: "https://lean-lang.org/", role: "the proof assistant whose kernel checks every Rind theorem, and whose compiler runs the certificate checks some proofs use" },
			{ name: "HOL Light", href: "https://github.com/jrh13/hol-light", role: "the checker behind the imported s2n-bignum and mlkem-native proofs" },
		],
	},
	{
		name: "Rust translation",
		lead: "Turn Rind’s Rust into Lean mechanically, so proofs reason about the code itself.",
		tools: [
			{ name: "Charon", href: "https://github.com/AeneasVerif/charon", role: "extracts the Rust compiler’s intermediate representation" },
			{ name: "Aeneas", href: "https://github.com/AeneasVerif/aeneas", role: "translates it into Lean functions, with every possible panic as an explicit failure" },
		],
	},
	{
		name: "Instruction semantics",
		lead: "Define what each CPU instruction does, so a proof about assembly holds on real hardware.",
		tools: [
			{ name: "Arm ASL via Sail", href: "https://github.com/rems-project/sail-arm", role: "Arm’s own machine-readable architecture specification. Rind proves its AArch64 models against it, though not every instruction yet" },
			{ name: "Kraken", href: "https://github.com/AeneasVerif/kraken", role: "x86-64 instruction semantics in Lean. Rind proves its x86-64 models against them, though not every instruction yet" },
		],
	},
	{
		name: "Specifications",
		lead: "State what the code must compute.",
		tools: [
			{ name: "SymCrypt", href: "https://github.com/microsoft/SymCrypt", role: "Microsoft’s Lean specifications of SHA-3, SHAKE, ML-KEM, and the carry-less multiplication behind GHASH" },
			{ name: "Mathlib", href: "https://github.com/leanprover-community/mathlib4", role: "Lean’s library of mathematics, which the specifications build on" },
		],
	},
	{
		name: "Proven code",
		lead: "Routines that arrive with their own proofs, which Rind imports and binds to the bytes it ships.",
		tools: [
			{ name: "s2n-bignum", href: "https://github.com/awslabs/s2n-bignum", role: "AWS’s big-number, elliptic-curve, AES, ML-KEM and ML-DSA assembly, proven in HOL Light against its own x86-64 and Arm models" },
			{ name: "mlkem-native", href: "https://github.com/pq-code-package/mlkem-native", role: "ML-KEM assembly with HOL Light proofs" },
			{ name: "HACL* and Vale", href: "https://github.com/hacl-star/hacl-star", role: "Vale’s proven x86-64 AES-GCM assembly" },
			{ name: "fiat-crypto", href: "https://github.com/mit-plv/fiat-crypto", role: "field arithmetic for P-256, P-384 and P-521, generated together with its Coq proofs" },
			{ name: "aws-lc-verification", href: "https://github.com/awslabs/aws-lc-verification", role: "SAW and NSym proofs of aws-lc’s SHA-512 assembly on x86-64 and AArch64" },
		],
	},
];

// Checks that a ✓ does not rest on or wait for.
const rechecks: Group[] = [
	{
		name: "Lean kernels",
		lead: "Written separately, so a bug in Lean’s own kernel is less likely to hide a false proof.",
		tools: [
			{ name: "nanoda", href: "https://github.com/kixel-ai/nanoda", role: "an independently written Lean kernel, with Rind’s fixes, scheduled weekly to recheck Rind’s proofs, except some about assembly" },
			{ name: "con-leche", href: "https://github.com/leanprover/con-leche", role: "a third Lean checker, scheduled with nanoda for batches of proofs that use only Lean’s standard axioms" },
		],
	},
];

// The ✓s from before the maintainer had to sign what each rests on.
const awaiting = report.verified.filter((v) => v.awaiting_review).length;

// What the proofs assume beyond the foundations above.
export const assumedTitle = "Also assumed";
export const assumed = [
	`**Rind’s own Lean** that a ✓ rests on, as the next items describe, is right. A new ✓ needs the maintainer’s signature on all of it, pinned to a hash that any change voids. ${awaiting > 0 ? `The ${awaiting} proofs marked ✓ before that rule still await theirs. ` : ""}[What is signed](${repoUrl}/blob/main/proofs/ledger/reviews.md)`,
	"**Transliterated specifications** say what the audited originals they copy say, such as Vale’s AES or s2n-bignum’s ML-KEM arithmetic. A specification Rind wrote from a standard counts only once proven equal to an audited one; until then a proof stated in it is a **?**, however many published vectors it passes.",
	"**The toolchain** (compiler, assembler and linker) preserves the program. For proven assembly, Rind checks that the bytes it ships match the bytes proven. For compiled Rust, it checks only two small constant-time functions and the code that wipes keys, and trusts the compiler for the rest.",
	"**Imported theorems** are restated correctly. LLM-written, unaudited scripts turn many HOL Light theorems into the Lean axioms Rind’s proofs use.",
	"**Dispatch shims**, where Aeneas can’t translate how Rust picks a routine, are small Lean stand-ins quoted from the Rust and checked against it.",
	"**Calls into proven assembly** are made correctly. An imported proof holds only if its routine gets the right arguments, enough stack space, and buffers that don’t overlap; Rind’s Rust is trusted to provide them.",
	"**Instruction timing** doesn’t depend on the data. The constant-time proofs show that branches and memory addresses never depend on secrets, but not how long each instruction takes, and Rind’s own rules for what leaks are unaudited. Rind scans its builds for instructions known to vary, such as division, and turns on Arm’s data-independent timing mode. [More on side channels](/side-channels)",
];

// Checks that back the proofs up, and cover what they don't yet.
const defense: Group[] = [
	{
		name: "Instruction model tests",
		lead: "Every instruction model runs against real CPUs, and against emulators where a host lacks an instruction.",
		tools: [
			{ name: "Intel SDE", href: "https://www.intel.com/content/www/us/en/developer/articles/tool/software-development-emulator.html", role: "runs x86-64 extensions our machines lack" },
			{ name: "QEMU", href: "https://www.qemu.org/", role: "runs the other architectures" },
		],
	},
	{
		name: "Constant time",
		lead: "No branch, memory address or variable-time instruction may depend on a secret, except Argon2id's data-dependent addressing, which RFC 9106 specifies.",
		tools: [
			{ name: "Valgrind", href: "https://valgrind.org/", role: "fails any test whose branches or addresses depend on a marked secret (ctgrind)" },
			{ name: "BINSEC", href: "https://github.com/binsec/binsec", role: "explores each harness symbolically, for every secret value at once" },
			{ name: "Trace comparison", href: testing("testing"), role: "compares Intel SDE and QEMU traces for two secrets, for code Valgrind cannot run" },
			{ name: "Instruction scan", href: testing("testing"), role: "scans release builds for variable-time instructions" },
		],
	},
	{
		name: "Test vectors",
		lead: "Published known-answer tests, run on every CPU tier and the portable backend.",
		tools: [
			{ name: "Wycheproof", href: "https://github.com/C2SP/wycheproof", role: "edge cases and known attacks for most primitives" },
			{ name: "NIST ACVP and CAVP", href: "https://github.com/usnistgov/ACVP-Server", role: "the validation program’s sample sets" },
			{ name: "CCTV", href: "https://github.com/C2SP/CCTV", role: "community vectors, including ML-KEM’s accumulated tests" },
			{ name: "aws-lc and BoringSSL", href: testing("vector-suites"), role: "their test files for the algorithms Rind supports" },
		],
	},
	{
		name: "Differential testing",
		lead: "Every primitive is compared with aws-lc-rs where it has the algorithm, and with an implementation that shares no code with Rind’s path.",
		tools: [
			{ name: "aws-lc-rs", href: "https://github.com/aws/aws-lc-rs", role: "decides what to accept and reject" },
			{ name: "RustCrypto", href: "https://github.com/RustCrypto", role: "independent oracles for most primitives" },
			{ name: "libcrux", href: "https://github.com/cryspen/libcrux", role: "independent oracles for X25519, Ed25519 and P-256" },
			{ name: "cargo-fuzz", href: "https://github.com/rust-fuzz/cargo-fuzz", role: "fuzzes each comparison weekly, then replays the corpus on every CPU tier" },
			{ name: "Lean spec fuzzing", href: testing("lean-spec-fuzzing"), role: "fuzzes Rind against the executable Lean specifications" },
		],
	},
	{
		name: "Memory safety",
		lead: "Hostile keys, signatures and ciphertexts must return an error, never crash or read out of bounds.",
		tools: [
			{ name: "Miri", href: "https://github.com/rust-lang/miri", role: "finds undefined behavior in the portable backend, including on big-endian and 32-bit targets" },
			{ name: "AddressSanitizer", href: testing("sanitizers"), role: "catches out-of-bounds and freed accesses in the native backends’ Rust" },
			{ name: "ThreadSanitizer", href: testing("sanitizers"), role: "catches data races" },
			{ name: "Guard pages", href: testing("testing"), role: "fault any assembly access outside a caller’s buffer" },
			{ name: "Clippy", href: "https://github.com/rust-lang/rust-clippy", role: "panic lints reject unchecked indexing, unwraps and explicit panics" },
		],
	},
	{
		name: "Zeroing",
		lead: "Keys are wiped when dropped.",
		tools: [
			{ name: "Zeroing tests", href: `${repoUrl}/blob/main/rind-tests/tests/zeroing.rs`, role: "fail on any byte a dropped key leaves nonzero" },
			{ name: "Heap scratch tests", href: `${repoUrl}/blob/main/rind-tests/tests/heap_scratch.rs`, role: "fail on freed memory that varies with the private key" },
		],
	},
	{
		name: "Supply chain",
		lead: "The rind crate’s dependencies each need an audit, a trusted publisher or a recorded exemption. The adapters’ don’t.",
		tools: [
			{ name: "cargo-vet", href: "https://github.com/mozilla/cargo-vet", role: "enforces that. LLMs wrote Rind’s own audits, and some core dependencies, such as curve25519-dalek and getrandom, are exempt" },
			{ name: "cargo-deny", href: "https://github.com/EmbarkStudios/cargo-deny", role: "checks licenses, security advisories, banned crates and sources" },
			{ name: "cargo-semver-checks", href: "https://github.com/obi1kenobi/cargo-semver-checks", role: "catches breaking API changes" },
		],
	},
];

export const parts: { id: string; name: string; lead: string; groups: Group[] }[] = [
	{
		id: "foundations",
		name: "Foundations",
		lead: "A **✓** proof on the [coverage page](/verified) rests only on the audited work below, publicly maintained with named human reviewers, and on what’s also assumed. A **?** proof also rests on something unaudited, such as an LLM-written model, axiom or specification.",
		groups: foundations,
	},
	{
		id: "independent-rechecks",
		name: "Independent rechecks",
		lead: "Other programs check the proofs again. No **✓** rests on them.",
		groups: rechecks,
	},
	{
		id: "defense-in-depth",
		name: "Defense in depth",
		lead: "Testing and analysis that back the proofs up, and cover what they don’t yet.",
		groups: defense,
	},
];

export const certificationTitle = "Not FIPS 140-3 certified";
export const certification = `Rind has no FIPS 140-3 validation and has had no independent security audit. Validation is expensive. If your organization needs it, [please sponsor it](${builtBy.href}).`;

export const sources = `[Full trust base](${repoUrl}/blob/main/proofs/docs/trust-base.md#trust-base) · [Reviewed axioms](${repoUrl}/blob/main/proofs/allowed-axioms.jsonl) · [Run the proofs](${repoUrl}/blob/main/proofs/README.md) · [How each primitive is tested](${testing("primitives")}) · [Security review](${ref("audit")}) · [Report a vulnerability](${ref("security")})`;

const groupMarkdown = ({ name, lead, tools }: Group) =>
	`### ${name}\n\n${lead}\n\n${tools.map((t) => `- [${t.name}](${t.href}): ${t.role}`).join("\n")}`;

export const rigor: Page = {
	path: "/rigor",
	title,
	answers: "Which audited foundations Rind’s proofs rest on and what each supplies, what else they assume, what rechecks them, every test and analysis that backs them up, and what a ✓ means.",
	markdown: () =>
		[
			`# ${title}`,
			...intro,
			...parts.flatMap((part) => [
				`## ${part.name}`,
				part.lead,
				...part.groups.map(groupMarkdown),
				...(part.id === "foundations" ? [`### ${assumedTitle}`, assumed.map((a) => `- ${a}`).join("\n")] : []),
			]),
			`## ${certificationTitle}`,
			certification,
			sources,
		].join("\n\n") + "\n",
};
