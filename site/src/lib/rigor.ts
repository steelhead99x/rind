import type { Page } from "./pages";
import { builtBy, ref } from "./landing";
import { repoUrl } from "./repo";
import { warning } from "./replay";
import { audits, provenGlyph, replay } from "./verified";

const title = "Rigor";
const checks = `${repoUrl}/blob/main/docs/audit/overview.md#checks-and-their-limits`;

export const intro = [
	"**LLMs wrote Rind, and you should not blindly trust it.**",
	"An operation marked **✓** has an end-to-end Lean proof replayed through Lean’s kernel with zero `sorry` and zero open hypotheses. Every non-standard Lean axiom it reaches is allowlisted in `proofs/allowed-axioms.jsonl` and published verbatim on [the foundations page](/foundations) and each proof’s `/verified/<id>` page. Superscript footnotes (**¹–⁶**) flag any non-upstream trust-base dependency (Arm Sail ISA, cosimulated x86-64 ISA, ABI call axioms, Rind-authored specs, Rind/forked HOL Light proofs, or SIMD/Rust hand models).",
	"A **✓** leaves [constant time](/side-channels) and key wiping outside its scope. The [coverage page](/verified) shows constant time separately.",
	"Traditional testing, Wycheproof/ACVP vectors, differential oracles, and continuous fuzzing back the proofs up as defense in depth.",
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

// The audited foundations a ✓ may rest on, matching AUDITED_FOUNDATIONS in
// admin/lean_foundations.py, grouped by what they supply.
const foundations: Group[] = [
	{
		name: "Proof checkers",
		lead: "Check that every proof is valid.",
		tools: [
			{ name: "Lean", href: "https://lean-lang.org/", role: "the proof assistant whose kernel checks every Rind theorem, and whose compiler runs the certificate checks some proofs use" },
			{ name: "HOL Light", href: "https://github.com/jrh13/hol-light", role: "the checker behind imported s2n-bignum and mlkem-native proofs and Rind’s own HOL Light proofs" },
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
			{ name: "Kraken", href: "https://github.com/AeneasVerif/kraken", role: "audited x86-64 instruction semantics in Lean; Rind proves its x86-64 instruction models against Kraken where covered" },
			{ name: "Arm ASL via Sail", href: "https://github.com/rems-project/sail-arm", role: "Arm’s official architecture specification translated via Sail, backing Rind’s AArch64 `ArmPilot` slice (footnote ¹)" },
		],
	},
	{
		name: "Specifications",
		lead: "State what the code must compute.",
		tools: [
			{ name: "SymCrypt", href: "https://github.com/microsoft/SymCrypt", role: "Microsoft’s Lean specifications of SHA-3, SHAKE, ML-KEM, and the carry-less multiplication behind GHASH" },
			{ name: "Archive of Formal Proofs", href: "https://github.com/isabelle-prover/mirror-afp-devel/tree/0e7ecfb4006aeae4b694816c1d291a710c4367ab/thys", role: "its Crypto_Standards and Elliptic_Curves_Group_Law entries, at one commit, for SEC 1 and the P-384 and P-521 curves" },
			{ name: "EverParse", href: "https://github.com/project-everest/everparse/tree/de81a0f33893b61309ee78c583f47bf35b7648e8/src/ASN1", role: "Project Everest’s ASN.1/DER specification at one commit" },
			{ name: "Mathlib", href: "https://github.com/leanprover-community/mathlib4", role: "Lean’s library of mathematics, which the specifications build on" },
		],
	},
	{
		name: "Proven code",
		lead: "Routines that arrive with their own proofs, which Rind imports and binds to the bytes it ships.",
		tools: [
			{ name: "s2n-bignum", href: "https://github.com/awslabs/s2n-bignum", role: "AWS’s big-number, elliptic-curve, AES, ML-KEM and ML-DSA assembly, proven in HOL Light against its own x86-64 and Arm models" },
			{ name: "mlkem-native", href: "https://github.com/pq-code-package/mlkem-native", role: "ML-KEM assembly with HOL Light proofs" },
			{ name: "HACL* and Vale", href: "https://github.com/hacl-star/hacl-star", role: "Vale’s proven x86-64 AES-GCM assembly and HACL* specifications" },
			{ name: "fiat-crypto", href: "https://github.com/mit-plv/fiat-crypto", role: "field arithmetic for P-256, P-384 and P-521, generated together with its Coq proofs" },
			{ name: "aws-lc-verification", href: "https://github.com/awslabs/aws-lc-verification", role: "SAW and NSym proofs of aws-lc’s SHA-512 assembly on x86-64 and AArch64" },
		],
	},
];

// What the proofs assume beyond the upstream foundations above.
export const assumedTitle = "What is also assumed";
export const assumed = [
	"**Explicit axioms and trust-base footnotes (no manual review gate).** Rind does not require a human maintainer to review or sign every Lean declaration before shipping. Instead, CI replays every proof through Lean’s kernel, refuses `sorry`, `native_decide`, unpinned compiler overrides, unallowlisted axioms, and open hypotheses, and publishes every reached axiom verbatim alongside superscript footnotes (**¹–⁶**) on [the foundations page](/foundations).",
	"**Instruction models (footnotes ¹ and ²).** AArch64 assembly proofs run on Rind’s `ArmPilot` slice of Arm’s Sail model (footnote **¹**), and x86-64 assembly proofs not yet lifted to Kraken run on Rind’s cosimulated x86-64 model (footnote **²**). Both are cosimulated against real CPUs, Intel SDE, and QEMU.",
	"**Calls into proven assembly (footnote ³).** Closed per-family ABI axioms link Rust wrappers to Lean-verified assembly under System V AMD64 or AAPCS64, with `#check_spec_boundary` satisfiability witnesses, operand binding checks, and release-byte checks in CI.",
	"**Rind-authored specifications (footnote ⁴).** Where no audited upstream Lean spec exists yet, Rind transcribes the RFC, FIPS, or X.690 DER spec itself and tests it against Wycheproof, ACVP/CAVP, RFC vectors, and differential oracles. The specs that came with the vendored x86-64 assembly count here too: Rind maintains them, and nobody has audited them.",
	"**Rind and forked HOL Light proofs (footnote ⁵).** Rind-authored or modified HOL Light assembly proofs are replayed by `admin/prove hol-light` against emitted object bytes.",
	"**SIMD & Rust hand models (footnote ⁶).** Where Aeneas cannot yet translate Rust or SIMD intrinsics, small Lean models stand in. CI checks the Rust they quote is unchanged, and tests run most of them against the compiled Rust.",
	"**The toolchain** (compiler, assembler and linker) preserves the program. For proven assembly, Rind checks that the bytes it ships match the bytes proven. For compiled Rust, it checks drop glue and small constant-time leaves on release binaries and trusts `rustc`/LLVM for the rest.",
	"**Instruction timing** doesn’t depend on secret data. Constant-time proofs check secret-independent branches and memory addresses; Rind also scans builds for variable-time instructions and turns on Arm’s DIT mode. [More on side channels](/side-channels)",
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
		lead: "No branch, memory address or variable-time instruction may depend on a secret.",
		tools: [
			{ name: "Valgrind", href: "https://valgrind.org/", role: "fails any test whose branches or addresses depend on a marked secret (ctgrind)" },
			{ name: "BINSEC", href: "https://github.com/binsec/binsec", role: "explores each harness symbolically, for every secret value at once" },
			{ name: "Trace comparison", href: checks, role: "compares Intel SDE and QEMU traces for two secrets, for code Valgrind cannot run" },
			{ name: "Instruction scan", href: checks, role: "scans release builds for variable-time instructions" },
		],
	},
	{
		name: "Test vectors",
		lead: "Published known-answer tests, run on every CPU tier and the portable backend.",
		tools: [
			{ name: "Wycheproof", href: "https://github.com/C2SP/wycheproof", role: "edge cases and known attacks for most primitives" },
			{ name: "NIST ACVP and CAVP", href: "https://github.com/usnistgov/ACVP-Server", role: "the validation program’s sample sets" },
			{ name: "CCTV", href: "https://github.com/C2SP/CCTV", role: "community vectors, including ML-KEM’s accumulated tests" },
			{ name: "aws-lc and BoringSSL", href: `${repoUrl}/blob/main/thirdparty/vectors/README.md`, role: "their test files for the algorithms Rind supports" },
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
		],
	},
	{
		name: "Memory safety",
		lead: "Hostile keys, signatures and ciphertexts must return an error, never crash or read out of bounds.",
		tools: [
			{ name: "Miri", href: "https://github.com/rust-lang/miri", role: "finds undefined behavior in the portable backend, including on big-endian and 32-bit targets" },
			{ name: "AddressSanitizer", href: checks, role: "catches out-of-bounds and freed accesses in the native backends’ Rust" },
			{ name: "ThreadSanitizer", href: checks, role: "catches data races" },
			{ name: "Guard pages", href: checks, role: "fault any assembly access outside a caller’s buffer" },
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
			{ name: "cargo-vet", href: "https://github.com/mozilla/cargo-vet", role: "enforces that. LLMs wrote Rind’s own audits, and some core dependencies, such as getrandom and libc, are exempt" },
			{ name: "cargo-deny", href: "https://github.com/EmbarkStudios/cargo-deny", role: "checks licenses, security advisories, banned crates and sources" },
			{ name: "cargo-semver-checks", href: "https://github.com/obi1kenobi/cargo-semver-checks", role: "catches breaking API changes" },
		],
	},
];

export const parts: { id: string; name: string; lead: string; groups: Group[] }[] = [
	{
		id: "foundations",
		name: "Foundations",
		lead: "A plain **✓** proof rests solely on the audited upstream work below. Any **✓** proof that also uses a non-upstream ISA slice, ABI call axiom, Rind-authored spec, Rind HOL Light proof, or SIMD/Rust hand model carries explicit superscript footnotes (**¹–⁶**) linking to its verbatim axioms on [the foundations page](/foundations).",
		groups: foundations,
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

export const sources = `[Foundations & axioms](/foundations) · [TCB & Axiom Ledger](/rigor/ledger) · [Full trust base](${repoUrl}/blob/main/proofs/docs/trust-base.md#trust-base) · [Allowed axioms](${repoUrl}/blob/main/proofs/allowed-axioms.jsonl) · [Run the proofs](${repoUrl}/blob/main/proofs/README.md) · [Checks and their limits](${checks}) · [Security review](${ref("audit")}) · [Report a vulnerability](${ref("security")})`;

export const auditCount = audits.length;
// What those proofs are marked now, and why where their rechecks failed.
export const auditGlyph = provenGlyph();
export const banner = warning(replay);

const groupMarkdown = ({ name, lead, tools }: Group) =>
	`### ${name}\n\n${lead}\n\n${tools.map((t) => `- [${t.name}](${t.href}): ${t.role}`).join("\n")}`;

export const rigor: Page = {
	path: "/rigor",
	title,
	answers: "Which upstream foundations Rind’s proofs rest on, what else they assume (footnotes ¹–⁶), every test and analysis that backs them up, and what a ✓ means.",
	markdown: () =>
		[
			`# ${title}`,
			...(banner ? [banner] : []),
			...intro,
			...parts.flatMap((part) => [
				`## ${part.name}`,
				part.lead,
				...part.groups.map(groupMarkdown),
				...(part.id === "foundations" ? [`### ${assumedTitle}`, assumed.map((a) => `- ${a}`).join("\n")] : []),
				...(part.id === "foundations" && auditCount > 0 ? [`### Per-proof axioms\n\nBrowse all ${auditCount} published ${auditGlyph} proofs on [Coverage](/verified) or inspect the deduplicated axiom list on [Foundations & Axioms](/foundations).`] : []),
			]),
			`## ${certificationTitle}`,
			certification,
			sources,
			"",
		].join("\n\n"),
};
