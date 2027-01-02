// The benchmarks page's data: `admin/bench-report render --site` prints the
// report, which decides what counts as the fastest, a proof, or a gap, so the
// page only lays it out.
import { execFileSync } from "node:child_process";
import path from "node:path";
import type { ConstantTime } from "./constant-time";
import { link } from "./markdown";
import type { Page } from "./pages";
import { type Replay, staleRun, warning } from "./replay";
import { read, repoUrl, root } from "./repo";

// A proof's index in `verified`; the same for a proof limited to an OS other
// than the host's; or why there is none.
export type VerifiedCell = number | { other_os: number } | "unproven" | "untimed" | "refused";

// A proof's mark: ✓ whole code proven, ? proven on unaudited foundations, ◐ part proven.
export type Status = "full" | "assumed" | "partial";

// A time as the report writes it, its speed bin, and its time over the fastest's.
export type Cell = [time: string, bin: number, ratio: number] | null;

interface Times {
	// The libraries timed, in the order of each row's cells.
	libraries: string[];
	times: Record<string, Cell[]>;
	// The library that counts as the fastest, where another library times the row too.
	fastest: Record<string, string>;
	// The index into `gaps` of the decision on rind's gap, by row.
	gaps: Record<string, number>;
}

export interface Host extends Times {
	name: string;
	cpu: string;
	arch: string;
	logical_cpus: number;
	os: string;
	rustc: string;
	date: string;
	commit: string;
	noisy: boolean;
	note: string | null;
	scaling: string | null;
	// The CPU features a library requires that this host lacks, by library.
	refused: Record<string, string[]>;
	// The index into `verified` of each proof, by row and library.
	proofs: Record<string, Record<string, number>>;
	// The host's OS, as a proof's `os` names it.
	os_kind: "linux" | "macos";
	// What each library's code shows for every operation here, timed or not, for the verified page.
	grid: Record<string, Record<string, VerifiedCell>>;
	// The index in `constant_time.entries` of what checks rind's code, by each
	// operation it runs here, or null where nothing does.
	constant_time: Record<string, number | null>;
	build?: Build | { reason: string };
}

interface BuildRow {
	name: string;
	library: string;
	stripped_mb: number;
	tools: string[];
	crates: number;
}

interface TimedBuildRow extends BuildRow {
	seconds: number;
	low: number;
	high: number;
	cpu_seconds: number;
}

// A shared host times no builds, since other work would set their times.
export type Build = { date: string; commit: string; target: string; rustc: string; cc: string } & (
	| { mode: "dedicated"; jobs: string; builds: TimedBuildRow[] }
	| { mode: "shared"; builds: BuildRow[] }
);

// A host's build cost as a table, which the page and its Markdown twin both show.
export function buildTable(build: Build): { head: string[]; rows: { library: string; cells: string[] }[] } {
	const row = (b: BuildRow, times: string[]) => ({
		library: b.library,
		cells: [b.name, ...times, b.stripped_mb.toFixed(2), b.tools.join(", ") || "none", `${b.crates}`],
	});
	const tail = ["Stripped MB", "Tools needed", "Crates"];
	return build.mode === "dedicated"
		? {
				head: ["Build", "Wall s (range)", "CPU s", ...tail],
				rows: build.builds.map((b) =>
					row(b, [`${b.seconds.toFixed(1)} (${b.low.toFixed(1)} to ${b.high.toFixed(1)})`, `${b.cpu_seconds}`]),
				),
			}
		: { head: ["Build", ...tail], rows: build.builds.map((b) => row(b, [])) };
}

// The toolchain a host built with, and whether it timed the builds.
export const buildHow = (build: Build) =>
	build.mode === "dedicated"
		? `with ${build.rustc}, ${build.cc}, and ${build.jobs} jobs`
		: `with ${build.rustc} and ${build.cc}, on a shared host, so untimed`;

// A host's build cost section in the Markdown twin.
export function buildMarkdown(h: Host): string {
	const build = h.build;
	const heading = `#### Build cost on \`${h.name}\``;
	if (build === undefined) return `${heading}\n\nNot measured.`;
	if ("reason" in build) return `${heading}\n\nNot measured: ${build.reason}`;
	const t = buildTable(build);
	const commit = link(build.commit.slice(0, 8), commitUrl(build.commit));
	return [
		heading,
		`Measured ${build.date} at ${commit} for \`${build.target}\`, ${buildHow(build)}.`,
		table(t.head, t.rows.map((r) => r.cells)),
	].join("\n\n");
}

export interface Tier extends Times {
	// The column's name, which names the AES-GCM path the runner drew.
	name: string;
	// The tier's name, as benchmarks/gaps.toml names it.
	tier: string;
	cpu: string;
	// The libraries its fastest is drawn from, which it may not have timed.
	rivals: string[];
}

export interface Gap {
	// A host's row, with its label, or a weekly benchmark ID, with none.
	operations: { id: string; label: string | null }[];
	// `view` names the host or tier whose table shows the place, or null for one the page has no table for, such as a hybrid host's E-cores.
	on: { name: string; host: boolean; view: string | null }[];
	low: number;
	high: number;
	fastest: string[];
	quest: { path: string; title: string } | null;
	// Markdown.
	reason: string | null;
}

export interface TrustFootnote {
	id: string;
	symbol: string;
	short: string;
	title: string;
	description: string;
}

// A repository file behind a footnote, and the declarations of it that the
// footnote is about, or none where it is about the whole file.
export interface FootnoteSource {
	label: string;
	href: string;
	names: string[];
}

// A footnote with what triggered it: in one proof, or in every ✓ proof.
export interface SourcedFootnote extends TrustFootnote {
	sources: FootnoteSource[];
}

export interface CatalogFootnote extends SourcedFootnote {
	count: number;
}

export interface AxiomCategory {
	id: string;
	title: string;
	upstream: boolean;
	description: string;
}

export interface AuditAxiom {
	key: string;
	module: string;
	declaration: string;
	category: string;
	upstream_cat: boolean;
	file: string;
	href: string;
	line: number;
	lines: number;
	source: string;
	upstream?: string;
}

export interface CatalogAxiom extends AuditAxiom {
	audits: { slug: string; title: string }[];
}

export interface LedgerAxiomFile {
	file: string;
	href: string;
	axioms: number;
	declarations?: string[];
}

export interface LedgerAxiomGroup {
	id: string;
	title: string;
	arch: string;
	foundation: "unaudited" | "mixed" | "audited";
	axioms: number;
	files: number;
	summary: string;
	items: LedgerAxiomFile[];
}

export interface LedgerAxiomSection {
	id: "unaudited" | "mixed" | "audited";
	title: string;
	lead: string;
	axioms: number;
	files: number;
	groups: LedgerAxiomGroup[];
}

export interface RindSpec {
	module: string;
	href: string;
	standard: string;
	definitions: string[] | null;
}

export interface HandModel {
	label: string;
	href: string;
	kind: "declaration" | "file";
	summary: string;
}

export interface FoundationCatalog {
	footnotes: CatalogFootnote[];
	axiom_categories: AxiomCategory[];
	checkmark_axioms: CatalogAxiom[];
	checkmark_axiom_loc: number;
	custom_axiom_count: number;
	upstream_axiom_count: number;
	axiom_sections: LedgerAxiomSection[];
	rind_specs: RindSpec[];
	hand_models: HandModel[];
}

export interface AuditTheorem {
	name: string;
	module: string;
	statement: string;
	source: string;
	template: boolean;
	link: string;
}

export interface Audit {
	index: number;
	slug: string;
	title: string;
	scope: string;
	claim: string;
	theorems: AuditTheorem[];
	axioms: AuditAxiom[];
	axiom_count: number;
	custom_axiom_count: number;
	axiom_loc: number;
	footnotes: SourcedFootnote[];
	upstream: { name: string; owner: string; pin: string; revision: string; link: string }[];
	replay: { commit: string; date: string; url: string } | null;
	hol_light: "used" | "not used";
}

export interface Report {
	schema: 1;
	slower: number;
	// What each mark means, which docs/benchmarks.md and the verified page both state.
	rule: string;
	// Each mark's glyph and meaning, strongest first.
	marks: Record<Status, { glyph: string; meaning: string }>;
	// Mechanically derived trust-base footnotes shown beside ✓ marks.
	footnotes: TrustFootnote[];
	bins: { to: number | null; label: string; color: string }[];
	// rind's times that are the fastest or within 10%, and of how many.
	standing: [number, number];
	libraries: { id: string; name: string }[];
	// Each family is one expandable row in the comparison.
	sections: { name: string; operations: { id: string; label: string; family: string; primitive: boolean }[] }[];
	hosts: Host[];
	unmeasured: string[];
	tiers: {
		// The libraries any tier's fastest is drawn from.
		rivals: string[];
		features: string;
		run: number;
		url: string;
		date: string;
		commit: string;
		columns: Tier[];
		groups: { name: string; benchmarks: string[] }[];
	} | null;
	gaps: Gap[];
	foundation_catalog: FoundationCatalog;
	audits: Audit[];
	verified: {
		library: string;
		id?: string;
		operations: string[];
		platform: string;
		os?: "linux" | "macos";
		status: Status;
		// Why the entry falls short of a ✓, for every status but full.
		note?: string;
		proof: string;
		link: string;
		// The module `link`'s proof is copied to for this target.
		copy?: string | string[];
		// Trust-base footnote IDs (¹–⁶) attached to this proof.
		footnotes?: string[];
		// Count of reached non-standard Lean axioms.
		axiom_count?: number;
	}[];
	constant_time: ConstantTime;
	replay: Replay | null;
}

// Rendered here rather than committed, where any two branches that change it would conflict.
// The deploy names a file of admin/replay_status.py's output in RIND_REPLAY.
const replayFile = process.env.RIND_REPLAY;
export const report = JSON.parse(
	execFileSync("python3", ["admin/bench-report", "render", "--site", ...(replayFile ? ["--replay", path.resolve(replayFile)] : [])], {
		cwd: root,
		encoding: "utf8",
		maxBuffer: Number.POSITIVE_INFINITY,
	}),
) as Report;
if (report.schema !== 1) throw new Error(`the benchmark report has schema ${report.schema}; the page reads 1`);
if (report.tiers === null) throw new Error("the benchmark report has no CPU tiers");
export const tiers = report.tiers;

const names = new Map(report.libraries.map((l) => [l.id, l.name]));
export const libraryName = (id: string) => names.get(id) ?? id;

// Every library some host or tier times, in the report's order.
export const libraries = report.libraries.filter((l) =>
	[...report.hosts, ...tiers.columns].some((t) => t.libraries.includes(l.id)),
);

// A CPU a visitor picks: every host at once, one host, or one weekly tier.
export type Cpu = { id: string; label: string; detail: string; aliases?: string[] } & (
	| { kind: "all" }
	| { kind: "host"; host: Host }
	| { kind: "tier"; tier: Tier }
);

// A CPU model as people say it: "Intel(R) Core(TM) i7-8700 CPU @ 3.20GHz" is
// "Core i7-8700", as the launch post's charts say it.
export const cpuName = (model: string) =>
	model
		.replace(/\((R|TM)\)/g, "")
		.replace(/^(Intel|AMD)\s+/, "")
		.replace(/\s+(CPU @.*|\d+-Core Processor)$/, "")
		.replace(/\s+/g, " ")
		.trim();

const slug = (name: string) =>
	name
		.toLowerCase()
		.replace(/[^a-z0-9]+/g, "-")
		.replace(/^-|-$/g, "");

export const all: Cpu = { id: "all", label: "Every host", detail: "one square per host", kind: "all" };
export const cpus: Cpu[] = [
	all,
	...report.hosts.map((host): Cpu => ({ id: host.name, label: host.name, detail: cpuName(host.cpu), kind: "host", host })),
	...tiers.columns.map((tier): Cpu => ({
		// Keyed by the tier, not its label, which names the AES-GCM tier the
		// runner drew; the aliases are the label-keyed ids links may still hold.
		id: `ci-${slug(tier.tier)}`,
		aliases: tier.tier === "x86_64" ? ["ci-x86-64-avx-512", "ci-x86-64-vaes-avx2"] : [],
		label: tier.name,
		detail: cpuName(tier.cpu),
		kind: "tier",
		tier,
	})),
];
if (new Set(cpus.map((c) => c.id)).size !== cpus.length) throw new Error("two CPUs on the benchmarks page share an id");

// The CPU a gap's place names, if the page shows it.
export const placeCpu = (place: Gap["on"][number]) =>
	cpus.find((c) => (place.host ? c.kind === "host" && c.host.name === place.view : c.kind === "tier" && c.tier.tier === place.view));

export const commitUrl = (sha: string) => `${repoUrl}/commit/${sha}`;
export const questUrl = (path: string) => `${repoUrl}/blob/main${path}`;
export const ratio = (r: number) => `${r.toFixed(2)}×`;

// A proof's mark, by its index in `verified`.
// The mark of a Rind proof with no open hypothesis: a ✓, until its scheduled rechecks fail.
export const provenGlyph = (replay = report.replay): string => report.marks[replay?.state === "demoted" ? "assumed" : "full"].glyph;
export const proofMark = (proof: number) => report.marks[report.verified[proof].status];

const footnoteById = new Map(report.footnotes.map((f, i) => [f.id, { ...f, order: i }]));

// Superscript footnote symbols (¹–⁶) for a set of footnote IDs, in canonical order.
export function footnoteSymbols(ids: readonly string[] | undefined): string {
	if (!ids?.length) return "";
	return [...new Set(ids)]
		.map((id) => footnoteById.get(id))
		.filter((f): f is TrustFootnote & { order: number } => f !== undefined)
		.sort((a, b) => a.order - b.order)
		.map((f) => f.symbol)
		.join("");
}

// A proof's glyph plus any trust-base superscript footnotes for ✓ entries.
export function proofGlyph(proof: number): string {
	const v = report.verified[proof];
	const glyph = report.marks[v.status].glyph;
	return v.status === "full" ? glyph + footnoteSymbols(v.footnotes) : glyph;
}

export function proofFootnoteSummary(proof: number): string {
	const v = report.verified[proof];
	if (v.status !== "full" || !v.footnotes?.length) return "";
	const parts = v.footnotes
		.map((id) => footnoteById.get(id))
		.filter((f): f is TrustFootnote & { order: number } => f !== undefined)
		.sort((a, b) => a.order - b.order)
		.map((f) => `${f.symbol} ${f.short}`);
	return parts.length ? ` (${parts.join(", ")})` : "";
}

export function staleProof(index: number | undefined, replay = report.replay) {
	const p = index === undefined ? undefined : report.verified[index];
	return p?.library === "rind" && p.status === "full" ? staleRun(replay) : undefined;
}

export function fullReplay(index: number | undefined, replay = report.replay) {
	const p = index === undefined ? undefined : report.verified[index];
	return p?.library === "rind" && p.status === "full" && replay?.state !== "demoted" ? replay?.full ?? undefined : undefined;
}

// The coverage page lists only Rind's proofs, numbered in `verified`'s order.
const rindNumbers = new Map(
	report.verified.flatMap((v, i) => (v.library === "rind" ? [i] : [])).map((index, n) => [index, n + 1]),
);

// A Rind proof's number on the coverage page, by its index in `verified`.
export function proofNumber(index: number): number {
	const n = rindNumbers.get(index);
	if (n === undefined) throw new Error(`proof ${index} is not Rind's`);
	return n;
}

// The anchor of a Rind proof on the coverage page, by its index in `verified`.
export const proofId = (index: number) => {
	const p = report.verified[index];
	if (p?.library !== "rind" || !p.id) throw new Error(`proof ${index} has no stable Rind id`);
	return p.id;
};

const auditByIndex = new Map(report.audits.map((audit) => [audit.index, audit]));

export const auditFor = (index: number) => auditByIndex.get(index);

// A replay can temporarily demote a mark while its audit remains published.
export function proofHref(index: number, coverage = "/verified", from: Pick<Report, "verified" | "audits"> = report) {
	const proof = from.verified[index];
	if (proof.library !== "rind") return proof.link;
	const audit = from === report ? auditFor(index) : from.audits.find((a) => a.index === index);
	return audit ? `/verified/${audit.slug}` : `${coverage}#${proof.id}`;
}

// What each library's cell in a row says beyond its time: whether it counts
// as the fastest, its proof, and rind's gap.
export function marks(t: Times & { proofs?: Host["proofs"] }, row: string, lib: string) {
	return {
		fastest: t.fastest[row] === lib,
		proof: t.proofs?.[row]?.[lib],
		gap: lib === "rind" ? t.gaps[row] : undefined,
	};
}

// What a host's rows leave out: operations it didn't time, and libraries it
// couldn't run.
export function untimed(host: Host): string[] {
	return report.sections.flatMap((s) => s.operations.filter((o) => !(o.id in host.times)).map((o) => o.label));
}

// The public libraries ranked on weekly CPU tiers.
const tierLibraries = tiers.rivals.map(libraryName);
const tierNames = `${tierLibraries.slice(0, -1).join(", ")}, and ${tierLibraries.at(-1)}`;

const tierIntro = read("benchmarks/tiers-intro.md").trim();
if (!tierIntro) throw new Error("Missing CPU tiers introduction");
export const tierMarkdown = `${tierIntro}\n\n${tiers.features}\n\nEach tier's table gives every benchmark it runs, each time with its time over the fastest of ${tierNames}. Ring sits out tiers that deny a CPU feature. BoringSSL runs only on native x86_64 and aarch64.`;

export const reportUrl = `${repoUrl}/blob/main/docs/benchmarks.md`;

// --- The Markdown twin -------------------------------------------------------

// A table cell's Markdown with each pipe it hasn't escaped escaped, so the cell holds it.
export const escapeCell = (c: string) =>
	c.replace(/(\\*)\|/g, (_, slashes: string) => (slashes.length % 2 ? `${slashes}|` : `${slashes}\\|`));
const row = (cells: string[]) => `| ${cells.map(escapeCell).join(" | ")} |`;
const table = (head: string[], rows: string[][]) =>
	[row(head), `|${"---|".repeat(head.length)}`, ...rows.map(row)].join("\n");

function cellText(t: Times & { proofs?: Host["proofs"] }, r: string, lib: string, cell: Cell): string {
	if (cell === null) return "-";
	const m = marks(t, r, lib);
	const parts = [m.fastest ? `**${cell[0]}**` : cell[0]];
	if (!m.fastest && t.fastest[r]) parts.push(`(${ratio(cell[2])})`);
	if (m.proof !== undefined) parts.push(link(proofGlyph(m.proof), proofHref(m.proof)));
	const stale = staleProof(m.proof);
	if (stale) parts.push(link("stale", stale.url));
	const full = fullReplay(m.proof);
	if (full) parts.push(link(full.commit.slice(0, 9), commitUrl(full.commit)));
	if (m.gap !== undefined) parts.push(`gap ${m.gap + 1}`);
	return parts.join(" ");
}

function timesTable(t: Times & { proofs?: Host["proofs"] }, rows: { id: string; label: string }[]): string {
	return table(
		["Operation", ...t.libraries.map(libraryName)],
		rows
			.filter((r) => r.id in t.times)
			.map((r) => [r.label, ...t.times[r.id].map((c, i) => cellText(t, r.id, t.libraries[i], c))]),
	);
}

export const hostMeasured = (h: Host) =>
	`${h.date} at ${link(h.commit.slice(0, 8), commitUrl(h.commit))}${h.noisy ? ", noisy" : ""}`;

export function decision(g: Gap): string {
	return g.quest ? link(g.quest.title, questUrl(g.quest.path)) : (g.reason ?? "");
}

export const gapOperations = (g: Gap) => g.operations.map((o) => o.label ?? `\`${o.id}\``).join(", ");
export const gapPlaces = (g: Gap) => g.on.map((p) => (p.host ? `\`${p.name}\`` : `${p.name} tier`)).join(", ");
export const gapRatio = (g: Gap) =>
	`${ratio(g.low)}${g.high - g.low >= 0.005 ? ` to ${ratio(g.high)}` : ""} (${g.fastest.join(", ")})`;

export const title = "Benchmarks";
export const lead = `Compare native implementations on ${report.hosts.length} benchmark machines and ${tiers.columns.length} CPU configurations on CI runners. Libraries tested with rustls come first, ordered by TLS coverage and then speed. Pick a CPU for individual times. Bold marks the fastest result.`;

function markdown(): string {
	const hosts = report.hosts.flatMap((h) => [
		`### \`${h.name}\`: ${h.cpu}`,
		`Measured ${hostMeasured(h)}, on ${h.os} with ${h.rustc}.`,
		...(h.note ? [h.note] : []),
		...(untimed(h).length ? [`Not timed on \`${h.name}\`: ${untimed(h).join(", ")}.`] : []),
		...(h.scaling ? [h.scaling] : []),
		...Object.entries(h.refused).map(
			([lib, features]) =>
				`${libraryName(lib)} isn't timed on \`${h.name}\`: it requires ${features.join(", ")}, which this CPU lacks.`,
		),
		timesTable(
			h,
			report.sections.flatMap((s) => s.operations),
		),
		buildMarkdown(h),
	]);
	const tierTables = tiers.columns.flatMap((t) => [
		`### ${t.name}`,
		`On ${t.cpu}.`,
		timesTable(
			t,
			tiers.groups.flatMap((g) => g.benchmarks.map((id) => ({ id, label: `\`${id}\` (${g.name})` }))),
		),
	]);
	return `${[
		`# ${title}`,
		lead,
		`Each cell is the library's time, then its time over the fastest's where it is not the fastest. The fastest is in bold, ✓ marks code a published formal proof covers (with superscript footnotes ¹–⁶ for non-upstream trust-base items), ? one with an open hypothesis or caveat, ◐ one a proof covers only part of, and "gap N" names rind's gap in Known gaps. The full report, with its method, is [docs/benchmarks.md](${reportUrl}).`,
		"## Hosts",
		table(
			["Host", "CPU", "OS", "Measured"],
			report.hosts.map((h) => [`\`${h.name}\``, h.cpu, h.os, hostMeasured(h)]),
		),
		...(report.unmeasured.length ? [`Not measured yet: ${report.unmeasured.map((n) => `\`${n}\``).join(", ")}.`] : []),
		...hosts,
		"## CPU tiers",
		tierMarkdown,
		`From ${link(`run ${tiers.run}`, tiers.url)}, ${tiers.date} at ${link(tiers.commit.slice(0, 8), commitUrl(tiers.commit))}.`,
		...tierTables,
		"## Known gaps",
		"Each operation where another library is more than 10% faster than rind, and what is decided: a quest that closes it, or the reason it stays.",
		table(
			["Gap", "Operation", "On", "rind's time over the fastest", "Decision"],
			report.gaps.map((g, i) => [`${i + 1}`, gapOperations(g), gapPlaces(g), gapRatio(g), decision(g)]),
		),
		"## Verified code",
		"[Browse proofs by CPU](/verified) or [see every axiom and trust-base footnote](/foundations).",
		...(warning(report.replay) ? [warning(report.replay) as string] : []),
	].join("\n\n")}\n`;
}

// The libraries rind is timed against, in prose.
function others(): string {
	const names = libraries.filter((l) => l.id !== "rind").map((l) => l.name);
	return `${names.slice(0, -1).join(", ")}, and ${names.at(-1)}`;
}

export const benchmarks: Page = {
	path: "/benchmarks",
	title,
	answers: `How fast rind is against ${others()} on each measured CPU and CI tier, where it is slower and why, and which of the timed code is formally verified.`,
	markdown,
};
