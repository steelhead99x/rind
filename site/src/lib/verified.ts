// The coverage page's data: which operations run Rind's proven code on which
// of the benchmark hosts. `admin/bench-report render --site` matches
// benchmarks/verified.toml's proofs to the hosts, beside the benchmarks page's
// data, so the rule is written once, in Python, and the page only draws it.
import type { Host as ReportHost, VerifiedCell as Cell, Status } from "./benchmarks";
import { proofId, proofNumber, report } from "./benchmarks";
import { link } from "./markdown";
import { repoUrl } from "./repo";

export type { Cell };

export interface Host {
	name: string;
	cpu: string;
	arch: string;
	os: "linux" | "macos";
}

export interface Proof {
	// The proof's index in the report's `verified`, which cells name.
	index: number;
	operations: string[];
	platform: string;
	os?: "linux" | "macos";
	status: Status;
	note?: string;
	proof: string;
	link: string;
}

export const { rule, marks } = report;
export const statusLabels = { full: "Proven", assumed: "Unaudited", partial: "Partial", unproven: "No proof" } as const;
// What each status means, in a few words.
export const statusNotes = {
	full: "audited foundations only",
	assumed: "some unaudited models or axioms",
	partial: "part of the operation",
	unproven: "tested, not yet proven",
} as const;

const measured: ReportHost[] = report.hosts;
export const hosts: Host[] = measured.map((h) => ({ name: h.name, cpu: h.cpu, arch: h.arch, os: h.os_kind }));

// `primitive` rows are the ones the published share counts, which
// `admin/bench-report` decides.
export const sections: { title: string; rows: { label: string; primitive: boolean; cells: Cell[] }[] }[] = report.sections.map((s) => ({
	title: s.name,
	rows: s.operations.map((op) => ({ label: op.label, primitive: op.primitive, cells: measured.map((h) => h.grid[op.id].rind) })),
}));

// Link directly to Rind’s proof files, named by file. The inventory records
// how each theorem was composed, including the provenance of imported code.
export const proofs: Proof[] = report.verified.flatMap((p, index) =>
	p.library === "rind"
		? [{ ...p, index, proof: p.link.endsWith(".lean") ? p.link.slice(p.link.lastIndexOf("/") + 1) : p.proof }]
		: [],
);
const byIndex = new Map(proofs.map((p) => [p.index, p]));
// Rind's proof at an index in the report's `verified`.
function proofAt(index: number): Proof {
	const p = byIndex.get(index);
	if (!p) throw new Error(`proof ${index} is not Rind's`);
	return p;
}

export const osName = { linux: "Linux", macos: "macOS" } as const;

export { proofId };

export interface Shown {
	// What the cell says: a proof's mark only where it covers the operation here.
	text: string;
	// The cell's kind, which its style follows: a proof's status where one covers it here.
	kind: Status | "other-os" | "unproven" | "untimed" | "refused";
	// The proof the cell names, if any.
	proof?: number;
	// The cell's text in words, for a screen reader, where its mark is a glyph.
	label?: string;
	// What the cell means, in words.
	title: string;
}

// What Rind's cell for an operation on a host shows.
export function show(cell: Cell, host: Host): Shown {
	if (typeof cell === "number") {
		const p = proofAt(cell);
		const n = proofNumber(cell);
		const mark = marks[p.status];
		const only = p.os ? `, ${osName[p.os]} only` : "";
		return {
			text: `${mark.glyph} ${n}${only}`,
			kind: p.status,
			proof: cell,
			label: `${mark.meaning}, proof ${n}${only}`,
			title: `${mark.meaning} on ${host.name}${p.os ? `, on ${osName[p.os]} only` : ""}: ${p.proof}${p.note ? `. Not a ✓: ${p.note}` : ""}`,
		};
	}
	if (typeof cell === "object") {
		const p = proofAt(cell.other_os);
		const n = proofNumber(cell.other_os);
		const os = p.os ?? host.os;
		return {
			text: `${osName[os]} only (${marks[p.status].glyph} ${n})`,
			kind: "other-os",
			proof: cell.other_os,
			label: `${osName[os]} only: ${marks[p.status].meaning}, proof ${n}`,
			title: `${marks[p.status].meaning} on this CPU under ${osName[os]}, but not under ${osName[host.os]}, which ${host.name} runs`,
		};
	}
	if (cell === "refused") return { text: "won't run", kind: "refused", title: `refuses to start on ${host.name}` };
	if (cell === "untimed") return { text: "not timed", kind: "untimed", title: `no proof, and no time on ${host.name}` };
	return { text: "no proof", kind: "unproven", title: `runs on ${host.name}, with no proof` };
}

const shown = sections.flatMap((s) => s.rows.flatMap((r) => r.cells.map((c, i) => show(c, hosts[i]))));

// Overall proof progress across every timed primitive × CPU cell. rustls's
// rows time another project's code around the primitives, and those without a
// DIT guard repeat rows already counted.
const primitives = sections.flatMap((s) => s.rows.flatMap((r) => (r.primitive ? r.cells.map((c, i) => show(c, hosts[i])) : [])));
export const progress = (() => {
	const counts = { full: 0, assumed: 0, partial: 0, unproven: 0 };
	let total = 0;
	for (const cell of primitives) {
		if (cell.kind === "untimed" || cell.kind === "refused") continue;
		total++;
		if (cell.kind === "full") counts.full++;
		else if (cell.kind === "assumed") counts.assumed++;
		else if (cell.kind === "partial") counts.partial++;
		else if (cell.kind === "unproven" || cell.kind === "other-os") counts.unproven++;
	}
	const percentage = (count: number) => (total ? `${((count / total) * 100).toFixed(1)}%` : "0.0%");
	const rows = (Object.keys(statusLabels) as (keyof typeof statusLabels)[]).map((kind) => ({
		kind,
		glyph: kind === "unproven" ? "" : marks[kind].glyph,
		label: statusLabels[kind],
		note: statusNotes[kind],
		count: counts[kind],
		percentage: percentage(counts[kind]),
	}));
	return {
		total,
		hosts: hosts.length,
		rows,
	};
})();

// How many operations each kind of cell covers on a host.
export function counts(host: number): Record<Shown["kind"], number> {
	const out: Record<Shown["kind"], number> = { full: 0, assumed: 0, partial: 0, "other-os": 0, unproven: 0, untimed: 0, refused: 0 };
	for (const r of sections.flatMap((s) => s.rows)) out[show(r.cells[host], hosts[host]).kind]++;
	return out;
}

// The summary's columns: each kind of cell, where some host has one.
export const summaryColumns = (
	[
		["full", `${marks.full.glyph} ${statusLabels.full}`],
		["assumed", `${marks.assumed.glyph} ${statusLabels.assumed}`],
		["partial", `${marks.partial.glyph} ${statusLabels.partial}`],
		["unproven", statusLabels.unproven],
	] as const
).filter(([kind]) => shown.some((c) => c.kind === kind));

export const operationCount = sections.reduce((n, s) => n + s.rows.length, 0);

export const verifiedToml = `${repoUrl}/blob/main/benchmarks/verified.toml`;
export const benchmarksMd = `${repoUrl}/blob/main/docs/benchmarks.md`;

// A host's column heading.
export const hostHeading = (h: Host) => `${h.name}: ${h.cpu}, ${osName[h.os]}`;

// The page's prose, which its HTML and its Markdown twin both say.
export const title = "Coverage";
export const intro = [
	`Rind’s proofs for each [benchmarked operation](${benchmarksMd}) on each benchmark CPU. Follow a numbered mark to the theorem and its scope. See [what Rind’s proofs rest on](/rigor#foundations).`,
	rule,
	`Some proofs cover only one operating system. For example, the [assembly bytes on macOS](${repoUrl}/blob/main/admin/apple-bytes) can differ from the ones proven on Linux. See the [proof inventory](${verifiedToml}).`,
];

// Each mark the grid can show, with the kind of cell it marks, or "os" for a proof limited to one OS.
const allLegend: [Shown["kind"] | "os", string, string][] = [
	["full", "✓ 7", "a proof covers all the operation's code on this host: the seventh under Proofs, below"],
	["assumed", "? 7", "the seventh proof covers it here, but rests on unaudited foundations (LLM-generated models, specifications, axioms, externally unaudited proofs, or an undischarged hypothesis)"],
	["partial", "◐ 7", "the seventh proof covers a whole part of its code here, and nothing proves the rest"],
	["os", "? 7, Linux only", "the seventh proof covers it here, with its mark, under the OS it names and no other"],
	["other-os", "Linux only (✓ 7)", "the seventh proof covers this CPU under the OS it names, which this host doesn't run"],
	["unproven", "no proof", "Rind runs the operation here, and nothing proves its code"],
	["untimed", "not timed", "no proof, and the host has no time for it: the host's results predate its benchmark"],
	["refused", "won't run", "Rind refuses to start on this CPU, lacking a feature it requires"],
];
// Only the marks the grid uses.
export const legend: [string, string][] = allLegend
	.filter(([kind]) => shown.some((c) => (kind === "os" ? c.proof !== undefined && c.kind !== "other-os" && proofAt(c.proof).os : c.kind === kind)))
	.map(([, mark, meaning]) => [mark, meaning]);

export const summaryLead = `Operations Rind proves on each CPU, out of ${operationCount}.`;
export const proofsLead =
	`The [proof inventory](${verifiedToml}) records each proof’s scope and sources. Rind’s portable backend has no host column because every benchmark host runs assembly.`;

// The page as Markdown, saying what its HTML says.
export function markdown(): string {
	const out = [`# ${title}`, ...intro, "## Legend", legend.map(([m, d]) => `- **${m}**: ${d}`).join("\n")];
	out.push(
		"## Summary",
		summaryLead,
		table(
			["CPU", ...summaryColumns.map(([, label]) => label)],
			hosts.map((h, i) => [hostHeading(h), ...summaryColumns.map(([kind]) => String(counts(i)[kind]))]),
		),
		"## Operations",
	);
	for (const s of sections) {
		out.push(
			`### ${s.title}`,
			table(
				["Operation", ...hosts.map((h) => h.name)],
				s.rows.map((r) => [
					r.label,
					...r.cells.map((c, i) => {
						const shown = show(c, hosts[i]);
						return shown.proof === undefined ? shown.text : link(shown.text, `#${proofId(shown.proof)}`);
					}),
				]),
			),
		);
	}
	out.push(
		"## Proofs",
		proofsLead,
		proofs
			.map(
				(p, i) =>
					`${i + 1}. <a id="${proofId(p.index)}"></a>${marks[p.status].glyph} ${p.operations.map((o) => `\`${o}\``).join(", ")}, on ${p.platform}: ${link(p.proof, p.link)}${p.note ? `. Not a ✓: ${p.note}` : ""}`,
			)
			.join("\n"),
	);
	return `${out.join("\n\n")}\n`;
}

// A Markdown table, with pipes in cells escaped.
function table(head: string[], rows: string[][]): string {
	const line = (cells: string[]) => `| ${cells.map((c) => c.replaceAll("|", "\\|")).join(" | ")} |`;
	return [line(head), `|${"---|".repeat(head.length)}`, ...rows.map(line)].join("\n");
}
