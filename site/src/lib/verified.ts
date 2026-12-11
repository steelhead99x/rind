// The verified page's data: which operations run proven code on which of the
// benchmark hosts, for each library. `admin/bench-report render` matches
// benchmarks/verified.toml's proofs to the hosts and writes the result into
// benchmarks/report.json, beside the benchmarks page's data, so the rule is
// written once, in Python, and the page only draws it.
import type { Host as ReportHost, VerifiedCell as Cell, Status } from "./benchmarks";
import { report } from "./benchmarks";
import { link } from "./markdown";
import { repoUrl } from "./repo";

export type { Cell };

export interface Host {
	name: string;
	cpu: string;
	arch: string;
	os: "linux" | "macos";
	os_name: string;
	// The CPU features each library that refuses to start here requires.
	refused: Record<string, string[]>;
}

export interface Proof {
	library: string;
	operations: string[];
	platform: string;
	os?: "linux" | "macos";
	status: Status;
	note?: string;
	proof: string;
	link: string;
}

export const { rule, marks } = report;

const measured: ReportHost[] = report.hosts;
export const hosts: Host[] = measured.map((h) => ({
	name: h.name,
	cpu: h.cpu,
	arch: h.arch,
	os: h.os_kind,
	os_name: h.os,
	refused: h.refused,
}));

// A library has a column when some host's grid has a cell for it; a variant of another library shares its column.
export const libraries = report.libraries.filter(
	(l) => l.variant_of === null && measured.some((h) => Object.values(h.grid).some((cells) => l.id in cells)),
);
const names = new Map(report.libraries.map((l) => [l.id, l.name]));

export const sections: { title: string; rows: { label: string; cells: Record<string, Cell[]> }[] }[] =
	report.sections.map((s) => ({
		title: s.name,
		rows: s.operations.map((op) => ({
			label: op.label,
			cells: Object.fromEntries(libraries.map((l) => [l.id, measured.map((h) => h.grid[op.id][l.id])])),
		})),
	}));

export const proofs: Proof[] = report.verified.map((p) => ({ ...p, library: names.get(p.library) ?? p.library }));

export const osName = { linux: "Linux", macos: "macOS" } as const;

// The anchor of a proof on the page.
export const proofId = (index: number) => `proof-${index + 1}`;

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

// What a library's cell for an operation on a host shows.
export function show(cell: Cell, host: Host, library: string): Shown {
	if (typeof cell === "number") {
		const p = proofs[cell];
		const mark = marks[p.status];
		return {
			text: `${mark.glyph} ${cell + 1}${p.os ? `, ${osName[p.os]} only` : ""}`,
			kind: p.status,
			proof: cell,
			label: `${mark.meaning}, proof ${cell + 1}${p.os ? `, ${osName[p.os]} only` : ""}`,
			title: `${mark.meaning} on ${host.name}${p.os ? `, on ${osName[p.os]} only` : ""}: ${p.proof}${p.note ? `. Not a ✓: ${p.note}` : ""}`,
		};
	}
	if (typeof cell === "object") {
		const p = proofs[cell.other_os];
		const os = p.os ?? host.os;
		return {
			text: `${osName[os]} only (${marks[p.status].glyph} ${cell.other_os + 1})`,
			kind: "other-os",
			proof: cell.other_os,
			label: `${osName[os]} only: ${marks[p.status].meaning}, proof ${cell.other_os + 1}`,
			title: `${marks[p.status].meaning} on this CPU under ${osName[os]}, but not under ${osName[host.os]}, which ${host.name} runs`,
		};
	}
	if (cell === "refused") {
		const lacks = (host.refused[library] ?? []).map((f) => f.toUpperCase()).join(", ");
		return { text: "won't run", kind: "refused", title: `refuses to start on ${host.name}, which lacks ${lacks}` };
	}
	if (cell === "untimed") {
		return { text: "not timed", kind: "untimed", title: `no proof, and no time on ${host.name}` };
	}
	return { text: "no proof", kind: "unproven", title: `runs on ${host.name}, with no proof` };
}

// The number of operations each status of proof covers on a host, for a library.
export function provenCounts(library: string, host: number): Record<Status, number> {
	const counts: Record<Status, number> = { full: 0, assumed: 0, partial: 0 };
	for (const r of sections.flatMap((s) => s.rows)) {
		const c = r.cells[library][host];
		if (typeof c === "number") counts[proofs[c].status]++;
	}
	return counts;
}

// A summary cell: each status's count with its mark, or 0 where no proof covers any.
export function countText(library: string, host: number): string {
	const counts = provenCounts(library, host);
	const parts = (Object.keys(marks) as Status[]).filter((s) => counts[s] > 0).map((s) => `${counts[s]} ${marks[s].glyph}`);
	return parts.join(", ") || "0";
}

export const operationCount = sections.reduce((n, s) => n + s.rows.length, 0);

// What rind's proofs trust, and the record of the proofs themselves.
export const trustBase = `${repoUrl}/blob/main/proofs/README.md#trust-base`;
export const verifiedToml = `${repoUrl}/blob/main/benchmarks/verified.toml`;
export const benchmarksMd = `${repoUrl}/blob/main/BENCHMARKS.md`;

// A host's column heading.
export const hostHeading = (h: Host) => `${h.name}: ${h.cpu}, ${osName[h.os]}`;

// The page's prose, which its HTML and its Markdown twin both say.
export const title = "Verified code, by CPU";
export const intro = [
	`Each operation the [benchmarks](${benchmarksMd}) time, for each library, on each benchmark host. A ✓, ?, or ◐ links the published formal proof that covers it there; every other cell says why it has none.`,
	rule,
	`A proof can be limited to an OS, where the bytes it checks are those of one OS's build: "Linux only" marks a proof that holds on that CPU under Linux and not under macOS, where [\`admin/apple-bytes\`](${repoUrl}/blob/main/admin/apple-bytes) finds that build's bytes differ from Linux's or depend on its layout. rind's proofs trust the tools and specifications its [trust base](${trustBase}) lists. The proofs come from [\`benchmarks/verified.toml\`](${verifiedToml}), and a proof that lands there shows here on the next build.`,
];
export const legend: [string, string][] = [
	["✓ 7", "a proof covers all the operation's code on this host: the seventh under Proofs, below"],
	["? 7", "the seventh proof covers it here, but rests on an assumption it states and no proof discharges"],
	["◐ 7", "the seventh proof covers a whole part of its code here, and nothing proves the rest"],
	["? 7, Linux only", "the seventh proof covers it here, with its mark, under the OS it names and no other"],
	["Linux only (✓ 7)", "the seventh proof covers this CPU under the OS it names, which this host doesn't run"],
	["no proof", "the library runs the operation here, and nothing proves its code"],
	["not timed", "no proof, and the host has no time for it: the library doesn't offer it, or the host's results predate its benchmark"],
	["won't run", "the library refuses to start on this CPU, lacking a feature it requires"],
];
export const summaryLead = `Operations a proof covers, of the ${operationCount} the benchmarks time, by library, host, and mark.`;
export const proofsLead =
	"Each proof, as `benchmarks/verified.toml` gives it. One for rind's portable backend, which runs where rind has no assembly, has no host column, since every host runs rind's assembly.";

// The page as Markdown, saying what its HTML says.
export function markdown(): string {
	const out = [`# ${title}`, ...intro, "## Legend", legend.map(([m, d]) => `- **${m}**: ${d}`).join("\n")];
	out.push(
		"## Summary",
		summaryLead,
		table(
			["Library", ...hosts.map(hostHeading)],
			libraries.map((lib) => [lib.name, ...hosts.map((_, i) => countText(lib.id, i))]),
		),
	);
	for (const lib of libraries) {
		out.push(`## ${lib.name}`);
		for (const s of sections) {
			out.push(
				`### ${lib.name}: ${s.title}`,
				table(
					["Operation", ...hosts.map((h) => h.name)],
					s.rows.map((r) => [
						r.label,
						...r.cells[lib.id].map((c, i) => {
							const shown = show(c, hosts[i], lib.id);
							return shown.proof === undefined ? shown.text : link(shown.text, `#${proofId(shown.proof)}`);
						}),
					]),
				),
			);
		}
	}
	out.push(
		"## Proofs",
		proofsLead,
		proofs
			.map(
				(p, i) =>
					`${i + 1}. <a id="${proofId(i)}"></a>${marks[p.status].glyph} **${p.library}**, ${p.operations.map((o) => `\`${o}\``).join(", ")}, on ${p.platform}: ${link(p.proof, p.link)}${p.note ? `. Not a ✓: ${p.note}` : ""}`,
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
