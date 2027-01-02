// Trust-base footnotes (¹–⁶), deduplicated Lean axioms behind ✓ proofs, and the
// proof-tree inventory of axioms, Rind-authored specs, and hand models.
// `admin/bench-report render --site` produces the catalog so HTML and Markdown
// share one source of truth.
import {
	type AuditAxiom,
	type AxiomCategory,
	type CatalogAxiom,
	type FootnoteSource,
	type LedgerAxiomSection,
	type SourcedFootnote,
	provenGlyph,
	report,
} from "./benchmarks";
import { link } from "./markdown";
import type { Page } from "./pages";
import { warning } from "./replay";
import { repoUrl } from "./repo";

export const catalog = report.foundation_catalog;
export const axiomCategories = catalog.axiom_categories;
export const footnotes = catalog.footnotes;

export function countSources(sources: FootnoteSource[]): string {
	const names = sources.reduce((n, s) => n + s.names.length, 0);
	const count = (n: number, what: string) => `${n} ${what}${n === 1 ? "" : "s"}`;
	return names ? `${count(names, "declaration")} in ${count(sources.length, "file")}` : count(sources.length, "file");
}

// A footnote a proof carries must link what triggered it.
export function footnoteSources(f: SourcedFootnote): FootnoteSource[] {
	if (f.sources.length === 0) throw new Error(`footnote ${f.symbol} (${f.id}) links no source`);
	return f.sources;
}

export const sourcesMarkdown = (sources: FootnoteSource[], indent = ""): string =>
	sources
		.map((s) => `${indent}- [\`${s.label}\`](${s.href})${s.names.length ? `: ${s.names.map((n) => `\`${n}\``).join(", ")}` : ""}`)
		.join("\n");

export interface AxiomGroup<T extends AuditAxiom = AuditAxiom> {
	category: AxiomCategory;
	slug: string;
	items: T[];
	loc: number;
}

// GitHub-compatible heading slug for plain ASCII titles.
export const headingSlug = (title: string) =>
	title
		.toLowerCase()
		.replace(/[^a-z0-9 -]/g, "")
		.replaceAll(" ", "-");

// Fenced Lean block that stays valid even when a Lean comment holds backticks.
export function leanFence(text: string): string {
	const fence = "`".repeat(Math.max(3, ...Array.from(text.matchAll(/`+/g), (m) => m[0].length + 1)));
	return `${fence}lean\n${text}\n${fence}`;
}

export function groupAxioms<T extends AuditAxiom>(
	items: readonly T[],
	cats: readonly AxiomCategory[] = axiomCategories,
): AxiomGroup<T>[] {
	const byCategory = new Map<string, T[]>();
	for (const item of items) {
		const list = byCategory.get(item.category) ?? [];
		list.push(item);
		byCategory.set(item.category, list);
	}
	const out: AxiomGroup<T>[] = [];
	const known = new Set<string>();
	for (const category of cats) {
		known.add(category.id);
		const list = byCategory.get(category.id);
		if (!list?.length) continue;
		out.push({
			category,
			slug: headingSlug(category.title),
			items: list,
			loc: list.reduce((sum, a) => sum + a.lines, 0),
		});
	}
	for (const [id, list] of byCategory) {
		if (known.has(id) || !list.length) continue;
		out.push({
			category: { id, title: id, upstream: false, description: "" },
			slug: headingSlug(id),
			items: list,
			loc: list.reduce((sum, a) => sum + a.lines, 0),
		});
	}
	return out;
}

const escapeCell = (c: string) => c.replaceAll("|", "\\|");
const table = (head: string[], rows: string[][]) => [
	`| ${head.map(escapeCell).join(" | ")} |`,
	`|${"---|".repeat(head.length)}`,
	...rows.map((r) => `| ${r.map(escapeCell).join(" | ")} |`),
].join("\n");

export function axiomGroupsMarkdown(
	groups: readonly AxiomGroup[],
	catDepth: 3 | 4 = 3,
	showAudits = false,
): string[] {
	const catPrefix = "#".repeat(catDepth);
	const itemPrefix = "#".repeat(catDepth + 1);
	const out: string[] = [];
	for (const group of groups) {
		const { category, items, loc } = group;
		const provenance = category.upstream ? "Upstream" : "Rind / ABI";
		out.push(
			`${catPrefix} ${category.title}`,
			`${provenance} · ${items.length} ${items.length === 1 ? "axiom" : "axioms"} · ${loc} LOC.${category.description ? ` ${category.description}` : ""}`,
		);
		for (const a of items) {
			const meta = [
				`Declared at ${link(`\`${a.file}:${a.line}\``, a.href)} · ${a.lines} LOC`,
			];
			if (a.upstream) meta.push(`Source: ${a.upstream}`);
			const audits = showAudits ? (a as CatalogAxiom).audits : undefined;
			if (audits?.length) {
				const shown = audits.slice(0, 8).map((u) => link(u.title, `/verified/${u.slug}`)).join(", ");
				const extra = audits.length > 8 ? ` and ${audits.length - 8} more` : "";
				meta.push(`Used by: ${shown}${extra}`);
			}
			out.push(`${itemPrefix} \`${a.key}\``, ...meta, ...(a.source ? [leanFence(a.source)] : []));
		}
	}
	return out;
}

export const axiomSectionTitles: Record<LedgerAxiomSection["id"], string> = {
	unaudited: "Rind-authored and ABI axioms",
	mixed: "Mixed HOL Light axioms",
	audited: "Quoted upstream axiom inventory",
};

export const axiomSectionSlugs: Record<LedgerAxiomSection["id"], string> = {
	unaudited: headingSlug(axiomSectionTitles.unaudited),
	mixed: headingSlug(axiomSectionTitles.mixed),
	audited: headingSlug(axiomSectionTitles.audited),
};

export const checkmarkAxiomGroups = groupAxioms<CatalogAxiom>(catalog.checkmark_axioms);
export const checkmarkStats = {
	total: catalog.checkmark_axioms.length,
	custom: catalog.custom_axiom_count,
	upstream: catalog.upstream_axiom_count,
	loc: catalog.checkmark_axiom_loc,
	audits: report.audits.length,
	// What those proofs are marked now, which failed rechecks change.
	glyph: provenGlyph(),
};
// Says so where the rechecks count against the marks.
export const banner = warning(report.replay);

export const axiomTotals = {
	all: catalog.axiom_sections.reduce((n, s) => n + s.axioms, 0),
	files: catalog.axiom_sections.reduce((n, s) => n + s.files, 0),
	custom: catalog.axiom_sections.find((s) => s.id === "unaudited")?.axioms ?? 0,
	customFiles: catalog.axiom_sections.find((s) => s.id === "unaudited")?.files ?? 0,
};

export const title = "Foundations & Axioms";
export const intro = [
	"Every Lean axiom reached by today’s **✓** proofs, the trust-base footnotes (**¹–⁶**) attached mechanically to **✓** marks, and the complete inventory of Rind-authored specifications and hand models.",
	"Every **✓** proof is kernel-replayed in Lean with zero `sorry` and zero open hypotheses. Every non-standard Lean `axiom` a proof reaches must be allowlisted in [`proofs/allowed-axioms.jsonl`](" + repoUrl + "/blob/main/proofs/allowed-axioms.jsonl) and is shown verbatim below and on each proof’s `/verified/<id>` page. A plain **✓** with no footnote rests solely on Lean, Mathlib, Aeneas/Charon, and unmodified audited upstream proofs and specifications.",
];

export const foundationsPage: Page = {
	path: "/foundations",
	title,
	answers: "Every Lean axiom reached by ✓ proofs verbatim, trust-base footnotes (¹–⁶), and Rind-authored specs and hand models.",
	markdown: () => {
		const out: string[] = [
			`# ${title}`,
			...(banner ? [banner] : []),
			...intro,
			"[Coverage](/verified) · [Rigor & upstream foundations](/rigor#foundations)",
			"## Trust-base footnotes",
			"Superscript footnotes on **✓** marks are computed mechanically from the Lean kernel replay graph. Plain **✓** means audited upstream foundations only.",
			table(
				["Footnote", "Short label", `${checkmarkStats.glyph} proofs`, "What it discloses"],
				footnotes.map((f) => [f.symbol, f.short, String(f.count), f.description]),
			),
			...footnotes.filter((f) => f.count).flatMap((f) => [
				`<a id="footnote-${f.id}"></a>\n\n### ${f.symbol} ${f.title}`,
				sourcesMarkdown(footnoteSources(f)),
			]),
			"## Axioms behind proven operations",
		];
		if (checkmarkAxiomGroups.length === 0) {
			out.push("No non-standard Lean axioms recorded for current ✓ proofs.");
		} else {
			out.push(
				`${checkmarkStats.total} distinct Lean axioms across ${checkmarkStats.audits} published ${checkmarkStats.glyph} proofs (${checkmarkStats.custom} Rind/ABI, ${checkmarkStats.upstream} upstream, ${checkmarkStats.loc} lines of Lean). Grouped by category with Rind/ABI axioms first.`,
				table(
					["Category", "Provenance", "Axioms", "LOC"],
					checkmarkAxiomGroups.map((g) => [
						link(g.category.title, `#${g.slug}`),
						g.category.upstream ? "Upstream" : "Rind / ABI",
						String(g.items.length),
						String(g.loc),
					]),
				),
				...axiomGroupsMarkdown(checkmarkAxiomGroups, 3, true),
			);
		}
		out.push(
			"## Proof-tree axioms",
			`${axiomTotals.all} Lean axioms across ${axiomTotals.files} files under \`proofs/Rind/\`, grouped from the [TCB & Axiom Ledger](${repoUrl}/blob/main/proofs/docs/ledger.md).`,
			table(
				["Section", "Axioms", "Files"],
				catalog.axiom_sections.map((s) => [
					link(axiomSectionTitles[s.id], `#${axiomSectionSlugs[s.id]}`),
					String(s.axioms),
					String(s.files),
				]),
			),
		);
		for (const sec of catalog.axiom_sections) {
			out.push(`### ${axiomSectionTitles[sec.id]}`, `${sec.axioms} axioms across ${sec.files} files. ${sec.lead}`);
			for (const group of sec.groups) {
				out.push(
					`#### ${group.title}`,
					`${group.axioms} ${group.axioms === 1 ? "axiom" : "axioms"} across ${group.files} ${group.files === 1 ? "file" : "files"} · ${group.summary}`,
					group.items
						.map((item) => {
							const decls = item.declarations?.length && item.declarations.length <= 3
								? ` (${item.declarations.map((d) => `\`${d}\``).join(", ")})`
								: "";
							return `- ${link(`\`${item.file}\``, item.href)} — ${item.axioms} ${item.axioms === 1 ? "axiom" : "axioms"}${decls}`;
						})
						.join("\n"),
				);
			}
		}
		out.push(
			"## Rind-authored specifications and hand models",
			"Specifications transcribed by Rind from standards (footnote **⁴**) and SIMD/Rust hand models (footnote **⁶**).",
			"### Rind-authored specifications",
			`${catalog.rind_specs.length} modules with specifications transcribed by Rind (footnote ⁴) and tested against Wycheproof, ACVP/CAVP, RFC vectors, and differential oracles.`,
			table(
				["Module", "Standard", "Definitions"],
				catalog.rind_specs.map((s) => [
					link(`\`${s.module}\``, s.href),
					s.standard,
					s.definitions === null ? "all definitions" : s.definitions.map((d) => `\`${d}\``).join(", "),
				]),
			),
			"### SIMD and Rust hand models",
			`${catalog.hand_models.length} hand-modelled Rust or SIMD files and declarations (footnote ⁶). Tests run most of them against the compiled Rust, and CI checks the Rust they quote is unchanged.`,
			catalog.hand_models
				.map((m) => `- ${link(`\`${m.label}\``, m.href)} (${m.kind}): ${m.summary}`)
				.join("\n"),
			`[Coverage](/verified) · [Rigor](/rigor#foundations) · [TCB & Axiom Ledger](${repoUrl}/blob/main/proofs/docs/ledger.md)`,
		);
		return `${out.join("\n\n")}\n`;
	},
};
