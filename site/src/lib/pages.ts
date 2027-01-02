// Every page the site has. Each gets a Markdown twin at its path with `.md`, a
// line in llms.txt, and a sitemap entry; scripts/check.ts fails a built page
// that is missing from here.
import { ledgerPages } from "./ledger";
import { rigor } from "./rigor";
import { axiomGroupsMarkdown, footnoteSources, foundationsPage, groupAxioms, leanFence, sourcesMarkdown } from "./foundations";
import { fromPages } from "./from";
import { benchmarks } from "./benchmarks";
import * as how from "./how";
import * as landing from "./landing";
import { blocks, definitions, link, rebase } from "./markdown";
import { warning } from "./replay";
import { origin, repoUrl } from "./repo";
import { constantTimeMarkdown, sideChannels } from "./side-channels";
import * as verified from "./verified";

export { origin } from "./repo";

export interface Page {
	// The page's path, without a trailing slash.
	path: string;
	title: string;
	// What the page answers, for llms.txt and the page's description.
	answers: string;
	// The page's content as Markdown, saying what its HTML says.
	markdown: () => string;
}

// The LLM-generated proof project a text names, if any. Rind owns the code it
// vendors from them, so no page credits one (AGENTS.md). admin/audit's
// LLM_PROJECT holds the README to the same names.
// A link may still target rind's copy of their files, by its path: footnotes ¹
// and ² must link the instruction models it holds.
const vendored = new RegExp(`(href="|\\]\\()${repoUrl}/blob/main/proofs/verified-garbage/`, "g");
export const llmProject = (text: string) => text.replace(vendored, "$1").match(/verified-garbage|\bBAIF\b|Beneficial[- ]AI/i)?.[0];

// The Markdown twin's path: `/` has no name of its own, so it is `/index.md`.
export const twinPath = (page: Page) => (page.path === "/" ? "/index.md" : `${page.path}.md`);

export const home: Page = {
	path: "/",
	title: "rind",
	answers: `${landing.headline} ${landing.subline}`,
	markdown: () => {
		const quoted = [...landing.proofText, ...landing.adapters.map((a) => a.note)];
		return [
			definitions(quoted, landing.readme),
			"# rind",
			`**${landing.headline}**\n${landing.subline}`,
			landing.disclosure,
			`## ${landing.proofTitle}`,
			blocks(landing.proofText),
			`Progress across ${verified.progress.hosts} benchmark CPUs ([coverage](/verified)):\n\n${verified.progress.rows.map((row) => `- **${row.count}/${verified.progress.total} (${row.percentage})** ${row.glyph ? `${row.glyph} ` : ""}${row.label}: ${row.note}`).join("\n")}`,
			...(warning(verified.replay) ? [warning(verified.replay) as string] : []),
			"[Coverage](/verified) · [Foundations & axioms](/foundations) · [Rigor](/rigor)",
			...how.markdown(),
			"## Benchmarks",
			blocks([...landing.comparison, ...landing.why]),
			`[All benchmarks](/benchmarks) · ${link("Methodology", landing.ref("method"))} · ${link("Implementations by CPU", landing.ref("algorithms"))}`,
			...constantTimeMarkdown(),
			`## ${landing.useTitle}`,
			"Update the `[dependencies]` section of your `Cargo.toml`.",
			...landing.adapters.flatMap(({ name, cargo, note, code }) => [
				`### ${name}`,
				blocks([note]),
				`\`\`\`toml\n${cargo}\n\`\`\``,
				...(code ? [`\`\`\`rust\n${code}\n\`\`\``] : []),
				link(`${name} migration guide`, `/from/${name}`),
			]),
			`[All migration guides](/from) · ${link("Rust API", landing.ref("docs"))}`,
			"## Links",
			landing.footer.map((l) => `- ${link(l.label, l.href)}`).join("\n"),
			`Built by ${link(landing.builtBy.label, landing.builtBy.href)}.\n`,
		].join("\n\n");
	},
};

export const verifiedPage: Page = {
	path: "/verified",
	title: verified.title,
	answers: "Which of Rind’s operations run code a published formal proof covers, on which CPU, with a link to each proof’s verbatim axioms, what checks each one’s constant time, and when the proofs last passed their scheduled recheck.",
	markdown: verified.markdown,
};

// Render the same proof detail page in Astro and in the standalone Markdown twin.
export function auditMarkdown(a: verified.Audit, checked = verified.replay): string {
	const banner = warning(checked);
	const groups = groupAxioms(a.axioms);
	const upstreamCount = a.axiom_count - a.custom_axiom_count;
	const mark = verified.auditMark(a, checked);
	const statusLine = a.axiom_count === 0
		? `**${mark} · 0 Lean axioms** — pure Lean proof over Aeneas-translated Rust.`
		: `**${mark} · ${a.axiom_count} Lean ${a.axiom_count === 1 ? "axiom" : "axioms"}** (${a.custom_axiom_count} Rind/ABI, ${upstreamCount} upstream · ${a.axiom_loc} LOC).`;
	return [
		`# ${a.title}`,
		...(banner ? [banner] : []),
		statusLine,
		a.claim,
		`The [proof inventory](${repoUrl}/blob/main/benchmarks/verified/) describes ${a.scope}.`,
		"## Trust-base footnotes",
		...(a.footnotes.length
			? a.footnotes.map((f) => `- **${f.symbol} ${f.title}**: ${f.description}\n${sourcesMarkdown(footnoteSources(f), "  ")}`)
			: ["**Audited upstream foundations only** — this proof triggers no non-upstream trust-base footnotes."]),
		"## Replay",
		a.replay ? `The last full replay [passed on ${a.replay.date}](${a.replay.url}) at \`${a.replay.commit}\`.` : "This build has no record of a passing full replay.",
		a.hol_light === "not used"
			? "This proof uses no HOL Light axioms."
			: "HOL Light axioms are mechanically translated from upstream s2n-bignum / mlkem-native or Rind HOL Light proofs and checked in CI against emitted object bytes.",
		"## Lean axioms",
		...(groups.length
			? [
				`${a.axiom_count} reached non-standard ${a.axiom_count === 1 ? "axiom" : "axioms"} allowlisted in [\`proofs/allowed-axioms.jsonl\`](${repoUrl}/blob/main/proofs/allowed-axioms.jsonl) (${a.custom_axiom_count} Rind/ABI, ${upstreamCount} upstream · ${a.axiom_loc} LOC). Grouped by category with Rind/ABI axioms first.`,
				...axiomGroupsMarkdown(groups, 3, false),
			]
			: ["This proof reaches no non-standard Lean axioms (standard Lean logic axioms only)."]),
		"## Target theorem statements",
		...(a.slug === "x25519-aarch64" ? [
			"On aarch64, the option `o` records a CPU check. Whatever its value, [the target definitions](" + repoUrl + "/blob/main/proofs/Rind/Aarch64/S2nCurve25519.lean) use RFC 7748 X25519 and the base point 9.",
		] : []),
		...a.theorems.flatMap((t) => [
			`### \`${t.name}\``,
			`[Kernel replay verdict](${t.link}) · [${t.template ? "Shared template" : "Source"}](${t.source}) ${t.template ? "copied to" : "in"} \`${t.module}\``,
			leanFence(t.statement),
		]),
		"## Upstream foundations",
		a.upstream.map((f) => `- [${f.name}](${f.link}) · ${f.owner} · \`${f.revision}\` pinned in \`${f.pin}\``).join("\n"),
		"[All foundations & axioms](/foundations) · [All verified operations](/verified) · [What Rind assumes](/rigor#foundations)",
		"",
	].join("\n\n");
}

export const auditPages: Page[] = verified.audits.map((audit) => ({
	path: `/verified/${audit.slug}`,
	title: `Proof · ${audit.title}`,
	answers: audit.claim,
	markdown: () => auditMarkdown(audit),
}));

export const pages: Page[] = [home, benchmarks, verifiedPage, foundationsPage, ...auditPages, rigor, ...ledgerPages, sideChannels, ...fromPages];

// A page's Markdown twin: its Markdown with each link to another of the site's
// pages pointing at that page's twin, so a reader that follows links stays in Markdown.
export function twin(page: Page): string {
	const twins = new Map(pages.map((p) => [p.path, twinPath(p)]));
	return rebase(page.markdown(), (href) => {
		// The README links the site's pages by their full URL.
		const local = href.startsWith(`${origin}/`) ? href.slice(origin.length) : href;
		const [, path = "", rest = ""] = local.match(/^(\/[^#?]*)(.*)$/) ?? [];
		const to = twins.get(path);
		return to === undefined ? href : to + rest;
	});
}
