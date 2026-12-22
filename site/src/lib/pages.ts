// Every page the site has. Each gets a Markdown twin at its path with `.md`, a
// line in llms.txt, and a sitemap entry; scripts/check.ts fails a built page
// that is missing from here.
import { fromPages } from "./from";
import { benchmarks } from "./benchmarks";
import * as landing from "./landing";
import { blocks, definitions, link, rebase } from "./markdown";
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

// The Markdown twin's path: `/` has no name of its own, so it is `/index.md`.
export const twinPath = (page: Page) => (page.path === "/" ? "/index.md" : `${page.path}.md`);

export const home: Page = {
	path: "/",
	title: "rind",
	answers: `${landing.headline} ${landing.subline}`,
	markdown: () => {
		const quoted = [...landing.proofText, ...landing.candor, ...landing.adapters.map((a) => a.note)];
		return [
			definitions(quoted, landing.readme),
			"# rind",
			`**${landing.headline}**\n${landing.subline}`,
			`## ${landing.proofTitle}`,
			blocks(landing.proofText),
			`[Proofs by CPU](/verified) · ${link("Assumptions", landing.ref("trust"))}`,
			"## Benchmarks",
			blocks(landing.comparison),
			`[All benchmarks](/benchmarks) · ${link("Methodology", landing.ref("method"))}`,
			`## ${landing.algorithmsTitle}`,
			landing.algorithms.raw.trim(),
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
			`## ${landing.candorTitle}`,
			blocks(landing.candor),
			`${link("Security review", landing.ref("audit"))} · ${link("Report a vulnerability", landing.ref("security"))}`,
			"## Links",
			landing.footer.map((l) => `- ${link(l.label, l.href)}`).join("\n"),
			`Built by ${link(landing.builtBy.label, landing.builtBy.href)}.\n`,
		].join("\n\n");
	},
};

export const verifiedPage: Page = {
	path: "/verified",
	title: verified.title,
	answers: "Which operations run code a published formal proof covers, on which CPU, for rind and the libraries it is compared with, with a link to each proof.",
	markdown: verified.markdown,
};

export const pages: Page[] = [home, benchmarks, verifiedPage, ...fromPages];

// A page's Markdown twin: its Markdown with each link to another of the site's
// pages pointing at that page's twin, so a reader that follows links stays in Markdown.
export function twin(page: Page): string {
	const twins = new Map(pages.map((p) => [p.path, twinPath(p)]));
	return rebase(page.markdown(), (href) => {
		const [, path = "", rest = ""] = href.match(/^(\/[^#?]*)(.*)$/) ?? [];
		const to = twins.get(path);
		return to === undefined ? href : to + rest;
	});
}
