import { expect, test } from "bun:test";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { proofHref as benchmarkHref, fullReplay, type Report, proofGlyph, proofId, proofNumber, provenGlyph, report, staleProof } from "./benchmarks";
import { axiomTotals, catalog, checkmarkAxiomGroups, foundationsPage, groupAxioms } from "./foundations";
import { html, lex } from "./markdown";
import { auditMarkdown, auditPages, llmProject, twin } from "./pages";
import { badge, badgeFor } from "./constant-time";
import { freshness, type Replay, type Run, warning } from "./replay";
import { read, root } from "./repo";
import { audits, auditFor, counts, coverage, markdown, hosts, marks, progress, proofHref, proofs, sections, show, summaryColumns } from "./verified";

// A cell a proof covers shows that proof's mark, styled and labelled by its status.
test("a proof's cell shows its status's mark", () => {
	const statuses = new Set(proofs.filter((p) => !p.os).map((p) => p.status));
	expect(statuses.size).toBeGreaterThan(0);
	for (const status of statuses) {
		const n = proofs.findIndex((p) => p.status === status && !p.os);
		const shown = show(proofs[n].index, hosts[0]);
		expect(shown.kind).toBe(status);
		expect(shown.text).toBe(`${proofGlyph(proofs[n].index)} ${n + 1}`);
		expect(shown.label).toStartWith(marks[status].meaning);
		expect(shown.title.includes("Not a ✓")).toBe(status !== "full");
	}
});

test("proof IDs stay separate from visual numbering", () => {
	const coverage = markdown();
	for (const [position, { index }] of proofs.entries()) {
		const id = report.verified[index].id;
		const audit = auditFor(index);
		expect(proofNumber(index)).toBe(position + 1);
		expect(proofId(index)).toBe(id);
		expect(coverage).toContain(`${position + 1}. <a id="${id}"></a>`);
		expect(proofHref(index)).toBe(audit ? `/verified/${audit.slug}` : `#${id}`);
	}
	const links = twin({ path: "/", title: "", answers: "", markdown: () =>
		"[coverage](/verified#x25519-portable) [audit](/verified/sha3-portable)" });
	expect(links).toContain("[coverage](/verified.md#x25519-portable) [audit](/verified/sha3-portable.md)");
});

// A link into the repository shows its file, not the entry's own words, which
// may name a project no page does.
test("a proof linked in the repository is named by its file", () => {
	const proof = proofs.find((p) => p.link.endsWith("/Portable/Curve25519/Ladder.lean"))!;
	expect(proof.proof).toBe("Ladder.lean");
	for (const p of proofs) expect(p.proof).not.toContain("#");
});

test("a shared proof names the generated target alongside the template", () => {
	const index = report.verified.findIndex((p) => p.copy === "Rind.Portable.Sha3");
	expect(proofs.find((p) => p.index === index)?.proof).toBe("Sha3.lean, copied to Rind.Portable.Sha3");
});

test("a shared entry lists each generated target", () => {
	const md5 = proofs.find((p) => p.link.endsWith("/X86_64/Md5.lean"));
	expect(md5?.proof).toBe("Md5.lean, copied to Rind.Aarch64.Md5, Rind.Mcu.Md5, Rind.Portable.Md5");
});

test("every full Rind proof has an audit with its kernel verdicts and verbatim axioms", () => {
	const full = proofs.filter((p) => p.status === "full");
	expect(audits.map((a) => a.index)).toEqual(full.map((p) => p.index));
	expect(new Set(audits.map((a) => a.slug)).size).toBe(full.length);
	const coverage = markdown();
	for (const proof of full) {
		const audit = auditFor(proof.index)!;
		const page = auditMarkdown(audit);
		expect(coverage).toContain(`/verified/${audit.slug}`);
		expect(audit.claim).toContain("Functional correctness and Rust panic-freedom");
		expect(audit.claim).toContain("entry checks must pass");
		expect(llmProject(page)).toBeUndefined();
		for (const f of audit.footnotes) {
			expect(f.sources.length).toBeGreaterThan(0);
			for (const s of f.sources) expect(page).toContain(`[\`${s.label}\`](${s.href})`);
		}
		expect(audit.theorems.length).toBeGreaterThan(0);
		for (const t of audit.theorems) {
			const arch = t.name.split(".")[1];
			expect(t.module.split(".")[1].toLowerCase()).toBe(arch);
			expect(t.link).toMatch(/\/benchmarks\/lean-proofs\/[a-z0-9_]+\/[a-z0-9]+\.json#L\d+$/);
			if (arch !== "x86_64") expect(t.link).not.toContain("X86_64/");
			for (const [url, expected] of [[t.link, JSON.stringify(t.name)], [t.source, `theorem ${t.name.split(".").at(-1)}`]]) {
				const [file, line] = url.split("/blob/main/")[1].split("#L");
				expect(read(file).split("\n")[Number(line) - 1]).toContain(expected);
				expect(page).toContain(url);
			}
			expect(page).toContain(t.statement);
			expect(t.statement).not.toContain(":= by");
		}
		for (const a of audit.axioms) {
			expect(a.key).toContain(":");
			expect(a.href).toMatch(/\/blob\/main\/proofs\/.*\.lean#L\d+$/);
			expect(page).toContain(a.href);
			if (a.source) expect(page).toContain(a.source);
		}
	}
});

test("the target statement keeps hypotheses and nested assignments, and portable SHA-3 uses no HOL Light", () => {
	const generate = audits.flatMap((a) => a.theorems).find((t) => t.name === "rind.aarch64.x25519_generate")!;
	expect(generate.statement).toContain("low.aarch64.");
	expect(generate.statement).toContain("(hi : CurveIfma o)");
	expect(generate.statement).toContain("generalizing := false");
	expect(generate.statement).toEndWith("error.Error.RngFailed ⦄");
	const portable = audits.find((a) => a.slug === "sha3-portable")!;
	expect(portable.hol_light).toBe("not used");
	expect(portable.axioms).toEqual([]);
	expect(portable.footnotes.map((f) => f.id)).toEqual(["hand-model"]);
	expect(portable.upstream.map((f) => f.name)).toContain("SymCrypt");
});

test("an axiom declaration is verbatim even with a Markdown fence in its comment", () => {
	const axiom = {
		key: "Example:value",
		module: "Example",
		declaration: "value",
		category: "abi-call",
		upstream_cat: false,
		file: "proofs/Rind/Example.lean",
		href: "https://github.com/kixel-ai/rind/blob/main/proofs/Rind/Example.lean#L1",
		line: 1,
		lines: 5,
		source: "/-\n```\n-/\naxiom value : True",
		upstream: "https://example.com/pin",
	};
	const page = auditMarkdown({
		...audits[0],
		axioms: [axiom],
		axiom_count: 1,
		custom_axiom_count: 1,
		axiom_loc: 5,
	});
	for (const field of [axiom.key, axiom.href, axiom.upstream, axiom.source]) expect(page).toContain(field);
	expect(html(lex(page))).toContain(axiom.source);
});

test("foundations group Rind/ABI axioms first and expose the /foundations catalog cleanly", () => {
	const custom = {
		key: "Rind.Aarch64.Abi.Sha1:rind.aarch64.aapcs64_call.sha1",
		module: "Rind.Aarch64.Abi.Sha1",
		declaration: "rind.aarch64.aapcs64_call.sha1",
		category: "abi-call",
		upstream_cat: false,
		file: "proofs/Rind/Aarch64/Abi/Sha1.lean",
		href: "https://github.com/kixel-ai/rind/blob/main/proofs/Rind/Aarch64/Abi/Sha1.lean#L1",
		line: 1,
		lines: 4,
		source: "axiom sha1 : True",
	};
	const upstream = {
		key: "Rind.X86_64.Generated.S2nSha3:rind.x86_64.sha3_keccak_f1600_spec_generated",
		module: "Rind.X86_64.Generated.S2nSha3",
		declaration: "rind.x86_64.sha3_keccak_f1600_spec_generated",
		category: "upstream-hol",
		upstream_cat: true,
		file: "proofs/Rind/X86_64/Generated/S2nSha3.lean",
		href: "https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/Generated/S2nSha3.lean#L1",
		line: 1,
		lines: 12,
		source: "axiom foo : True",
	};
	const grouped = groupAxioms([upstream, custom]);
	expect(grouped.map((g) => g.category.id)).toEqual(["abi-call", "upstream-hol"]);
	expect(grouped[0].category.upstream).toBe(false);
	expect(grouped[1].category.upstream).toBe(true);

	const md = foundationsPage.markdown();
	expect(md).toContain("## Trust-base footnotes");
	expect(md).toContain("## Axioms behind proven operations");
	expect(md).toContain("## Proof-tree axioms");
	expect(md).toContain("### Rind-authored and ABI axioms");
	expect(md).toContain("## Rind-authored specifications and hand models");
	expect(axiomTotals.all).toBeGreaterThan(0);
	expect(axiomTotals.custom).toBeGreaterThan(0);
	expect(catalog.footnotes).toHaveLength(6);
	for (const f of catalog.footnotes) {
		expect(f.sources.length > 0).toBe(f.count > 0);
		for (const s of f.sources) expect(md).toContain(`[\`${s.label}\`](${s.href})`);
	}
	expect(catalog.rind_specs.length).toBeGreaterThan(0);
	expect(catalog.hand_models.length).toBeGreaterThan(0);
	expect(llmProject(md)).toBeUndefined();
	if (checkmarkAxiomGroups.length > 0) {
		expect(checkmarkAxiomGroups[0].category.upstream).toBe(false);
	}
});

test("a footnote that links no source fails the build", () => {
	const audit = audits.find((a) => a.footnotes.length > 0)!;
	const unlinked = { ...audit, footnotes: audit.footnotes.map((f) => ({ ...f, sources: [] })) };
	expect(() => auditMarkdown(unlinked)).toThrow("links no source");
});

test("finds an LLM-generated project's name", () => {
	for (const name of ["verified-garbage", "Verified-Garbage", "BAIF", "Beneficial AI"]) expect(llmProject(`Proven by ${name}'s Lean.`)).toBe(name);
	for (const text of ["curve25519-dalek", "s2n-bignum", "baifs"]) expect(llmProject(text)).toBeUndefined();
	// Only the target of a link into rind's own copy may hold one.
	const copy = "https://github.com/kixel-ai/rind/blob/main/proofs/verified-garbage/";
	for (const text of [`[\`X.lean\`](${copy}X.lean)`, `<a href="${copy}X.lean">X.lean</a>`]) expect(llmProject(text)).toBeUndefined();
	for (const text of [`See ${copy}X.lean`, `[${copy}X.lean](${copy}X.lean)`, "<a href=\"https://github.com/pyca/verified-garbage\">X</a>"]) {
		expect(llmProject(text)).toBe("verified-garbage");
	}
});

test("progress counts every timed primitive cell across benchmark hosts", () => {
	const counted = (id: string) => !id.startsWith("rustls-") && !id.startsWith("dit-per-call/");
	const cells = report.sections
		.flatMap((s) => s.operations.filter((op) => counted(op.id)))
		.flatMap((op) => report.hosts.map((h, i) => show(h.grid[op.id].rind, hosts[i])));
	const kinds = cells.map((cell) => cell.kind);
	const row = (kind: string) => progress.rows.find((row) => row.kind === kind)!;
	expect(progress.total).toBe(kinds.filter((kind) => kind !== "untimed" && kind !== "refused").length);
	// A ✓ with a footnote never counts as a plain one.
	const full = cells.filter((cell) => cell.kind === "full");
	const plain = full.filter((cell) => !report.verified[cell.proof!].footnotes?.length);
	expect(row("plain").count).toBe(plain.length);
	expect(row("footnoted").count).toBe(full.length - plain.length);
	expect(progress.proven).toBe(full.length);
	expect(row("plain").glyph).not.toBe(row("footnoted").glyph);
	expect(progress.hosts).toBe(hosts.length);
	expect(progress.rows.reduce((sum, row) => sum + row.count, 0)).toBe(progress.total);
	expect(progress.rows).toHaveLength(5);
	for (const row of progress.rows) expect(row.percentage).toMatch(/^\d+\.\d%$/);
	// QUIC header protection is a primitive, and the tables keep every row.
	const operations = report.sections.flatMap((s) => s.operations);
	expect(operations.filter((op) => op.id.startsWith("quic-header-protection/")).every((op) => op.primitive)).toBe(true);
	expect(sections.flatMap((s) => s.rows)).toHaveLength(operations.length);
	expect(operations.some((op) => !op.primitive)).toBe(true);
});

test("the summary splits each CPU's ✓s by whether they have a footnote", () => {
	for (const [i, host] of hosts.entries()) {
		const shown = sections.flatMap((s) => s.rows).map((r) => show(r.cells[i], host));
		const full = shown.filter((cell) => cell.kind === "full");
		for (const cell of full) {
			const footnoted = (report.verified[cell.proof!].footnotes ?? []).length > 0;
			expect(coverage(cell)).toBe(footnoted ? "footnoted" : "plain");
		}
		expect(counts(i).plain + counts(i).footnoted).toBe(full.length);
	}
	const heading = markdown().split("\n").find((line) => line.startsWith("| CPU |"))!;
	for (const [kind, label] of summaryColumns) {
		expect(heading).toContain(label);
		expect(hosts.some((_, i) => counts(i)[kind] > 0)).toBe(true);
	}
});

const run = (n: number): Run => ({ commit: `${n}`.repeat(40), date: `2026-12-0${n}`, url: `https://example.com/${n}` });
// What admin/replay_status.py says after a Sunday run and a night passed, then `failures` runs didn't.
const replay = (state: Replay["state"], failures: number): Replay => ({
	state,
	failures,
	passed: run(2),
	full: run(1),
	failed: failures ? run(2 + failures) : null,
});
const fresh = replay("fresh", 0);
const stale = replay("stale", 1);
const demoted = replay("demoted", 2);

// The reports as builds after those rechecks read them. One process renders them
// all, since a render's cost is checking the proof tree, which no recheck changes.
function rendered(states: Replay[]): Report[] {
	const dir = mkdtempSync(path.join(tmpdir(), "rind-replay-"));
	try {
		const replays = states.flatMap((state) => {
			const file = path.join(dir, `${state.state}.json`);
			writeFileSync(file, JSON.stringify(state));
			return ["--replay", file];
		});
		const lines = execFileSync("python3", ["admin/bench-report", "render", "--site", ...replays], { cwd: root, encoding: "utf8", maxBuffer: Number.POSITIVE_INFINITY });
		return lines.trimEnd().split("\n").map((line) => JSON.parse(line));
	} finally {
		rmSync(dir, { recursive: true });
	}
}

test("a stale recheck shows beside Rind's ✓ alone and links the run that didn't pass", () => {
	for (const p of proofs) {
		expect(show(p.index, hosts[0], stale).stale).toEqual(p.status === "full" ? run(3) : undefined);
		for (const state of [null, fresh, demoted]) expect(show(p.index, hosts[0], state).stale).toBeUndefined();
		// The mark itself stays until a second recheck doesn't pass.
		expect(show(p.index, hosts[0], stale).text).toBe(show(p.index, hosts[0], fresh).text);
	}
	for (const [index, proof] of report.verified.entries()) {
		expect(staleProof(index, stale)).toEqual(proof.library === "rind" && proof.status === "full" ? run(3) : undefined);
	}
	expect(freshness(stale)).toContain("[scheduled recheck](https://example.com/3)");
});

test("a Rind proof shows the last full replay commit", () => {
	for (const p of proofs) {
		const shown = show(p.index, hosts[0], fresh);
		expect(shown.replay).toEqual(p.status === "full" ? fresh.full : undefined);
		expect(show(p.index, hosts[0], { ...fresh, full: null }).replay).toBeUndefined();
	}
	for (const [index, p] of report.verified.entries()) {
		expect(fullReplay(index, stale)).toEqual(p.library === "rind" && p.status === "full" ? stale.full : undefined);
		expect(fullReplay(index, demoted)).toBeUndefined();
	}
});

test("replay failures keep audit pages and demote only Rind's ✓s after two failures", { timeout: 30000 }, () => {
	const others = (r: Report) => r.verified.filter((v) => v.library !== "rind");
	const rind = (r: Report) => r.verified.filter((v) => v.library === "rind").map((v) => v.status);
	const expectedPaths = auditPages.map(({ path }) => path);
	for (const slug of ["x25519-aarch64", "md5-any-architecture", "sha3-x86-64", "sha3-aarch64", "sha3-portable"]) {
		expect(expectedPaths).toContain(`/verified/${slug}`);
	}
	expect(others(report).some((v) => v.status === "full")).toBe(true);
	// The mark the aggregate pages give their proof totals.
	expect([null, fresh, stale, demoted].map((state) => provenGlyph(state))).toEqual(["✓", "✓", "✓", "?"]);
	const states = [fresh, stale, demoted];
	const reports = rendered(states);
	expect(reports.map((data) => data.replay)).toEqual(states);
	for (const [i, checked] of states.entries()) {
		const data = reports[i];
		expect(data.audits.map(({ slug }) => `/verified/${slug}`)).toEqual(expectedPaths);
		expect(others(data)).toEqual(others(report));
		expect(rind(data)).toEqual(rind(report).map((status) =>
			checked.state === "demoted" && status === "full" ? "assumed" : status));
		for (const audit of data.audits) {
			expect(data.verified[audit.index].id).toBe(proofId(audit.index));
			expect(benchmarkHref(audit.index, "", data)).toBe(`/verified/${audit.slug}`);
			const page = auditMarkdown(audit, data.replay);
			const firstParagraph = page.split("\n\n")[1];
			expect(page).toContain(checked.full!.commit);
			const mark = page.match(/^\*\*(\S+) · \d+ Lean axiom/m)?.[1];
			expect(mark).toBe(checked.state === "demoted" ? "?" : "✓" + audit.footnotes.map((f) => f.symbol).join(""));
			if (checked.failed) {
				expect(firstParagraph).toStartWith(`**${checked.state.toUpperCase()}.**`);
				expect(firstParagraph).toContain(checked.failed.url);
				expect(firstParagraph).toContain(checked.passed!.date);
				expect(firstParagraph).toContain(checked.passed!.commit);
			} else {
				expect(firstParagraph).not.toMatch(/STALE|DEMOTED/);
			}
		}
	}
});

test("the page says when the proofs last passed, and only what it knows", () => {
	expect(freshness(fresh)).toContain(`[passed](https://example.com/2) on 2026-12-02 at [\`222222222\`](https://github.com/kixel-ai/rind/commit/${"2".repeat(40)})`);
	expect(freshness(fresh)).toContain("HOL Light included, last [passed](https://example.com/1) on 2026-12-01");
	expect(freshness({ ...fresh, full: null })).toContain("No recent full recheck");
	expect(freshness({ ...demoted, passed: null, full: null })).toContain("None has passed recently.");
	expect(freshness(demoted)).toContain("[the latest](https://example.com/4)");
	expect(freshness(null)).not.toContain("passed");
	expect([null, fresh, stale, demoted].map((state) => warning(state) !== undefined)).toEqual([false, false, true, true]);
});

test("constant time has its own badge, apart from the proof mark", () => {
	const linux = hosts.findIndex((h) => h.os === "linux" && h.arch === "aarch64");
	const mac = hosts.findIndex((h) => h.os === "macos");
	expect(badgeFor("sha3-256/16KB", linux)).toMatchObject({ status: "proven", text: "CT proven" });
	// The same operation has a proof on the Mac, where nothing checks its timing.
	expect(report.hosts[mac].grid["sha3-256/16KB"].rind).toBeNumber();
	expect(badgeFor("sha3-256/16KB", mac)).toEqual({ ...badge(null), text: "CT unchecked" });
	expect(badgeFor("ed25519-verify", mac)).toMatchObject({ text: "no secret" });
	for (const [i, entry] of report.constant_time.entries.entries()) {
		const shown = badge(i);
		expect(shown.href === undefined).toBe(entry.status === "public");
		expect(shown.text).not.toMatch(/[✓?]/);
	}
});
