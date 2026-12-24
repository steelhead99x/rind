import { expect, test } from "bun:test";
import { report } from "./benchmarks";
import { hosts, marks, progress, proofs, sections, show } from "./verified";

// A cell a proof covers shows that proof's mark, styled and labelled by its status.
test("a proof's cell shows its status's mark", () => {
	const statuses = new Set(proofs.filter((p) => !p.os).map((p) => p.status));
	expect(statuses.size).toBeGreaterThan(0);
	for (const status of statuses) {
		const n = proofs.findIndex((p) => p.status === status && !p.os);
		const shown = show(proofs[n].index, hosts[0]);
		expect(shown.kind).toBe(status);
		expect(shown.text).toBe(`${marks[status].glyph} ${n + 1}`);
		expect(shown.label).toStartWith(marks[status].meaning);
		expect(shown.title.includes("Not a ✓")).toBe(status !== "full");
	}
});

test("progress counts every timed primitive cell across benchmark hosts", () => {
	const counted = (id: string) => !id.startsWith("rustls-") && !id.startsWith("dit-per-call/");
	const cells = report.sections
		.flatMap((s) => s.operations.filter((op) => counted(op.id)))
		.flatMap((op) => report.hosts.map((h, i) => show(h.grid[op.id].rind, hosts[i]).kind));
	expect(progress.total).toBe(cells.filter((kind) => kind !== "untimed" && kind !== "refused").length);
	expect(progress.rows.find((row) => row.kind === "full")!.count).toBe(cells.filter((kind) => kind === "full").length);
	expect(progress.hosts).toBe(hosts.length);
	expect(progress.rows.reduce((sum, row) => sum + row.count, 0)).toBe(progress.total);
	expect(progress.rows).toHaveLength(4);
	for (const row of progress.rows) expect(row.percentage).toMatch(/^\d+\.\d%$/);
	// QUIC header protection is a primitive, and the tables keep every row.
	const operations = report.sections.flatMap((s) => s.operations);
	expect(operations.filter((op) => op.id.startsWith("quic-header-protection/")).every((op) => op.primitive)).toBe(true);
	expect(sections.flatMap((s) => s.rows)).toHaveLength(operations.length);
	expect(operations.some((op) => !op.primitive)).toBe(true);
});
