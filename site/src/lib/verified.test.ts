import { expect, test } from "bun:test";
import { hosts, marks, proofs, show } from "./verified";

// A cell a proof covers shows that proof's mark, styled and labelled by its status.
test("a proof's cell shows its status's mark", () => {
	for (const status of ["full", "assumed", "partial"] as const) {
		const i = proofs.findIndex((p) => p.status === status && !p.os);
		expect(i).toBeGreaterThanOrEqual(0);
		const shown = show(i, hosts[0], "rind");
		expect(shown.kind).toBe(status);
		expect(shown.text).toBe(`${marks[status].glyph} ${i + 1}`);
		expect(shown.label).toStartWith(marks[status].meaning);
		expect(shown.title.includes("Not a ✓")).toBe(status !== "full");
	}
});
