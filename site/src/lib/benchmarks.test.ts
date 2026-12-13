import { expect, test } from "bun:test";
import { escapeCell, proofMark, report } from "./benchmarks";

// A pipe already escaped stays as it is; a bare one, or one after an escaped
// backslash, is escaped.
test("escapeCell escapes only bare pipes", () => {
	expect(escapeCell("a | b")).toBe("a \\| b");
	expect(escapeCell("a \\| b")).toBe("a \\| b");
	expect(escapeCell("a \\\\| b")).toBe("a \\\\\\| b");
});

// Every proof's status has a mark, and every one short of a ✓ says why.
test("each proof has a mark, and a note unless full", () => {
	for (const [i, v] of report.verified.entries()) {
		expect(proofMark(i).glyph).toBeTruthy();
		expect(v.note === undefined).toBe(v.status === "full");
	}
	expect(Object.values(report.marks).map((m) => m.glyph)).toEqual(["✓", "?", "◐"]);
});
