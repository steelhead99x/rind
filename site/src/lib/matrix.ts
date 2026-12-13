// Every measured operation must have exactly one row.
import { cpuName, proofId, report } from "./benchmarks";

// Only ship the data the visitor can explore, leaving the proof texts,
// compiler versions, build costs and gap decisions on the detailed pages.
export const matrix = {
	groups: report.sections.map(({ name, operations }) => ({
		name,
		families: Array.from(Map.groupBy(operations, (op) => op.family), ([label, ops]) => ({
			label,
			operations: ops.map(({ id, label }) => ({ id, label })),
		})),
	})),
	names: Object.fromEntries(report.libraries.map(({ id, name }) => [id, id === "rind" ? "Rind" : name])),
	hosts: report.hosts.map(({ name, cpu, date, libraries, times, proofs }) => ({
		name, cpu: cpuName(cpu), date, libraries, times, proofs,
	})),
	proofs: report.verified.map((v, i) => ({ status: v.status, href: `/verified#${proofId(i)}` })),
	marks: report.marks,
	bins: report.bins,
};
