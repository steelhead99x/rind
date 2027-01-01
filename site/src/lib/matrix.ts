// Every measured operation must have exactly one row.
import { commitUrl, cpuName, proofHref, report } from "./benchmarks";
import { staleRun } from "./replay";
import { statusLabels } from "./verified";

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
	proofs: report.verified.map((v, i) => ({
		status: v.status,
		href: proofHref(i),
		footnotes: v.status === "full" ? (v.footnotes ?? []) : [],
	})),
	footnotes: report.footnotes.map(({ id, symbol, short }) => ({ id, symbol, short })),
	marks: report.marks,
	stale: staleRun(report.replay)?.url,
	full: report.replay?.full ? { sha: report.replay.full.commit.slice(0, 9), href: commitUrl(report.replay.full.commit) } : undefined,
	statusLabels,
	bins: report.bins,
};
