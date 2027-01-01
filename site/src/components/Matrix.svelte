<script lang="ts">
	import { onMount } from "svelte";
	import type { Status } from "../lib/benchmarks";
	import type { matrix } from "../lib/matrix";

	const { groups, names, hosts, proofs, footnotes, marks, statusLabels, bins, stale, full }: typeof matrix = $props();
	const legendStatuses = ["full", "assumed", "partial"] as const;
	let ready = $state(false);
	onMount(() => { ready = true; });

	let cpu = $state(0);
	let host = $derived(hosts[cpu]);
	let expanded = $state<string[]>([]);

	function formatFootnotes(ids: readonly string[]) {
		if (!ids.length) return { syms: "", info: "" };
		const set = new Set(ids);
		const matched = footnotes.filter((f) => set.has(f.id));
		return {
			syms: matched.map((f) => f.symbol).join(""),
			info: matched.length ? ` (${matched.map((f) => `${f.symbol} ${f.short}`).join(", ")})` : "",
		};
	}

	// Proof coverage is for this CPU and OS. An absent proof differs from
	// a missing measurement, which contributes neither a time nor a grade.
	function measurement(id: string, lib: string) {
		const cell = host.times[id][host.libraries.indexOf(lib)];
		if (!cell) return null;
		const index = host.proofs[id]?.[lib];
		return { time: cell[0], bin: cell[1], ratio: cell[2], proof: index === undefined ? null : proofs[index] };
	}

	function summary(ops: { id: string }[], lib: string) {
		const cells = ops.map((o) => measurement(o.id, lib)).filter((c) => c !== null);
		if (!cells.length) return null;
		const ratio = Math.exp(cells.reduce((sum, c) => sum + Math.log(c.ratio), 0) / cells.length);
		const bin = bins.findIndex((b) => b.to === null || ratio <= b.to);
		let status: Status | null = null;
		if (cells.every((c) => c.proof?.status === "full")) status = "full";
		else if (cells.every((c) => c.proof?.status === "full" || c.proof?.status === "assumed")) status = "assumed";
		else if (cells.some((c) => c.proof)) status = "partial";
		const fns = status === "full" ? formatFootnotes(cells.flatMap((c) => c.proof?.footnotes ?? [])) : { syms: "", info: "" };
		return { ratio, bin, status, ...fns };
	}

	const sections = $derived(groups.map((g) => ({
		name: g.name,
		families: g.families.map((f) => ({
			label: f.label,
			operations: f.operations.filter((op) => op.id in host.times),
		})).filter((f) => f.operations.length),
	})).filter((g) => g.families.length));
</script>

{#snippet mark(status: Status | null, syms = "", info = "")}
	{#if status}
		<b class:partial={status === "partial"} title={`${marks[status].meaning}${info}`} aria-label={`${marks[status].meaning}${info}`}>{marks[status].glyph}{syms}</b>
	{/if}
{/snippet}

{#snippet recheck(lib: string, status: Status | null | undefined)}
	{#if lib === "rind" && status === "full" && stale}
		<a class="recheck" href={stale}>stale</a>
	{/if}
	{#if lib === "rind" && status === "full" && full}
		<a class="replay-sha" href={full.href} title="Last passing full replay">{full.sha}</a>
	{/if}
{/snippet}

<figure>
	<fieldset disabled={!ready}>
		<legend>Processor</legend>
		{#each hosts as h, i}
			<label>
				<input type="radio" name="processor" value={i} bind:group={cpu} />
				{h.cpu}
			</label>
		{/each}
	</fieldset>

	<figcaption>
		<div class="scale">
			1×
			<span aria-hidden="true">{#each bins as _, i}<i data-bin={i}></i>{/each}</span>
			over 8×
		</div>
		<span>Lower is better</span>
		<span class="hint">Scroll for more libraries →</span>
		<div class="legend">
			{#each legendStatuses as status}<span>{@render mark(status)} {statusLabels[status]}</span>{/each}
		</div>
		<span>– No measurement</span>
	</figcaption>

	<div class="scroll">
		<table aria-label={`Median time relative to the fastest on ${host.cpu}, lower is better`}>
			<thead>
				<tr>
					<th scope="col">Algorithm</th>
					{#each host.libraries as lib}
						<th scope="col" class:rind={lib === "rind"}>{names[lib]}</th>
					{/each}
				</tr>
			</thead>
			{#each sections as section (section.name)}
				<tbody>
					<tr><th class="category" colspan={host.libraries.length + 1}><span>{section.name}</span></th></tr>
					{#each section.families as family (family.label)}
						{@const open = expanded.includes(family.label)}
						<tr class="family">
							<th scope="row">
								<button type="button" disabled={!ready} aria-expanded={open}
									onclick={() => expanded = open ? expanded.filter((l) => l !== family.label) : [...expanded, family.label]}>
									<svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true">
										<path d="m6 3 5 5-5 5" fill="none" stroke="currentColor" stroke-width="1.8" />
									</svg>
									{family.label}
								</button>
							</th>
							{#each host.libraries as lib}
								{@const score = summary(family.operations, lib)}
								<td>
									{#if score}
										<span class="score" data-bin={score.bin}>
											{score.ratio.toFixed(2)}× {@render mark(score.status, score.syms, score.info)} {@render recheck(lib, score.status)}
										</span>
									{:else}–{/if}
								</td>
							{/each}
						</tr>
						{#if open}
							{#each family.operations as op (op.id)}
								<tr class="operation">
									<th scope="row">{op.label}</th>
									{#each host.libraries as lib}
										{@const cell = measurement(op.id, lib)}
										<td>
											{#if cell}
												<span class="time" title={`${cell.ratio.toFixed(2)}×`} data-bin={cell.bin}>
													{cell.time}
													{#if cell.proof}
														{@const fn = cell.proof.status === "full" ? formatFootnotes(cell.proof.footnotes) : { syms: "", info: "" }}
														<a href={cell.proof.href} aria-label={`${op.label}, ${names[lib]}, ${marks[cell.proof.status].meaning}${fn.info}. See proof`}>
															{@render mark(cell.proof.status, fn.syms, fn.info)}
														</a>
													{/if}
													{@render recheck(lib, cell.proof?.status)}
												</span>
											{:else}–{/if}
										</td>
									{/each}
								</tr>
							{/each}
						{/if}
					{/each}
				</tbody>
			{/each}
		</table>
	</div>
	<small>
		Measured {host.date} on {host.cpu}. Expand a row for individual timings.
		Each score is the geometric mean of time relative to the fastest implementation for each operation and size.
		A ✓ covers every measurement in the cell; superscripts ({footnotes.map((f) => `${f.symbol} ${f.short}`).join(" · ")}) link to <a href="/foundations">verbatim axioms</a>.
		<a href={`/benchmarks?cpu=${host.name}`}>See this CPU’s report</a>
	</small>
</figure>

<style>
	figure { margin: 1.6rem 0 0; }
	fieldset {
		display: flex;
		flex-wrap: wrap;
		background: var(--surface);
		border-radius: 0.75rem;
		margin: 0;
		padding: 0.32rem;
		gap: 0.25rem;
		min-width: 0;
		border: 0;
	}
	input, legend {
		position: absolute;
		clip-path: inset(50%);
		width: 1px;
		height: 1px;
	}
	label {
		flex: auto;
		text-align: center;
		padding: 0.55rem 0.75rem;
		border-radius: 0.5rem;
		font-size: 0.94rem;
		color: var(--muted);
		font-weight: 550;
		cursor: pointer;
	}
	label:hover { color: var(--accent); }
	label:has(:checked) { color: var(--bg); background: var(--fg); }
	label:has(:focus-visible) { outline: 2px solid var(--accent); outline-offset: 1px; }
	figcaption, figcaption span, .scale, .score, .time, button {
		display: flex;
		align-items: center;
		justify-content: center;
		gap: 0.36rem;
	}
	figcaption {
		font-size: 0.88rem;
		flex-wrap: wrap;
		justify-content: flex-start;
		gap: 0.7rem 1.5rem;
		color: var(--muted);
		margin: 1.4rem 0 0.8rem;
	}
	.hint { display: none; }
	.scale span { gap: 2px; }
	i { width: 1rem; height: 0.72rem; border-radius: 2px; }
	[data-bin="0"] { --tone: #81da89; }
	[data-bin="1"] { --tone: #b3e88d; }
	[data-bin="2"] { --tone: #daeb8f; }
	[data-bin="3"] { --tone: #f8e38b; }
	[data-bin="4"] { --tone: #ffbc78; }
	[data-bin="5"] { --tone: #ff9978; }
	[data-bin="6"] { --tone: #fb7b77; }
	i, .score { background: var(--tone); color: #10291c; }
	b { font: 700 1.02rem/1 system-ui, sans-serif; }
	/* Some system fonts render ◐ at half the height of a check. */
	b.partial {
		font-size: 0;
		width: 0.58rem;
		height: 0.58rem;
		border: 1px solid;
		border-radius: 50%;
		background: linear-gradient(to right, currentColor 50%, transparent 50%);
	}
	figcaption b { color: var(--fg); }
	.score a { color: inherit; }
	.score, .time { flex-wrap: wrap; }
	.replay-sha { flex-basis: 100%; justify-content: center; font: 0.75rem var(--mono); }
	.time a { display: inline-flex; text-decoration: none; }
	.time a:hover { transform: scale(1.18); }
	button {
		font: inherit;
		font-weight: 600;
		color: var(--accent);
		background: none;
		cursor: pointer;
		padding: 0;
		border: 0;
	}
	.legend {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: 0.7rem 1.5rem;
		margin-left: auto;
	}
	button:hover { text-decoration: underline; text-underline-offset: 3px; }
	table {
		width: 100%;
		min-width: 60rem;
		border-spacing: 0;
		table-layout: fixed;
		line-height: 1.24;
		font-size: 0.88rem;
	}
	th { font-weight: 580; }
	thead th {
		position: sticky;
		z-index: 2;
		top: 0;
		padding: 0.8rem 0.35rem;
		background: var(--bg);
		border-block: 1px solid var(--border);
	}
	th:first-child { width: 12rem; text-align: left; }
	.rind { background: var(--fg); color: var(--bg); font-weight: 700; }
	.category {
		color: var(--accent);
		text-transform: uppercase;
		letter-spacing: 0.08em;
		font: 600 0.73rem var(--mono);
		padding: 1.1rem 0 0.45rem;
	}
	.category span { position: sticky; left: 0; }
	.family button {
		width: 100%;
		justify-content: flex-start;
		text-align: left;
		color: var(--fg);
		padding-block: 0.53rem;
		letter-spacing: -0.025em;
	}
	svg { color: var(--muted); flex: none; }
	button[aria-expanded="true"] svg { transform: rotate(90deg); }
	.family:hover, .operation:hover { background: var(--surface); }
	td {
		text-align: center;
		padding: 0.15rem;
		font-variant-numeric: tabular-nums;
		color: var(--muted);
		white-space: nowrap;
	}
	.score {
		padding: 0.49rem 0;
		border-radius: 0.32rem;
		font-weight: 570;
	}
	.operation { font-size: 0.8rem; }
	.operation th {
		padding: 0.58rem 0.4rem 0.58rem 1.2rem;
		color: var(--muted);
		font-weight: 450;
	}
	.operation th, .operation td { border-bottom: 1px solid var(--border); }
	.time { color: var(--fg); }
	.time::before {
		content: "";
		background: var(--tone);
		width: 0.4rem;
		height: 0.4rem;
		border-radius: 50%;
	}
	small { display: block; color: var(--muted); margin-top: 1.4rem; max-width: 84ch; }
	@media (max-width: 75rem) {
		.hint { display: inline; }
		.scroll {
			overflow: auto;
			max-height: 76svh;
			scroll-padding-top: 4rem;
			border-bottom: 1px solid var(--border);
		}
		th[scope="row"], thead th:first-child {
			position: sticky;
			left: 0;
			background: var(--bg);
			box-shadow: 1px 0 var(--border);
		}
		thead th:first-child { z-index: 3; }
		button:focus-visible { outline-offset: -2px; }
	}
	@media (max-width: 48rem) {
		label { font-size: 0.82rem; padding-inline: 0.38rem; }
		figcaption { gap: 0.5rem 1rem; font-size: 0.8rem; }
		.legend { margin-left: 0; gap: 0.5rem 1rem; }
		th:first-child { width: 8rem; }
		.family button { font-size: 0.8rem; overflow-wrap: anywhere; gap: 0.1rem; }
		.operation th { padding-left: 0.25rem; overflow-wrap: anywhere; }
		table { min-width: 55rem; }
	}
</style>
