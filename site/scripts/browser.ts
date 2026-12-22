// Loads each built page in headless Chrome under its Content-Security-Policy
// and fails if the policy refuses anything, a request fails, or a copy button
// does not put its code block on the clipboard.
import path from "node:path";
import { cpus, libraries, report } from "../src/lib/benchmarks";
import { pages } from "../src/lib/pages";

const dist = path.resolve("dist");
const server = Bun.serve({
	hostname: "127.0.0.1",
	port: 0,
	async fetch(req) {
		const { pathname } = new URL(req.url);
		const name = pathname === "/" ? "/index.html" : pathname;
		for (const file of [name, `${name}.html`]) {
			const body = Bun.file(path.join(dist, path.normalize(file)));
			if (await body.exists()) return new Response(body);
		}
		return new Response("not found", { status: 404 });
	},
});

// Spawn a fresh Chrome, never one already running with remote debugging, such
// as a signed-in browser. Its sandbox guards against hostile pages, but this
// page comes from the checkout whose code the build already ran, and Nix's
// Chromium cannot sandbox itself where Ubuntu's AppArmor denies it user
// namespaces.
const view = new Bun.WebView({ backend: { type: "chrome", url: false, argv: ["--no-sandbox"] } });
const errors: string[] = [];
// The page whose requests the network listeners are seeing.
let current = "about:blank";

// The longest one step may take. On a host loaded four times over its cores,
// loading the 2.4 MB benchmarks page took up to 31 s and a copy button
// hydrated after more than 5 s, so a stall fails within a minute with room
// for a slow host.
const deadline = 45_000;

// Let a responsive page report missing elements or hydration before the
// WebView deadline, so the check still reads its policy violations.
const pageWait = deadline - 5_000;

// A step that never finished or left the tab unusable ends the whole check.
class Stall extends Error {}

// Bun.WebView can leave calls pending after the renderer crashes or its main
// thread stops responding. Each step races a deadline and Chrome's crash event.
// See UPSTREAM.md, "Bun.WebView leaves calls pending".
let crash: Stall | undefined;
let interrupt = (_: Stall) => {};
view.addEventListener("Inspector.targetCrashed", () => {
	crash = new Stall("Chrome's renderer crashed");
	interrupt(crash);
});

// Wait on one step, failing within the deadline or once the renderer crashes,
// naming what it waited on.
async function step<T>(what: string, run: () => Promise<T>): Promise<T> {
	if (crash) throw crash;
	let timer: ReturnType<typeof setTimeout> | undefined;
	try {
		return await Promise.race([
			run(),
			new Promise<never>((_, reject) => {
				timer = setTimeout(() => reject(new Stall(`${what}: no answer within ${deadline / 1000} s`)), deadline);
				interrupt = (e) => reject(new Stall(`${what}: ${e.message}`));
			}),
		]);
	} finally {
		clearTimeout(timer);
		interrupt = () => {};
	}
}

// The WebView's waiting calls, each one bounded by `step`. `what` names an
// evaluation that waits on the page, such as for its scripts to hydrate.
const tab = {
	navigate: (url: string) => step(`loading ${url}`, () => view.navigate(url)),
	evaluate: (code: string, what = `evaluating ${code.split("\n")[0].slice(0, 80)}`) => step(what, () => view.evaluate(code)),
	scrollTo: (selector: string) => step(`scrolling to ${selector}`, () => view.scrollTo(selector, { timeout: pageWait })),
	click: (selector: string) => step(`clicking ${selector}`, () => view.click(selector, { timeout: pageWait })),
	cdp: (method: string, params?: object) => step(`Chrome's ${method}`, () => view.cdp(method, params)),
};

// Click one copy button and check that it put `expected` on the clipboard.
async function copies(button: string, expected: string) {
	// The button appears once its island hydrates, which the policy must allow.
	await tab.scrollTo(button);
	// Watch the label from before the click: the button resets it to "Copy" two
	// seconds after, so a check that starts late would miss the result.
	await tab.evaluate(`void (window.__label = new Promise((resolve) => {
		const button = document.querySelector(${JSON.stringify(button)});
		const observer = new MutationObserver(() => {
			if (button.textContent === "Copy") return;
			observer.disconnect();
			resolve(button.textContent);
		});
		observer.observe(button, { childList: true, characterData: true, subtree: true });
	}))`);
	// Empty the clipboard first, so what it holds after is this click's doing.
	await tab.evaluate(`navigator.clipboard.writeText("")`);
	await tab.click(button);
	const label = await tab.evaluate(
		`Promise.race([window.__label, new Promise(resolve => setTimeout(resolve, ${pageWait}, "Copy"))])`,
		`${button}'s label changing`,
	);
	if (label !== "Copied") throw new Error(`${button} says "${label}"`);
	const copied = await tab.evaluate("navigator.clipboard.readText()");
	if (copied !== expected) throw new Error(`${button} copied ${JSON.stringify(copied)}, not ${JSON.stringify(expected)}`);
}

// Every visible copy button must copy the code beside it.
async function copiesAll(scope = "") {
	const blocks = (await tab.evaluate(`[...document.querySelectorAll("${scope} .code pre")].map((pre, i) => {
		pre.parentElement.dataset.copy = i;
		return pre.textContent;
	})`)) as string[];
	for (const [i, text] of blocks.entries()) await copies(`${scope} [data-copy="${i}"] button`, text);
}

async function adapters() {
	for (const name of ["ring", "aws-lc-rs", "rustls", "rcgen"]) {
		const label = `label:has(input[name="adapter"][value="${name}"])`;
		await tab.scrollTo(label);
		await tab.click(label);
		const shown = (await tab.evaluate(`[...document.querySelectorAll("fieldset section")]
			.filter(panel => panel.offsetWidth)
			.map(panel => [panel.querySelector("a").pathname, panel.querySelector("code[data-lang=toml]").textContent])`)) as string[][];
		if (shown.length !== 1 || shown[0][0] !== `/from/${name}`) throw new Error(`wrong guide for ${name}`);
		const deps = Bun.TOML.parse(shown[0][1]) as Record<string, { package?: string }>;
		const crate = `rind-${name}`;
		if (!(crate in deps) && deps[name]?.package !== crate) throw new Error(`missing ${crate} in Cargo.toml`);
		await copiesAll(`fieldset section[aria-label='${name}']`);
	}
}

// Astro drops the island's `ssr` attribute once the controls are interactive.
const hydrated = `new Promise((resolve, reject) => {
	const observer = new MutationObserver(() => done());
	const timer = setTimeout(() => {
		observer.disconnect();
		reject(new Error("the picker never hydrated"));
	}, ${pageWait});
	const done = () => {
		if (document.querySelector("astro-island[ssr]")) return;
		clearTimeout(timer);
		observer.disconnect();
		resolve(true);
	};
	observer.observe(document, { attributes: true, subtree: true });
	done();
})`;

// Open the matrix on each CPU and check every displayed time and proof mark
// against the original report, including missing measurements and OS limits.
async function timings() {
	await tab.evaluate(hydrated, "the comparison hydrating");
	for (const id of ["proofs", "benchmarks"]) {
		const link = `nav[aria-label="Main"] a[href="#${id}"]`;
		await tab.scrollTo(link);
		await tab.click(link);
		if (await tab.evaluate("document.querySelector(':target')?.id") !== id) throw new Error(`no jump to ${id}`);
	}
	const read = (selector: string) => tab.evaluate(`Array.from(document.querySelectorAll("${selector}"), row =>
		Array.from(row.cells, c => c.textContent.trim().replace(/\\s+/g, " ")))`) as Promise<string[][]>;
	const compare = (row: string[], expected: string[]) => {
		if (JSON.stringify(row) !== JSON.stringify(expected)) {
			throw new Error(`matrix shows ${JSON.stringify(row)}, expected ${JSON.stringify(expected)}`);
		}
	};
	const button = "figure figcaption button";
	const operations = report.sections.flatMap((s) => s.operations);
	for (const [i, host] of report.hosts.entries()) {
		await tab.evaluate(`document.querySelectorAll("figure input[name=processor]")[${i}].click()`);
		const families = await read("figure tr.family");
		const timed = operations.filter((o) => o.id in host.times);
		compare(families.map((row) => row[0]), [...new Set(timed.map((o) => o.family))]);
		// Changing CPUs should keep comparable columns in the same place.
		const [header] = await read("figure thead tr");
		const visible = report.libraries.filter((l) => host.libraries.includes(l.id));
		compare(header, ["Algorithm", ...visible.map(({ id, name }) => id === "rind" ? "Rind" : name)]);
		// Calculate the mean independently from the product.
		const first = timed.filter((o) => o.family === timed[0].family);
		const [family] = families;
		const ratios = first.flatMap((o) => {
			const time = host.times[o.id][host.libraries.indexOf("rind")];
			return time ? [time[2]] : [];
		});
		const mean = Math.pow(ratios.reduce((a, b) => a * b, 1), 1 / ratios.length);
		compare([family[0], family[1 + host.libraries.indexOf("rind")].split(" ")[0]], [first[0].family, mean.toFixed(2) + "×"]);
		await tab.evaluate('document.querySelector("figure tr.family button").click()');
		if ((await read("figure tr.operation")).length !== first.length) throw new Error(`wrong ${first[0].family} rows`);
		await tab.evaluate(`document.querySelector("${button}").click()`);
		const rows = await read("figure tr.operation");
		const expected = timed.map((o) => [o.label, ...host.libraries.map((id, index) => {
			const time = host.times[o.id][index];
			if (!time) return "–";
			const proof = host.proofs[o.id]?.[id];
			return time[0] + (proof === undefined ? "" : " " + report.marks[report.verified[proof].status].glyph);
		})]);
		if (rows.length !== expected.length) throw new Error(`${host.cpu} shows ${rows.length} of ${expected.length} rows`);
		rows.sort();
		expected.sort().forEach((row, index) => compare(rows[index], row));
		await tab.evaluate(`document.querySelector("${button}").click()`);
		if ((await read("figure tr.operation")).length) throw new Error("timings remained expanded");
	}
}

// The benchmarks page shows the view its address links, and a pick rewrites
// the address: only the picked CPU's view, and only the picked libraries'
// columns, are displayed.
async function picks(base: string) {
	const [first, second] = report.hosts.map((h) => h.name);
	const shown = ["rind", "aws-lc-rs"];
	const more = [...shown, "ring"];
	const query = (ids: string[]) => libraries.map((l) => l.id).filter((id) => ids.includes(id)).join(",");
	const selection = (cpu: string, ids: string[]) => {
		const host = report.hosts.find((h) => h.name === cpu);
		if (!host) throw new Error(`unknown benchmark host ${cpu}`);
		return { views: [`view-${cpu}`], libs: host.libraries.filter((id) => ids.includes(id)), search: `?cpu=${cpu}&libs=${query(ids)}` };
	};
	for (const id of more) if (!libraries.some((l) => l.id === id)) throw new Error(`the benchmarks page has no library ${id}`);
	const displayed = `({
		views: [...document.querySelectorAll(".view")].filter((v) => getComputedStyle(v).display !== "none").map((v) => v.id),
		libs: [...new Set([...document.querySelectorAll(".view th[data-lib]")]
			.filter((th) => th.offsetParent !== null).map((th) => th.dataset.lib))],
		search: location.search,
	})`;
	const expect = async (want: { views: string[]; libs: string[]; search: string }) => {
		const got = await tab.evaluate(displayed);
		if (JSON.stringify(got) !== JSON.stringify(want)) {
			throw new Error(`the benchmarks page shows ${JSON.stringify(got)}, not ${JSON.stringify(want)}`);
		}
	};
	await tab.navigate(`${base}?cpu=${first}&libs=${query(shown)}`);
	await tab.evaluate(hydrated, "the picker hydrating");
	await expect(selection(first, shown));
	// Back within the page restores the controls with the address: an in-page
	// link pushes an entry, a pick rewrites that entry, and Back returns to the
	// earlier one.
	await tab.evaluate(`location.hash = "times"`);
	await tab.scrollTo(`#cpu-${second}`);
	await tab.click(`#cpu-${second}`);
	await expect(selection(second, shown));
	await tab.evaluate(`new Promise((resolve) => {
		addEventListener("popstate", () => setTimeout(resolve, 100), { once: true });
		history.back();
	})`, "popstate after history.back()");
	await expect(selection(first, shown));
	await tab.scrollTo(`#cpu-${second}`);
	await tab.click(`#cpu-${second}`);
	await expect(selection(second, shown));
	await tab.scrollTo("#lib-ring");
	await tab.click("#lib-ring");
	await expect(selection(second, more));

	// A gap's place picks its CPU in place, keeping the libraries.
	const id = await tab.evaluate(
		`[...document.querySelectorAll(".gaps label.place")].map((l) => l.htmlFor.slice(4)).find((c) => c !== ${JSON.stringify(second)})`,
	);
	const target = cpus.find((c) => c.id === id);
	if (!target || target.kind === "all") throw new Error(`the benchmarks page's gaps name no CPU but ${second}`);
	const timed = (target.kind === "host" ? target.host : target.tier).libraries.filter((l) => more.includes(l));
	const place = `.gaps label[for="cpu-${target.id}"]`;
	await tab.scrollTo(place);
	await tab.click(place);
	await expect({ views: [`view-${target.id}`], libs: timed, search: `?cpu=${target.id}&libs=${query(more)}` });
	// And from the keyboard: Enter on the place picks it again after another pick.
	await tab.click(`#cpu-${second}`);
	await tab.evaluate(`document.querySelector(${JSON.stringify(place)}).focus()`);
	await tab.cdp("Input.dispatchKeyEvent", { type: "keyDown", key: "Enter", code: "Enter", windowsVirtualKeyCode: 13 });
	await tab.cdp("Input.dispatchKeyEvent", { type: "keyUp", key: "Enter", code: "Enter", windowsVirtualKeyCode: 13 });
	await expect({ views: [`view-${target.id}`], libs: timed, search: `?cpu=${target.id}&libs=${query(more)}` });
	const name = await tab.evaluate(`document.querySelector("#cpu-${target.id}").getAttribute("aria-label")`);
	if (typeof name !== "string" || name.length === 0) throw new Error(`#cpu-${target.id} has no accessible name of its own`);

	// With JavaScript off, the CSS alone shows what the inputs pick.
	// WebView's click waits on the page's scripts, so these click through
	// Chrome's input events instead.
	const press = async (selector: string) => {
		await tab.scrollTo(selector);
		const [x, y] = (await tab.evaluate(
			`(() => { const r = document.querySelector(${JSON.stringify(selector)}).getBoundingClientRect(); return [r.x + r.width / 2, r.y + r.height / 2]; })()`,
		)) as [number, number];
		for (const type of ["mousePressed", "mouseReleased"]) {
			await tab.cdp("Input.dispatchMouseEvent", { type, x, y, button: "left", clickCount: 1 });
		}
	};
	await tab.cdp("Emulation.setScriptExecutionDisabled", { value: true });
	try {
		await tab.navigate(base);
		await press(place);
		await press("#lib-ring");
		const libs = (target.kind === "host" ? target.host : target.tier).libraries.filter((l) => l !== "ring");
		await expect({ views: [`view-${target.id}`], libs, search: "" });
	} catch (error) {
		// A stalled tab cannot acknowledge a restore. Keep the original
		// failing step instead of spending its deadline on cleanup.
		if (!(error instanceof Stall)) {
			try {
				await tab.cdp("Emulation.setScriptExecutionDisabled", { value: false });
			} catch (restoreError) {
				// The tab may still have scripts disabled. Stop with both errors.
				const message = restoreError instanceof Error ? restoreError.message : String(restoreError);
				throw new Stall(`${message}; restoring scripts after: ${String(error)}`, { cause: restoreError });
			}
		}
		throw error;
	}
	await tab.cdp("Emulation.setScriptExecutionDisabled", { value: false });

	// A list naming no library the page has, such as a renamed one, shows them all.
	await tab.navigate(`${base}?cpu=${first}&libs=renamed`);
	await tab.evaluate(hydrated, "the picker hydrating");
	const host = cpus.find((c) => c.id === first);
	if (host?.kind !== "host") throw new Error(`${first} is not a host`);
	await expect({ views: [`view-${first}`], libs: host.host.libraries, search: `?cpu=${first}` });

	// An id a CPU had before, such as a tier keyed by its label, opens it now.
	const renamed = cpus.find((c) => c.aliases?.length);
	if (!renamed || renamed.kind !== "tier") throw new Error("the benchmarks page has no tier with an earlier id");
	await tab.navigate(`${base}?cpu=${renamed.aliases?.[0]}`);
	await tab.evaluate(hydrated, "the CPU alias picker hydrating");
	await expect({ views: [`view-${renamed.id}`], libs: renamed.tier.libraries, search: `?cpu=${renamed.id}` });
}

try {
	await tab.navigate("about:blank");
	// Recorded by a script the policy does not govern, before the page's own.
	await tab.cdp("Page.enable");
	await tab.cdp("Page.addScriptToEvaluateOnNewDocument", {
		source: `window.__violations = [];
			document.addEventListener("securitypolicyviolation", (e) =>
				window.__violations.push(e.effectiveDirective + " refused " + (e.blockedURI || "inline code")));`,
	});
	// Every request a page makes must succeed, so a missing image or chunk fails too.
	await tab.cdp("Network.enable");
	view.addEventListener("Network.responseReceived", (e) => {
		const { response } = (e as MessageEvent).data;
		if (response.status >= 400) errors.push(`${current}: ${response.url} returned ${response.status}`);
	});
	const urls = new Map<string, string>();
	// The policy's hashes would also admit a third-party script carrying a matching
	// `integrity`, so every request, each redirect included, must stay on the site.
	view.addEventListener("Network.requestWillBeSent", (e) => {
		const { requestId, request } = (e as MessageEvent).data;
		urls.set(requestId, request.url);
		const url = new URL(request.url);
		if (url.protocol !== "data:" && url.origin !== server.url.origin) {
			errors.push(`${current}: ${request.url} loads from a third party`);
		}
	});
	view.addEventListener("Network.loadingFailed", (e) => {
		const { requestId, errorText, blockedReason, canceled } = (e as MessageEvent).data;
		// Chrome cancels a request it stops needing, such as the <img> fallback of
		// a <picture> whose <source> matched once styles were known; a missing
		// file still fails above, with its status.
		if (canceled && !blockedReason) return;
		errors.push(`${current}: ${urls.get(requestId)} failed: ${blockedReason ?? errorText}`);
	});
	await tab.cdp("Browser.grantPermissions", {
		origin: server.url.origin,
		permissions: ["clipboardReadWrite", "clipboardSanitizedWrite"],
	});

	// Each page in both colour schemes, since a <picture> requests only the
	// variant whose media query matches.
	for (const scheme of ["light", "dark"]) {
		await tab.cdp("Emulation.setEmulatedMedia", { features: [{ name: "prefers-color-scheme", value: scheme }] });
		for (const page of pages) {
			current = `${page.path} (${scheme})`;
			await tab.navigate(new URL(page.path, server.url).href);
			try {
				// The buttons once, in the first scheme: they draw nothing a scheme changes.
				if (page.path === "/") {
					await timings();
					if (scheme === "light") await adapters();
				} else if (scheme === "light") await copiesAll();
				if (page.path === "/benchmarks") await picks(new URL(page.path, server.url).href);
			} catch (e) {
				if (e instanceof Stall) throw e;
				errors.push(`${current}: ${e instanceof Error ? e.message : e}`);
			}
			for (const v of (await tab.evaluate("window.__violations")) as string[]) {
				errors.push(`${current}: the Content-Security-Policy's ${v}`);
			}
		}
	}
} catch (e) {
	if (!(e instanceof Stall)) throw e;
	errors.push(`${current}: ${e.message}`);
} finally {
	view.close();
	server.stop(true);
}

if (errors.length > 0) {
	for (const e of errors) console.error(`error: ${e}`);
	// Exit now, not once Bun.WebView's calls left waiting on a stalled page settle.
	process.exit(1);
}
console.log(
	`site: ${pages.length} page(s) load in both colour schemes under their policy, each copy button copies its block, the homepage matches the benchmark report, and the benchmarks page shows what its address and picks name`,
);
