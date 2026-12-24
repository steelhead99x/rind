import { execFileSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { routes } from "./routes";

// Astro builds from site/, so the repository is its parent.
export const root = path.resolve(process.cwd(), "..");
if (!existsSync(path.join(root, "site", "package.json"))) {
	throw new Error(`run the site's build from site/, not ${process.cwd()}`);
}

// Canonical origin for Astro and every generated absolute URL.
export const origin = "https://rind.kixel.me";

// Where the repository's files are on GitHub, as the README links them.
export const repoUrl = "https://github.com/kixel-ai/rind";

// The repository files whose content the build shows, which the dev server
// watches so an edit to one reloads the page.
export const sources = [
	"README.md",
	"docs/benchmarks.md",
	"docs/migrating/guide.md",
	// What benchmarks.ts's report is rendered from.
	"admin/bench-report",
	"benchmarks/gaps.toml",
	"benchmarks/verified.toml",
	...readdirSync(path.join(root, "benchmarks/data")).map((f) => `benchmarks/data/${f}`),
	"admin/wordmark.svg",
	"admin/wordmark-light.svg",
	"admin/logo.png",
	...routes.flatMap((r) => [`${r.crate}/README.md`, `${r.crate}/Cargo.toml`]),
];

// One of `sources`'s bytes.
export function bytes(file: string): Buffer {
	if (!sources.includes(file)) throw new Error(`${file} is missing from src/lib/repo.ts's sources`);
	return readFileSync(path.join(root, file));
}

// Read one of `sources` as text.
export const read = (file: string): string => bytes(file).toString("utf8");

// The commit the build reads, which a page about unreleased code pins.
export const commit = execFileSync("git", ["rev-parse", "HEAD"], { cwd: root, encoding: "utf8" }).trim();
