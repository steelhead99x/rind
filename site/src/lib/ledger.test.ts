import { expect, test } from "bun:test";
import { ledgerPages } from "./ledger";
import { hrefs, lex } from "./markdown";
import { pages, twin } from "./pages";
import { rigor } from "./rigor";

test("rigor links the ledger and foundations in HTML and Markdown", () => {
	const [index, ...topics] = ledgerPages;
	const links = hrefs(lex(rigor.markdown()));
	expect(links).toContain(index.path);
	expect(links).toContain("/foundations");
	const contents = hrefs(lex(twin(index)));
	for (const topic of topics) {
		expect(pages).toContain(topic);
		expect(contents).toContain(`${topic.path}.md`);
		expect(twin(topic)).toContain("](/rigor/ledger.md)");
	}
	expect(topics.find((p) => p.path === "/rigor/x86_64")?.markdown()).toContain("Lean axioms grouped by source");
});
