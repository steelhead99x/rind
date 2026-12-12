// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Every test that reports a skip, through [`super::skipped`] or, outside
//! this crate, a `skipped: ...` line of its own, is one `.config/nextest.toml`
//! shows the passing output of, since nextest hides it otherwise. A skip in
//! a helper counts for each test in its file that calls the helper. And no
//! test returns just after a CPU-feature or `SLOW_TESTS` check without one.

use std::path::{Path, PathBuf};

/// A function the scan is inside.
struct Function {
    name: String,
    test: bool,
    modules: Vec<String>,
    body: String,
    depth: usize,
}

enum Item {
    Module(String, usize),
    Function(usize),
}

/// What [`scan`] finds in a file.
struct Scan {
    functions: Vec<Function>,
    /// The function each skip is in.
    skips: Vec<usize>,
    /// Lines where a test returns after a check without reporting a skip.
    silent: Vec<usize>,
}

/// Text that gates a test on the CPU or `SLOW_TESTS`.
const GATES: [&str; 4] = ["::check()", "_feature_detected!", "SLOW_TESTS", "dit_on()"];

/// How many lines after a gate its `return` may come.
const GATE_LINES: usize = 4;

fn scan(text: &str) -> Scan {
    let mut functions: Vec<Function> = Vec::new();
    let mut skips = Vec::new();
    let mut silent = Vec::new();
    let mut open: Vec<Item> = Vec::new();
    // A `mod` or `fn` whose `{` is still to come, and the bracket nesting it
    // was named at, outside which a `;` ends a declaration without a body.
    let mut pending: Option<(bool, String, bool, usize)> = None;
    let mut saw_test = false;
    let mut depth = 0;
    let mut nesting = 0;
    let mut in_string = false;
    // Lines left in the latest gate's reach, and whether a skip followed it.
    let mut gate: Option<(usize, bool)> = None;
    for (number, line) in text.lines().enumerate() {
        let code = &strip(line, &mut in_string);
        let comment = line.trim_start().starts_with("//");
        if code.trim() == "#[test]" {
            saw_test = true;
        }
        if let Some(name) = after_keyword(code, "mod ").filter(|_| code.contains('{')) {
            pending = Some((false, name, false, nesting));
        }
        if let Some(name) = after_keyword(code, "fn ") {
            pending = Some((true, name, saw_test, nesting));
            saw_test = false;
        }
        let inner = open.iter().rev().find_map(|item| match item {
            Item::Function(i) => Some(*i),
            Item::Module(..) => None,
        });
        for item in &open {
            if let Item::Function(i) = item {
                functions[*i].body.push_str(line);
                functions[*i].body.push('\n');
            }
        }
        // Spelled apart so this file's own needles are not skips.
        let print = !comment && line.contains(concat!("\"skipped", ": "));
        let skip = (calls(code, "skipped") || print) && !code.contains("fn skipped");
        if skip {
            skips.push(inner.expect("a skip outside any function"));
        }
        if inner.is_some_and(|i| functions[i].test) {
            if !comment && GATES.iter().any(|g| line.contains(g)) {
                gate = Some((GATE_LINES, false));
            }
            if let Some((_, skipped)) = &mut gate {
                *skipped |= skip;
                if !*skipped && has_word(code, "return") {
                    silent.push(number + 1);
                }
            }
        }
        gate = gate.and_then(|(left, skipped)| left.checked_sub(1).map(|left| (left, skipped)));
        for c in code.chars() {
            match c {
                '{' => {
                    depth += 1;
                    if let Some((function, name, test, _)) = pending.take() {
                        if function {
                            let modules = open
                                .iter()
                                .filter_map(|item| match item {
                                    Item::Module(name, _) => Some(name.clone()),
                                    Item::Function(_) => None,
                                })
                                .collect();
                            open.push(Item::Function(functions.len()));
                            functions.push(Function {
                                name,
                                test,
                                modules,
                                body: String::new(),
                                depth,
                            });
                        } else {
                            open.push(Item::Module(name, depth));
                        }
                    }
                }
                '}' => {
                    let closes = match open.last() {
                        Some(Item::Module(_, d)) => *d == depth,
                        Some(Item::Function(i)) => functions[*i].depth == depth,
                        None => false,
                    };
                    if closes {
                        open.pop();
                    }
                    depth -= 1;
                }
                '(' | '[' => nesting += 1,
                ')' | ']' => nesting -= 1,
                ';' if pending.as_ref().is_some_and(|p| p.3 == nesting) => pending = None,
                _ => {}
            }
        }
    }
    Scan {
        functions,
        skips,
        silent,
    }
}

/// `line` without its comment or the contents of its string and character
/// literals, whose braces would miscount; `in_string` carries a string
/// across lines.
fn strip(line: &str, in_string: &mut bool) -> String {
    let mut code = String::new();
    let mut chars = line.chars().peekable();
    while let Some(c) = chars.next() {
        if *in_string {
            match c {
                '\\' => {
                    chars.next();
                }
                '"' => {
                    *in_string = false;
                    code.push(c);
                }
                _ => {}
            }
            continue;
        }
        match c {
            '"' => *in_string = true,
            '/' if chars.peek() == Some(&'/') => break,
            // A character literal, not a lifetime: `'x'` or `'\x'`.
            '\'' => {
                let rest: Vec<char> = chars.clone().take(3).collect();
                let len = match rest[..] {
                    ['\\', _, '\'', ..] => Some(3),
                    [_, '\'', ..] => Some(2),
                    _ => None,
                };
                if let Some(len) = len {
                    chars.nth(len - 1);
                    code.push_str("' '");
                    continue;
                }
            }
            _ => {}
        }
        code.push(c);
    }
    code
}

/// The byte offsets where `word` starts a word in `code`.
fn word_starts<'a>(code: &'a str, word: &'a str) -> impl Iterator<Item = usize> + 'a {
    code.match_indices(word).map(|(at, _)| at).filter(|at| {
        code[..*at]
            .chars()
            .next_back()
            .is_none_or(|c| !c.is_alphanumeric() && c != '_')
    })
}

/// Whether `code` holds `word` as a whole word.
fn has_word(code: &str, word: &str) -> bool {
    word_starts(code, word).any(|at| {
        code[at + word.len()..]
            .chars()
            .next()
            .is_none_or(|c| !c.is_alphanumeric() && c != '_')
    })
}

/// Whether `code` calls the function `name`, not a method of that name.
fn calls(code: &str, name: &str) -> bool {
    word_starts(code, name).any(|at| {
        let rest = &code[at + name.len()..];
        let method = code[..at].ends_with('.');
        !method && (rest.starts_with('(') || rest.starts_with("::<"))
    })
}

/// The identifier after the first `keyword` that starts a word in `code`.
fn after_keyword(code: &str, keyword: &str) -> Option<String> {
    let at = word_starts(code, keyword).next()?;
    let name: String = code[at + keyword.len()..]
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    (!name.is_empty()).then_some(name)
}

/// The `test()` filter each skip in `path` needs, and the lines where a test
/// returns silently. A test's path within its binary ends with its file's
/// module, unless the file is a crate root, then its inline modules and name.
fn check(path: &Path, crate_root: bool) -> (Vec<String>, Vec<String>) {
    let text = std::fs::read_to_string(path).unwrap();
    let scan = scan(&text);
    let stem = path.file_stem().unwrap().to_str().unwrap();
    let root = crate_root || stem == "lib";
    let mut filters = Vec::new();
    for skip in scan.skips {
        let function = &scan.functions[skip];
        if function.name == "skipped" {
            continue;
        }
        let tests: Vec<&Function> = if function.test {
            vec![function]
        } else {
            scan.functions
                .iter()
                .filter(|f| f.test && calls(&f.body, &function.name))
                .collect()
        };
        assert!(
            !tests.is_empty(),
            "{}: {} reports a skip but no test in the file calls it",
            path.display(),
            function.name
        );
        for test in tests {
            let mut segments = Vec::new();
            if !root && stem != "mod" {
                segments.push(stem);
            }
            segments.extend(test.modules.iter().map(String::as_str));
            segments.push(&test.name);
            let anchor = if root { "^" } else { "::" };
            filters.push(format!("test(/{anchor}{}$/)", segments.join("::")));
        }
    }
    let silent = scan
        .silent
        .iter()
        .map(|line| format!("{}:{line}", path.display()))
        .collect();
    (filters, silent)
}

fn rust_files(dir: &Path, recurse: bool, files: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            if recurse {
                rust_files(&path, recurse, files);
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            files.push(path);
        }
    }
}

#[test]
fn every_skip_is_shown() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let config = std::fs::read_to_string(root.join(".config/nextest.toml")).unwrap();
    let mut missing = Vec::new();
    let mut silent = Vec::new();
    let mut found = 0;
    // An integration test's file is its crate's root; its directories hold
    // modules no skip is in.
    for (dir, crate_root) in [
        ("rind/src", false),
        ("rind/tests", true),
        ("rind-fips/tests", true),
        ("rind-acvp/tests", true),
    ] {
        let mut files = Vec::new();
        rust_files(&root.join(dir), !crate_root, &mut files);
        for file in files {
            let (filters, quiet) = check(&file, crate_root);
            silent.extend(quiet);
            for filter in filters {
                found += 1;
                if !config.contains(&filter) {
                    missing.push(filter);
                }
            }
        }
    }
    assert!(found > 100, "found only {found} skips: is the scan broken?");
    assert!(
        silent.is_empty(),
        "these tests return after a CPU or SLOW_TESTS check without calling \
         `test::skipped`:\n{}",
        silent.join("\n")
    );
    missing.sort();
    missing.dedup();
    assert!(
        missing.is_empty(),
        "add these to .config/nextest.toml's success-output override:\n{}",
        missing.join("\n")
    );
}
