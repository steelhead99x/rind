//! Every test that reports a skip, through [`super::skipped`] or, outside
//! this crate, a `println!("skipped: ...")`, is one `.config/nextest.toml`
//! shows the passing output of, since nextest hides it otherwise. A skip in
//! a helper counts for each test in its file that calls the helper.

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

/// The functions in `text` and, for each skip, the function it is in.
fn scan(text: &str) -> (Vec<Function>, Vec<usize>) {
    let mut functions: Vec<Function> = Vec::new();
    let mut skips = Vec::new();
    let mut open: Vec<Item> = Vec::new();
    let mut pending: Option<(bool, String, bool)> = None;
    let mut saw_test = false;
    let mut depth = 0;
    let mut in_string = false;
    for line in text.lines() {
        let code = &strip(line, &mut in_string);
        if code.trim() == "#[test]" {
            saw_test = true;
        }
        if let Some(name) = after_keyword(code, "mod ").filter(|_| code.contains('{')) {
            pending = Some((false, name, false));
        }
        if let Some(name) = after_keyword(code, "fn ") {
            pending = Some((true, name, saw_test));
            saw_test = false;
        }
        for item in &open {
            if let Item::Function(i) = item {
                functions[*i].body.push_str(line);
                functions[*i].body.push('\n');
            }
        }
        // Spelled apart so this file's own needles are not skips.
        let call =
            code.contains(concat!("skipped", "(")) && !code.contains(concat!(".skipped", "("));
        let print = !line.trim_start().starts_with("//")
            && line.contains(concat!("println!(\"skipped", ": "));
        if (call || print) && !code.contains("fn skipped") {
            let inner = open.iter().rev().find_map(|item| match item {
                Item::Function(i) => Some(*i),
                Item::Module(..) => None,
            });
            skips.push(inner.expect("a skip outside any function"));
        }
        for c in code.chars() {
            match c {
                '{' => {
                    depth += 1;
                    if let Some((function, name, test)) = pending.take() {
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
                ';' => pending = None,
                _ => {}
            }
        }
    }
    (functions, skips)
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

/// The identifier after the first `keyword` that starts a word in `code`.
fn after_keyword(code: &str, keyword: &str) -> Option<String> {
    let at = code.match_indices(keyword).find(|(at, _)| {
        code[..*at]
            .chars()
            .next_back()
            .is_none_or(|c| !c.is_alphanumeric() && c != '_')
    })?;
    let name: String = code[at.0 + keyword.len()..]
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    (!name.is_empty()).then_some(name)
}

/// The `test()` filter each skip in `path` needs: a test's path within its
/// binary ends with its file's module, unless the file is a crate root, then
/// its inline modules and name.
fn filters(path: &Path, crate_root: bool) -> Vec<String> {
    let text = std::fs::read_to_string(path).unwrap();
    let (functions, skips) = scan(&text);
    let stem = path.file_stem().unwrap().to_str().unwrap();
    let mut filters = Vec::new();
    for skip in skips {
        let function = &functions[skip];
        if function.name == "skipped" {
            continue;
        }
        let tests: Vec<&Function> = if function.test {
            vec![function]
        } else {
            let calls = [
                format!("{}(", function.name),
                format!("{}::<", function.name),
            ];
            functions
                .iter()
                .filter(|f| f.test && calls.iter().any(|call| f.body.contains(call)))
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
            if !crate_root && stem != "lib" && stem != "mod" {
                segments.push(stem);
            }
            segments.extend(test.modules.iter().map(String::as_str));
            segments.push(&test.name);
            let anchor = if crate_root { "^" } else { "::" };
            filters.push(format!("test(/{anchor}{}$/)", segments.join("::")));
        }
    }
    filters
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
            for filter in filters(&file, crate_root) {
                found += 1;
                if !config.contains(&filter) {
                    missing.push(filter);
                }
            }
        }
    }
    assert!(found > 100, "found only {found} skips: is the scan broken?");
    missing.sort();
    missing.dedup();
    assert!(
        missing.is_empty(),
        "add these to .config/nextest.toml's success-output override:\n{}",
        missing.join("\n")
    );
}
