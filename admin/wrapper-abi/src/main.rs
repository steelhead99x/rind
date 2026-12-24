// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Read one Rust module on stdin for the named target architecture. Keep calls in source order, including
//! repeated operands. The generators check the surrounding statements against
//! the control flow they model, so an extra statement cannot disappear.
use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
use quote::{ToTokens, quote};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io;
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream, Parser};
use syn::visit_mut::VisitMut;
use syn::{Expr, FnArg, Ident, Item, LitStr, Result, Token, Type, parenthesized};

// A stable spelling for the small expression vocabularies in the proof
// models. Never strip characters from a literal or join adjacent words.
fn spell(node: &impl ToTokens) -> String {
    let mut out = String::new();
    let mut word = false;
    for token in node.to_token_stream() {
        let next = matches!(token, TokenTree::Ident(_) | TokenTree::Literal(_));
        if word && next {
            out.push(' ');
        }
        word = next;
        if let TokenTree::Group(g) = token {
            let (l, r) = match g.delimiter() {
                Delimiter::Parenthesis => ("(", ")"),
                Delimiter::Brace => ("{", "}"),
                Delimiter::Bracket => ("[", "]"),
                Delimiter::None => ("", ""),
            };
            out.push_str(l);
            out.push_str(&spell(&g.stream()));
            out.push_str(r);
        } else {
            out.push_str(&token.to_string());
        }
    }
    out
}

fn param(arg: &FnArg) -> Value {
    let (name, ty) = match arg {
        FnArg::Typed(p) => (spell(&p.pat), &*p.ty),
        // Only &self is admitted by the signature check.
        FnArg::Receiver(_) => {
            return json!({
                "name": "self", "ty": "&Self", "mutability": "ref",
                "inner": "Self", "len_expr": null,
            });
        }
    };
    let (mode, inner) = match ty {
        Type::Reference(t) => (if t.mutability.is_some() { "mut" } else { "ref" }, &*t.elem),
        Type::Ptr(t) => (
            if matches!(t.mutability, syn::PointerMutability::Mut(_)) {
                "*mut"
            } else {
                "*const"
            },
            &*t.elem,
        ),
        _ => ("value", ty),
    };
    let len = match inner {
        Type::Array(t) => Some(spell(&t.len)),
        Type::Slice(_) => Some(format!("{name}.len()")),
        _ => None,
    };
    json!({"name":name,"ty":spell(ty),"mutability":mode,"len_expr":len,"inner":spell(inner)})
}

fn call(input: ParseStream) -> Result<Value> {
    input.parse::<Token![unsafe]>()?;
    input.parse::<Token![extern]>()?;
    let abi = input.parse::<LitStr>()?.value();
    let symbol = input.parse::<Ident>()?;
    let args;
    parenthesized!(args in input);
    let args = args.parse_terminated(Expr::parse, Token![,])?;
    Ok(
        json!({"symbol":symbol.to_string(),"calling_conv":abi,"args":args.iter().map(spell).collect::<Vec<_>>()}),
    )
}

fn assembly(input: ParseStream) -> Result<Value> {
    let mut operands = vec![];
    let mut clobbers = vec![];
    let mut options = vec![];
    let mut templates = vec![];
    let mut symbols = BTreeMap::new();
    while !input.is_empty() {
        if input.peek(LitStr) || input.peek2(Token![!]) {
            templates.push(spell(&input.parse::<Expr>()?));
        } else {
            let key = input.call(Ident::parse_any)?;
            let kind = key.to_string();
            if input.peek(Token![=]) {
                input.parse::<Token![=]>()?;
                if input.parse::<Ident>()? != "sym"
                    || symbols
                        .insert(kind, spell(&input.parse::<syn::Path>()?))
                        .is_some()
                {
                    return Err(input.error("expected a unique sym operand"));
                }
            } else {
                let group;
                parenthesized!(group in input);
                if kind == "options" {
                    options.extend(
                        group
                            .parse_terminated(Ident::parse_any, Token![,])?
                            .iter()
                            .map(Ident::to_string),
                    );
                } else {
                    let reg = group.parse::<LitStr>()?.value();
                    if !group.is_empty()
                        || !matches!(
                            kind.as_str(),
                            "in" | "out" | "lateout" | "inout" | "inlateout"
                        )
                    {
                        return Err(input.error("expected an explicit register operand"));
                    }
                    let value = spell(&input.parse::<Expr>()?);
                    let src = kind.starts_with("in").then_some(&value);
                    let dst = if kind == "in" {
                        None
                    } else {
                        clobbers.push(reg.clone());
                        if src.is_some() && input.peek(Token![=>]) {
                            input.parse::<Token![=>]>()?;
                            Some(spell(&input.parse::<Expr>()?))
                        } else {
                            Some(value.clone())
                        }
                    };
                    operands.push(json!({"kind":kind,"reg":reg,"input":src,"output":dst}));
                }
            }
        }
        if !input.is_empty() {
            input.parse::<Token![,]>()?;
        }
    }
    Ok(
        json!({"operands":operands,"clobbers":clobbers,"options":options,"syms":symbols,"templates":templates}),
    )
}

#[derive(Default)]
struct Macros {
    calls: Vec<Value>,
    blocks: Vec<Value>,
}

impl VisitMut for Macros {
    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        let (items, parsed) = match spell(&mac.path).as_str() {
            "asm_call" => (&mut self.calls, call.parse2(mac.tokens.clone())),
            "asm" | "core::arch::asm" => (&mut self.blocks, assembly.parse2(mac.tokens.clone())),
            _ => return,
        };
        // Other functions in the module can use unrelated assembly dialects.
        // Retain their errors and reject them if selected as wrappers.
        let index = syn::Index::from(items.len());
        items.push(parsed.unwrap_or_else(|e| json!({"error":e.to_string()})));
        mac.tokens = quote!(#index);
    }
}

fn function(
    sig: &syn::Signature,
    vis: &syn::Visibility,
    attrs: &[syn::Attribute],
    body: Option<&mut syn::Block>,
) -> Value {
    let mut macros = Macros::default();
    let body = body.map(|block| {
        macros.visit_block_mut(block);
        block.stmts.iter().map(spell).collect::<Vec<_>>()
    });
    let ret = match &sig.output {
        syn::ReturnType::Default => None,
        syn::ReturnType::Type(_, ty) => Some(spell(ty)),
    };
    let attrs: Vec<_> = attrs
        .iter()
        .filter(|a| !a.path().is_ident("doc"))
        .map(|a| spell(&a.meta))
        .collect();
    let params: Vec<_> = sig.inputs.iter().map(param).collect();
    let plain = sig.generics.params.is_empty()
        && sig.generics.where_clause.is_none()
        && sig.variadic.is_none()
        && sig.asyncness.is_none()
        && sig.constness.is_none()
        && sig.inputs.iter().all(|a| match a {
            FnArg::Typed(p) => p.attrs.is_empty(),
            FnArg::Receiver(p) => p.attrs.is_empty() && spell(p) == "&self",
        });
    json!({
        "symbol": sig.ident.to_string(),
        "calling_conv": sig.abi.as_ref().map(|a| a.name.as_ref().map_or("C".into(), LitStr::value)),
        "params": params, "ret": ret, "unsafe": matches!(sig.safety, syn::Safety::Unsafe(_)),
        "vis": spell(vis), "attrs": attrs, "plain": plain,
        "body": body, "calls": macros.calls, "blocks": macros.blocks,
    })
}

fn substitute(tokens: TokenStream, names: &BTreeMap<String, TokenTree>) -> TokenStream {
    let mut tokens = tokens.into_iter().peekable();
    let mut out = vec![];
    while let Some(mut token) = tokens.next() {
        if let TokenTree::Group(g) = &token {
            token = Group::new(g.delimiter(), substitute(g.stream(), names)).into();
        } else if token.to_string() == "$"
            && let Some(name) = tokens.peek()
            && let Some(value) = names.get(&name.to_string())
        {
            tokens.next();
            token = value.clone();
        }
        out.push(token);
    }
    out.into_iter().collect()
}

/// The items `call` writes, if its macro is this file's own, has one arm, and
/// names only identifiers and literals. Any other `$` stays, and parses only
/// among another macro's tokens, such as a naked function's template. A call
/// this cannot expand writes nothing, so the generators miss its functions.
fn written(items: &[Item], call: &syn::ItemMacro) -> Option<Vec<Item>> {
    let mut rules = items.iter().filter_map(|item| match item {
        Item::Macro(m) if m.ident.as_ref() == call.mac.path.get_ident() => Some(&m.mac.tokens),
        _ => None,
    });
    let (rule, None) = (rules.next()?, rules.next()) else {
        return None;
    };
    let rule: Vec<_> = rule.clone().into_iter().collect();
    let [
        TokenTree::Group(pattern),
        _,
        _,
        TokenTree::Group(body),
        end @ ..,
    ] = &rule[..]
    else {
        return None;
    };
    if end.len() > 1 {
        return None;
    }
    let mut names = BTreeMap::new();
    let mut pattern = pattern.stream().into_iter();
    let mut args = call.mac.tokens.clone().into_iter();
    while let Some(part) = pattern.next() {
        match (part, args.next()?) {
            (TokenTree::Punct(p), arg) if p.as_char() == '$' => {
                let (name, _colon, kind) = (pattern.next()?, pattern.next()?, pattern.next()?);
                match (kind.to_string().as_str(), &arg) {
                    ("ident", TokenTree::Ident(_)) | ("literal", TokenTree::Literal(_)) => {
                        names.insert(name.to_string(), arg);
                    }
                    _ => return None,
                }
            }
            (TokenTree::Punct(p), TokenTree::Punct(arg)) if p.as_char() == arg.as_char() => {}
            // Whatever its pattern binds stays unnamed.
            (TokenTree::Group(p), TokenTree::Group(arg)) if p.delimiter() == arg.delimiter() => {}
            _ => return None,
        }
    }
    if args.next().is_some() {
        return None;
    }
    Some(
        syn::parse2::<syn::File>(substitute(body.stream(), &names))
            .ok()?
            .items,
    )
}

fn manifest(arch: &str, source: &str) -> Result<Value> {
    // These wrappers pass one machine word per argument. ARMv7 passes
    // words after r3 on the stack. For SysV, power5 has one more word
    // after r9, above the eight-byte return address.
    let (abi, registers): (_, &[&str]) = match arch {
        "x86_64" => ("sysv64", &["rdi", "rsi", "rdx", "rcx", "r8", "r9"]),
        "aarch64" => ("C", &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]),
        "arm" => ("C", &["r0", "r1", "r2", "r3"]),
        _ => {
            return Err(syn::Error::new(
                proc_macro2::Span::call_site(),
                "expected x86_64, aarch64 or arm",
            ));
        }
    };
    let mut functions = serde_json::Map::new();
    let mut items = vec![];
    let mut records = serde_json::Map::new();
    let mut enums = serde_json::Map::new();
    let mut add = |name: String, mut f: Value| {
        for call in f["calls"].as_array_mut().unwrap() {
            if let Some(args) = call["args"].as_array() {
                let n = args.len();
                let seventh = arch == "x86_64" && n == 7;
                if call["calling_conv"] != abi || (arch != "arm" && !seventh && n > registers.len())
                {
                    *call = json!({"error": "unsupported calling convention or argument count"});
                } else {
                    call["registers"] = json!(&registers[..n.min(registers.len())]);
                    if seventh {
                        call["stack_offsets"] = json!([8]);
                    }
                }
            }
        }
        if functions.insert(name.clone(), f).is_some() {
            functions.insert(name, json!({"error":"ambiguous function"}));
        }
    };
    let mut file = syn::parse_file(source)?;
    let calls = file.items.iter().filter_map(|item| match item {
        Item::Macro(call) => written(&file.items, call),
        _ => None,
    });
    let calls: Vec<_> = calls.flatten().collect();
    file.items.extend(calls);
    for item in &mut file.items {
        match item {
            Item::Fn(f) => add(
                f.sig.ident.to_string(),
                function(&f.sig, &f.vis, &f.attrs, Some(&mut f.block)),
            ),
            Item::Impl(i) if i.trait_.is_none() => {
                for member in &mut i.items {
                    if let syn::ImplItem::Fn(f) = member {
                        add(
                            format!("{}::{}", spell(&i.self_ty), f.sig.ident),
                            function(&f.sig, &f.vis, &f.attrs, Some(&mut f.block)),
                        );
                    }
                }
            }
            Item::ForeignMod(m) if m.unsafety.is_some() => {
                for member in &m.items {
                    if let syn::ForeignItem::Fn(f) = member {
                        let mut sig = f.sig.clone();
                        sig.abi = Some(m.abi.clone());
                        add(
                            sig.ident.to_string(),
                            function(&sig, &f.vis, &f.attrs, None),
                        );
                    }
                }
            }
            Item::Struct(s) => {
                let fields: Vec<_> = s
                    .fields
                    .iter()
                    .map(|f| (f.ident.as_ref().map(Ident::to_string), spell(&f.ty)))
                    .collect();
                let repr: Vec<_> = s
                    .attrs
                    .iter()
                    .filter(|a| a.path().is_ident("repr"))
                    .map(|a| spell(&a.meta))
                    .collect();
                let name = s.ident.to_string();
                let record = json!({"fields":fields, "repr":repr, "generics":spell(&s.generics)});
                if records.insert(name.clone(), record).is_some() {
                    records.insert(name, Value::Null);
                }
            }
            Item::Enum(e) => {
                let variants: Vec<_> = e.variants.iter().map(spell).collect();
                let name = e.ident.to_string();
                if enums.insert(name.clone(), json!(variants)).is_some() {
                    enums.insert(name, Value::Null);
                }
            }
            Item::Use(u) => items.push(spell(&u.tree)),
            Item::Type(t) => {
                t.attrs.retain(|a| !a.path().is_ident("doc"));
                items.push(spell(t));
            }
            Item::Static(s) => {
                s.attrs.retain(|a| !a.path().is_ident("doc"));
                items.push(spell(s));
            }
            Item::Macro(m) => {
                m.attrs.retain(|a| !a.path().is_ident("doc"));
                items.push(spell(m));
            }
            _ => {}
        }
    }
    Ok(json!({"functions": functions, "items": items, "records": records, "enums": enums}))
}

fn main() -> Result<()> {
    let source = io::read_to_string(io::stdin()).expect("read Rust module");
    let arch = std::env::args().nth(1).unwrap_or_default();
    println!("{}", manifest(&arch, &source)?);
    Ok(())
}

#[cfg(test)]
mod test;
