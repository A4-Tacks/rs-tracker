use crate::kind::Pred;

use super::*;

pub fn remove_tracks(node: &node::Node, src: &str) -> Vec<TextRange> {
    let mut deletes = vec![];
    node.visit(&mut |node, action| Some(if action.is_enter() {
        let handler = &mut Handler { src, node, deletes: &mut deletes };
        handle_expr_macro_call_block(handler);
        handle_expr_macro_call_paren(handler);
        handle_pre_decl_unused_block_attr(handler);
        handle_pre_decl_traits(handler);
        handle_pre_decl_struct(handler);
        handle_pre_decl_fn(handler);
        handle_pre_decl_macro_rules(handler);
        handle_pre_decl_enter(handler);
        handler_remove_closure_comment(handler);
        handler_closure_wrap_braces(handler);
    }));
    deletes
}

fn curlys(node: &node::Node) -> Option<(&node::Node, &node::Node)> {
    assert_eq!(node.kind, "STMT_LIST");
    Some((
        node.sub().first().filter(|it| it.kind == "L_CURLY")?,
        node.sub().last().filter(|it| it.kind == "R_CURLY")?,
    ))
}

struct Handler<'a> {
    src: &'a str,
    node: &'a Node,
    deletes: &'a mut Vec<TextRange>,
}

fn handle_expr_macro_call_block(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "STMT_LIST" {
        return None;
    }
    if node.sub().len() != 3 {
        return None;
    }
    let call = node.find_children("EXPR_STMT").unwrap_or(*node)
        .find_children("MACRO_EXPR")?
        .find_children("MACRO_CALL")?;
    let path = call.find_children("PATH")?;
    if &src[path] != "_track" {
        return None;
    }
    let tt = call.find_children("TOKEN_TREE")?;
    let ty = tt.next_of(Pred(kind::is_delim)).map(|it| &src[it]);
    match ty {
        Some("*") => {
            deletes.push(node.range());
            deletes.push(indent_before(node, src)?);
        }
        _ => {
            let r_delim = tt.find_children("R_CURLY").or_else(|| tt.find_children("R_PAREN"))?;
            let comma = tt.find_children("COMMA")?;

            if ty == Some("%") && comma.end() == r_delim.start() {
                deletes.extend(indent_before(node, src));
            }

            deletes.push(TextRange::new(node.start(), comma.end()));
            deletes.push(TextRange::new(r_delim.start(), node.end()));
        }
    }

    None
}

fn handle_expr_macro_call_paren(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "CALL_EXPR" {
        return None;
    }
    let paren = node.find_children("PAREN_EXPR")?;
    if &src[paren] != "(__s)" {
        return None;
    }
    let call = node.find_children("ARG_LIST")?
        .find_children("MACRO_EXPR")?
        .find_children("MACRO_CALL")?;
    let path = call.find_children("PATH")?;
    if &src[path] != "_track" {
        return None;
    }
    let tt = call.find_children("TOKEN_TREE")?;
    let ty = tt.next_of(Pred(kind::is_delim)).map(|it| &src[it])?;

    if ty == "@" {
        let r_delim = tt.find_children("R_CURLY").or_else(|| tt.find_children("R_PAREN"))?;
        let comma = tt.find_children("COMMA")?;

        deletes.push(TextRange::new(paren.start(), comma.end()));
        deletes.push(TextRange::new(r_delim.start(), node.end()));
    }

    None
}

fn handle_pre_decl_unused_block_attr(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "STMT_LIST" {
        return None;
    }
    node.find_childrens("ATTR")
        .filter(|&attr| matches!(&src[attr], "#![allow(unused_braces)]" | "#![cfg_attr(rustfmt, rustfmt::skip)]"))
        .for_each(|attr| deletes.push(attr.range()));
    None
}

fn handle_pre_decl_traits(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "STMT_LIST" {
        return None;
    }
    node.find_childrens("TRAIT")
        .filter_map(|trait_| Some((trait_.find_children("NAME")?, trait_)))
        .filter(|(name, _)| matches!(&src[*name], "_IsTryOk" | "_Opaque"))
        .try_for_each(|(name, trait_)|
    {
        deletes.push(trait_.range());

        for next in node.split_of(&trait_).1 {
            if next.kind != "IMPL" {
                break;
            }
            if &src[next.find_children("PATH_TYPE")?] != &src[name] {
                break;
            }
            deletes.push(next.range());
        }
        Some(())
    })
}

fn handle_pre_decl_struct(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "STMT_LIST" {
        return None;
    }
    let strukt = node.find_children("STRUCT")?;
    if &src[strukt.find_children("NAME")?] != "_S" {
        return None;
    }
    deletes.push(strukt.range());
    for next in node.split_of(&strukt).1 {
        if next.kind != "IMPL" {
            return None;
        }
        if &src[next.find_childrens("PATH_TYPE").last()?] != "_S<T>" {
            return None;
        }
        deletes.push(next.range());
    }
    None
}

fn handle_pre_decl_fn(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "STMT_LIST" {
        return None;
    }
    let fn_ = node.find_children("FN")?;
    if &src[fn_.find_children("NAME")?] != "__s" {
        return None;
    }
    deletes.push(fn_.range());
    None
}

fn handle_pre_decl_macro_rules(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "STMT_LIST" {
        return None;
    }
    let makro = node.find_children("MACRO_RULES")?;
    if &src[makro.find_children("NAME")?] != "_track" {
        return None;
    }
    deletes.push(makro.range());
    None
}

fn handle_pre_decl_enter(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "STMT_LIST" {
        return None;
    }
    let makro = node.find_children("MACRO_RULES")?;
    if &src[makro.find_children("NAME")?] != "_track" {
        return None;
    }
    let enterer = node.next_of(makro)?;
    if enterer.kind != "EXPR_STMT" {
        return None;
    }
    let call = enterer.find_children("MACRO_EXPR")?
        .find_children("MACRO_CALL")?;
    if !matches!(&src[call.find_children("PATH")?], "println" | "eprintln") {
        return None;
    }
    deletes.push(enterer.range());
    None
}

fn handler_remove_closure_comment(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "COMMENT" {
        return None;
    }
    if src[*node].starts_with("/*closure'") {
        deletes.push(node.range());
    }
    None
}

fn handler_closure_wrap_braces(Handler { src, node, deletes }: &mut Handler) -> Option<()> {
    if node.kind != "CLOSURE_EXPR" {
        return None;
    }
    let block = node.find_children("BLOCK_EXPR")?.find_children("STMT_LIST")?;
    let trait_ = block.find_children("TRAIT")?;
    if &src[trait_.find_children("NAME")?] != "_IsTryOk" {
        return None;
    }
    let (l_curly, r_curly) = curlys(block)?;

    deletes.push(l_curly.range());
    deletes.push(r_curly.range());
    None
}

fn indent_before(node: &node::Node, src: &str) -> Option<TextRange> {
    let before = TextRange::up_to(node.start());
    let before = &src[before];
    let (_, ws) = before.rsplit_once(|it: char| !it.is_ascii_whitespace())?;
    let indent = text::indent(ws)?;
    let indent = TextSize::of(indent);
    let start = node.start();
    Some(TextRange::new(start - indent, start))
}
