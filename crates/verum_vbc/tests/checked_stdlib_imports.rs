//! Exercise actual pure Text declarations against a partial set of suppliers.
#![cfg(feature = "codegen")]

#[path = "support/checked_stdlib.rs"]
mod checked_stdlib;
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use selected_stdlib::source_unit;
use verum_ast::{ItemKind, decl::ImplItemKind, source_signature};

fn units(memory: &str) -> [verum_ast::Module; 3] {
    [
        source_unit(
            "text/text.vr",
            "Text Text.starts_with Text.len Text.as_bytes",
            0,
        ),
        source_unit("intrinsics/memory.vr", memory, 1),
        source_unit(
            "intrinsics/runtime/text.vr",
            "text_byte_len text_as_bytes",
            2,
        ),
    ]
}

#[test]
fn byte_comparison_is_checked_in_both_unit_orders() {
    for reversed in [false, true] {
        let mut units = units("bytes_cmp");
        if reversed {
            units.reverse();
        }
        checked_stdlib::check_pure_declarations(&mut units);
        let f = units
            .iter()
            .flat_map(|unit| unit.items.iter())
            .find_map(|item| {
                let ItemKind::Impl(decl) = &item.kind else {
                    return None;
                };
                decl.items.iter().find_map(|member| match &member.kind {
                    ImplItemKind::Function(f) if f.name.as_str() == "starts_with" => Some(f),
                    _ => None,
                })
            })
            .expect("the selected Text.starts_with body");
        assert!(f.body.is_some() && source_signature::needs_pure_write_evidence(f));
        assert!(source_signature::check_pure_write_evidence(f, false).is_ok());
    }
}

#[test]
#[should_panic(expected = "bytes_cmp")]
fn a_different_pure_memory_function_does_not_satisfy_the_import() {
    checked_stdlib::check_pure_declarations(&mut units("bytes_find_byte"));
}

fn without_memory_import() -> [verum_ast::Module; 3] {
    let mut image = units("bytes_cmp");
    image[0] = source_unit(
        "text/text.vr",
        "Text Text.starts_with Text.len Text.as_bytes mount:text_byte_len mount:text_as_bytes",
        0,
    );
    image
}

#[test]
#[should_panic(expected = "bytes_cmp")]
fn a_supplier_without_a_source_import_does_not_grant_evidence() {
    checked_stdlib::check_pure_declarations(&mut without_memory_import());
}

#[test]
#[should_panic(expected = "bytes_cmp")]
fn a_renamed_leaf_does_not_also_bind_its_original_name() {
    let mut image = without_memory_import();
    let alias = verum_fast_parser::FastParser::new()
        .parse_module_str(
            "mount core.intrinsics.memory.{bytes_cmp as compare_only};",
            image[0].file_id,
        )
        .expect("grouped alias");
    image[0].items.extend(alias.items);
    checked_stdlib::check_pure_declarations(&mut image);
}

fn linux_only_comparison() -> [verum_ast::Module; 3] {
    // Leave a live sibling so the supplier module itself is still registered.
    let mut image = units("bytes_cmp bytes_find_byte");
    let gate = verum_fast_parser::FastParser::new()
        .parse_module_str(
            r#"@cfg(target_os = "linux") fn enabled() {}"#,
            image[1].file_id,
        )
        .expect("target gate");
    let enabled = gate
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Function(f) => Some(f),
            _ => None,
        })
        .expect("gated declaration");
    let supplier = image[1]
        .items
        .iter_mut()
        .find(|item| matches!(&item.kind, ItemKind::Function(f) if f.name.as_str() == "bytes_cmp"))
        .expect("selected comparison");
    let ItemKind::Function(f) = &mut supplier.kind else {
        unreachable!()
    };
    f.attributes.extend(enabled.attributes.iter().cloned());
    image
}

#[test]
fn an_active_declaration_supplies_the_target_import() {
    checked_stdlib::check_pure_declarations_for_target(
        &mut linux_only_comparison(),
        verum_ast::cfg::TargetConfig::linux_aarch64(),
    );
}

#[test]
#[should_panic(expected = "bytes_cmp")]
fn an_inactive_declaration_cannot_supply_a_live_import() {
    checked_stdlib::check_pure_declarations_for_target(
        &mut linux_only_comparison(),
        verum_ast::cfg::TargetConfig::macos_aarch64(),
    );
}
