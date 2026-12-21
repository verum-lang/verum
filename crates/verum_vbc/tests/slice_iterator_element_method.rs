//! Regression tests for `T1454`: calling a method on a dereferenced element
//! yielded by `bs.iter()` over a slice `bs: &[Byte]` (or fixed array) must emit
//! a qualified primitive method name (`UInt8.to_int` / `byte$saturating_add`)
//! rather than bare `"to_int"`, matching `List<Byte>.iter()`.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    bytecode::decode_instruction,
    codegen::{CodegenConfig, VbcCodegen},
    instruction::Instruction,
};

fn collect_callm_names(source: &str, fn_name: &str) -> Vec<String> {
    let ast = Parser::new(source)
        .parse_module()
        .expect("grammar-valid Verum source");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("t1454"));
    let module = codegen.compile_module(&ast).expect("VBC codegen");
    let fid = module
        .find_function_by_name(fn_name)
        .or_else(|| module.find_function_by_name(&format!("t1454.{fn_name}")))
        .unwrap_or_else(|| panic!("function `{fn_name}` not found"));
    let desc = module.get_function(fid).expect("function descriptor");
    let start = desc.bytecode_offset as usize;
    let end = start + desc.bytecode_length as usize;
    let slice = &module.bytecode[start..end];
    let mut offset = 0usize;
    let mut names = Vec::new();
    while offset < slice.len() {
        let instr = decode_instruction(slice, &mut offset).expect("valid instruction");
        if let Instruction::CallM { method_id, .. } = instr {
            let name = module
                .get_string(verum_vbc::types::StringId(method_id))
                .unwrap_or("<missing>")
                .to_string();
            names.push(name);
        }
    }
    names
}

#[test]
fn slice_iter_element_deref_qualifies_byte_methods_matching_list_iter() {
    let source = r#"
fn via_list(l: &List<Byte>) -> Int {
    let mut t = 0;
    for b in l.iter() {
        t = t + (*b).to_int();
    }
    t
}

fn via_slice(bs: &[Byte]) -> Int {
    let mut t = 0;
    for b in bs.iter() {
        t = t + (*b).to_int();
    }
    t
}

fn via_slice_width_method(bs: &[Byte]) -> Byte {
    let mut acc: Byte = 0 as Byte;
    for b in bs.iter() {
        acc = (*b).saturating_add(1 as Byte);
    }
    acc
}
"#;
    let list_calls = collect_callm_names(source, "via_list");
    let slice_calls = collect_callm_names(source, "via_slice");
    let width_calls = collect_callm_names(source, "via_slice_width_method");

    assert!(
        !slice_calls.iter().any(|name| name == "to_int"),
        "via_slice must NEVER emit bare `to_int`; got CallM names: {slice_calls:?}"
    );
    assert!(
        slice_calls.iter().any(|name| name == "Slice.iter"),
        "via_slice must normalize `[Byte].iter` to canonical `Slice.iter`; got: {slice_calls:?}"
    );
    assert!(
        slice_calls.iter().any(|name| name == "byte$to_int" || name == "UInt8.to_int" || name == "Byte.to_int"),
        "via_slice must qualify `(*b).to_int()` to byte$to_int / UInt8.to_int / Byte.to_int; got: {slice_calls:?}"
    );
    assert!(
        list_calls.iter().any(|name| name == "byte$to_int" || name == "UInt8.to_int" || name == "Byte.to_int"),
        "via_list control must qualify `(*b).to_int()`; got: {list_calls:?}"
    );
    // Exact parity between slice-iterator and list-iterator element method emission.
    let slice_to_int = slice_calls.iter().find(|n| n.ends_with("to_int"));
    let list_to_int = list_calls.iter().find(|n| n.ends_with("to_int"));
    assert_eq!(
        slice_to_int, list_to_int,
        "via_slice and via_list must emit the exact same qualified to_int dispatch name"
    );
    assert!(
        width_calls.iter().any(|name| name == "byte$saturating_add"),
        "via_slice_width_method must route width-semantic Byte methods through prim_mangle; got: {width_calls:?}"
    );
}
