//! List storage selection follows the declared element identity.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{codegen::VbcCodegen, interpreter::Interpreter, module::VbcModule};
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

fn compile(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    VbcCodegen::new().compile_module(&ast).expect("source VBC")
}
fn stride(declarations: &str, element: &str, constructor: &str) -> i64 {
    let source = format!(
        r#"{declarations}
        fn probe() -> Int {{
            let values: List<{element}> = List<{element}>.{constructor};
            @intrinsic("list_storage_stride", values)
        }}"#
    );
    let module = compile(&source);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let entry = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name) == Some("probe"))
        .unwrap()
        .id;
    Interpreter::new(Arc::new(module))
        .execute_function(entry)
        .unwrap()
        .as_i64()
}
#[test]
fn nominal_byte_keeps_value_slot_storage_for_both_constructors() {
    for constructor in ["new()", "with_capacity(3)"] {
        assert_eq!(
            stride("type Byte is { x: Int, y: Int };", "Byte", constructor),
            8,
            "{constructor}"
        );
    }
}
#[test]
fn canonical_byte_keeps_packed_storage_for_both_constructors() {
    for constructor in ["new()", "with_capacity(3)"] {
        assert_eq!(stride("", "Byte", constructor), 1, "{constructor}");
    }
}

#[test]
fn declared_byte_list_literals_repeats_and_conversions_share_the_constructor_layout() {
    let module = compile(r#"
        fn from_array() -> List<Byte> {
            let bytes: [Byte; 3] = [19_u8,93_u8,201_u8];
            bytes
        }
        fn repeated<T>(x:T) -> List<T> { let values: List<T> = [x; 3]; values }
        fn probe() -> Int {
            let literal: List<Byte> = [19_u8,93_u8,201_u8];
            let repeat = repeated(93_u8);
            let converted = from_array();
            if @intrinsic("list_storage_stride", literal) != 1 ||
               @intrinsic("list_storage_stride", repeat) != 1 ||
               @intrinsic("list_storage_stride", converted) != 1 { return 1; }
            if literal[2] == 201_u8 && repeat[2] == 93_u8 && converted[1] == 93_u8 { 73 } else { 2 }
        }
    "#);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()] {
        let entry = image.find_function_by_name("probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
    let bad = Parser::new("fn bad() { let bytes: List<Byte> = [true; 3]; }")
        .parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&bad).unwrap_err().to_string();
    assert!(error.contains("repeated value does not establish the declared List element type"), "{error}");
}
#[test]
fn qualified_same_leaf_element_keeps_its_declaration_identity() {
    for declarations in [
        "module alpha { public type Byte is { x:Int }; } module beta { public type Byte is { x:Int,y:Int }; }",
        "module beta { public type Byte is { x:Int,y:Int }; } module alpha { public type Byte is { x:Int }; }",
    ] {
        for element in ["alpha.Byte", "beta.Byte"] {
            assert_eq!(
                stride(declarations, element, "with_capacity(3)"),
                8,
                "{element}"
            );
        }
    }
}
#[test]
fn a_reference_to_byte_is_a_value_slot_not_a_packed_byte() {
    assert_eq!(stride("", "&Byte", "new()"), 8);
}
#[test]
fn generic_allocation_uses_the_actual_element_even_when_the_parameter_is_named_byte() {
    let source = r#"
        mount core.collections.list.List;
        module alternate { public type Byte is { number: Int }; }
        static mut CALLS: Int = 0;
        fn requested_size() -> Int { unsafe { CALLS = CALLS + 1; } 40 }
        fn fresh<Byte>() -> List<Byte> { List<Byte>.new() }
        fn reserved<Byte>() -> List<Byte> { List<Byte>.with_capacity(requested_size()) }
        fn widths<T>() -> Int {
            let a = fresh<T>();
            let b = reserved<T>();
            @intrinsic("list_storage_stride", a) * 10 + @intrinsic("list_storage_stride", b)
        }
        fn probe() -> Int {
            if widths<Byte>() != 11 || widths<Int8>() != 88 { return 1; }
            if widths<alternate.Byte>() != 88 || widths<&Byte>() != 88 { return 2; }
            let values: List<Byte> = reserved<Byte>();
            if values.capacity() < 40 { return 1000 + values.capacity(); }
            if unsafe { CALLS } != 5 { return 10 + unsafe { CALLS }; }
            73
        }
    "#;
    let list = selected_stdlib::source_unit("collections/list.vr", "List List<T>.capacity", 1);
    let client = Parser::new(source).parse_module().unwrap();
    let units = [&list, &client];
    let mut generator = VbcCodegen::new();
    generator.initialize();
    generator.collect_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator.compile_unit_items(&units, verum_vbc::codegen::ItemFailurePolicy::Strict).unwrap();
    let module = generator.finalize_module().unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()] {
        let probe = image.find_function_by_name("probe").unwrap();
        let open = image.find_function_by_name("fresh").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(73));
        assert!(vm.execute_function(open).is_err(), "open parameter needs an actual type witness");
    }
}
#[test]
fn alias_of_nominal_byte_does_not_acquire_packed_storage() {
    assert_eq!(
        stride(
            "type Byte is { x:Int,y:Int }; type Element is Byte;",
            "Element",
            "with_capacity(3)"
        ),
        8
    );
}
