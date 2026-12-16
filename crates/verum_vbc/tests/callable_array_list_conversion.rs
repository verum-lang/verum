//! T1700: declared List returns must own List storage after packed-array coercion.
//! Actual parsed source, serialization and interpreter execution; no stdlib bake.
#![cfg(feature = "codegen")]

#[path = "fixtures/declared_list.rs"]
mod declared_list;

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{Interpreter, InterpreterError, InterpreterResult};
use verum_vbc::Value;

fn execute(source: &str) -> InterpreterResult<Value> {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let module = VbcCodegen::with_config(CodegenConfig::new("array_list_returns"))
        .compile_module(&ast).expect("source lowering");
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("wire encode");
    let module = verum_vbc::deserialize::deserialize_module(&bytes).expect("wire decode");
    let entry = module.functions.iter().find(|function| module.get_string(function.name)
        .is_some_and(|name| name == "probe" || name.ends_with(".probe")))
        .expect("declared probe").id;
    Interpreter::try_new_validated(Arc::new(module))?.execute_function(entry)
}

fn runs(source: &str) {
    let actual = execute(source).expect("declared List supports indexing, length and growth");
    assert_eq!(actual.as_i64(), 1);
}

#[test]
fn list_literal_return_remains_growable() {
    runs(r#"
fn make() -> List<Byte> { [1 as Byte, 2 as Byte] }
fn probe() -> Int { let mut xs = make(); xs.push(3 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 1); assert_eq(xs[2], 3); 1 }
"#);
}

#[test]
fn packed_byte_local_tail_becomes_a_list() {
    runs(r#"
fn make() -> List<Byte> { let xs: [Byte; 2] = [1, 2]; xs }
fn probe() -> Int { let mut xs = make(); xs.push(3 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 1); assert_eq(xs[2], 3); 1 }
"#);
}

#[test]
fn packed_byte_explicit_return_becomes_a_list() {
    runs(r#"
fn make() -> List<Byte> { let xs: [Byte; 2] = [1, 2]; return xs; }
fn probe() -> Int { let mut xs = make(); xs.push(3 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 1); assert_eq(xs[2], 3); 1 }
"#);
}

#[test]
fn packed_nonbyte_tail_preserves_element_width() {
    runs(r#"
fn make() -> List<UInt32> { let mut xs: [UInt32; 2] = [0; 2];
    xs[0] = 65537; xs[1] = 262147; xs }
fn probe() -> Int { let mut xs = make(); xs.push(7 as UInt32);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 65537); assert_eq(xs[1], 262147);
    assert_eq(xs[2], 7); 1 }
"#);
}

#[test]
fn packed_float_tail_preserves_values() {
    runs(r#"
fn make() -> List<Float> { let mut xs: [Float; 2] = [0.0; 2];
    xs[0] = 1.25; xs[1] = -2.5; xs }
fn probe() -> Int { let mut xs = make(); xs.push(3.75);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 1.25); assert_eq(xs[1], -2.5);
    assert_eq(xs[2], 3.75); 1 }
"#);
}

#[test]
fn float32_broadcast_converts_on_empty_and_nonempty_return_paths() {
    runs(r#"
fn make(empty: Bool) -> List<Float32> {
    if empty { let zero: [Float32; 0] = [1.5; 0]; return zero; }
    let filled: [Float32; 2] = [-2.25; 2];
    filled
}
fn probe() -> Int {
    let mut empty = make(true);
    empty.push(3.75);
    assert_eq(empty.len(), 1);
    assert_eq(empty[0], 3.75);
    let mut filled = make(false);
    filled.push(4.5);
    assert_eq(filled.len(), 3);
    assert_eq(filled[0], -2.25);
    assert_eq(filled[1], -2.25);
    assert_eq(filled[2], 4.5);
    1
}
"#);
}

#[test]
fn packed_initializers_retain_only_their_private_storage_across_calls() {
    runs(r#"
fn seed() -> Int16 { -42 }
fn repeated() -> List<Int16> {
    let values: [Int16; 2] = [seed(); 2];
    let other: [Float; 3] = [0.5; 3];
    values
}
fn listed() -> List<Int16> {
    let values: [Int16; 2] = [seed(), seed()];
    values
}
fn probe() -> Int {
    let mut a = repeated();
    a.push(7 as Int16);
    assert_eq(a.len(), 3);
    assert_eq(a[0], -42);
    assert_eq(a[2], 7);
    let mut b = listed();
    b.push(9 as Int16);
    assert_eq(b.len(), 3);
    assert_eq(b[1], -42);
    assert_eq(b[2], 9);
    1
}
"#);
}

#[test]
fn unwinding_drops_the_grown_float_list_without_masking_the_original_panic() {
    let error = execute(r#"
fn make() -> List<Float> {
    let pair: [Float; 2] = [-2.5; 2];
    pair
}
fn probe() -> Int {
    let mut values = make();
    values.push(3.75);
    assert_eq(values[2], 3.75);
    panic("after float list growth")
}
"#).expect_err("the original panic must escape the caller");
    assert!(matches!(error, InterpreterError::Panic { ref message }
        if message == "after float list growth"), "{error:?}");
}

#[test]
fn empty_packed_return_can_grow() {
    runs(r#"
fn make() -> List<Byte> { let xs: [Byte; 0] = []; xs }
fn probe() -> Int { let mut xs = make(); xs.push(7 as Byte);
    assert_eq(xs.len(), 1); assert_eq(xs[0], 7); 1 }
"#);
}

#[test]
fn explicit_closure_list_return_has_its_own_boundary() {
    runs(r#"
fn probe() -> Int {
    let make = || -> List<Byte> { let xs: [Byte; 2] = [1, 2]; return xs; };
    let mut xs = make(); xs.push(3 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 1); assert_eq(xs[2], 3); 1
}
"#);
}

#[test]
fn fixed_array_return_inside_list_function_stays_fixed() {
    runs(r#"
fn make() -> List<Byte> {
    let fixed = || -> [Byte; 2] { let xs: [Byte; 2] = [4, 5]; xs };
    let xs: [Byte; 2] = fixed();
    [xs[0], xs[1]]
}
fn probe() -> Int { let mut xs = make(); xs.push(6 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 4); assert_eq(xs[2], 6); 1 }
"#);
}

#[test]
fn list_input_forwarding_keeps_existing_storage() {
    let source = declared_list::compile_consumer(r#"
        module consumer;
        mount core.collections.list.List;
        fn forward(xs: List<Byte>) -> List<Byte> { xs }
        fn probe() -> Int {
            let input: List<Byte> = [1, 2];
            let mut xs = forward(input);
            xs.push(3 as Byte);
            assert_eq(xs.len(), 3);
            assert_eq(xs[0], 1);
            assert_eq(xs[1], 2);
            assert_eq(xs[2], 3);
            xs[0] = 9 as Byte;
            assert_eq(xs[0], 9);
            assert_eq(input[0], 1);
            assert_eq(input.len(), 2);
            1
        }
    "#);
    for module in declared_list::source_and_wire(source) {
        let forward = module.find_function_by_name("consumer.forward").expect("forward");
        let verum_vbc::types::TypeRef::Instantiated { base, .. } =
            module.get_function(forward).unwrap().return_type else { panic!("List<Byte>") };
        let drop = module.get_type(base).unwrap().drop_fn.expect("standard List destructor");
        let destructor = module.get_function(module.resolved_function_id(drop)).expect("linked Drop");
        assert_eq!(module.get_string(destructor.name), Some("core.collections.list.List.drop"));
        assert!(destructor.bytecode_length > 0);
        for name in ["core.collections.list.List.push", "core.collections.list.List.len"] {
            let id = module.find_function_by_name(name).expect("standard List operation");
            assert!(module.get_function(id).unwrap().bytecode_length > 0, "{name}");
        }
        let entry = module.find_function_by_name("consumer.probe").expect("probe");
        let result = Interpreter::new(Arc::new(module)).execute_function(entry).expect("copy, grow and drop");
        assert_eq!(result.try_as_i64(), Some(1));
    }
}

// A declared fixed array is not physical packed-storage proof. These callees
// intentionally use the existing List-backed literal producer for the same type.
#[test]
fn an_inferred_array_call_backed_by_a_list_is_not_reinterpreted() {
    runs(r#"
fn array_value() -> [Byte; 2] { [11 as Byte, 12 as Byte] }
fn make() -> List<Byte> { let xs = array_value(); xs }
fn probe() -> Int { let mut xs = make(); xs.push(13 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 11); assert_eq(xs[2], 13); 1 }
"#);
}

#[test]
fn replacing_a_packed_binding_does_not_reuse_its_old_storage_fact() {
    runs(r#"
fn array_value() -> [Byte; 2] { [11 as Byte, 12 as Byte] }
fn make() -> List<Byte> {
    let mut xs: [Byte; 2] = [1, 2]; xs = array_value(); xs
}
fn probe() -> Int { let mut xs = make(); xs.push(13 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 11); assert_eq(xs[2], 13); 1 }
"#);
}

#[test]
fn nested_blocks_preserve_the_actual_packed_result_move() {
    runs(r#"
fn make() -> List<Byte> { { let xs: [Byte; 2] = [4, 5]; xs } }
fn probe() -> Int { let mut xs = make(); xs.push(6 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 4); assert_eq(xs[2], 6); 1 }
"#);
}

#[test]
fn temporary_register_reuse_does_not_make_a_list_packed() {
    runs(r#"
fn make() -> List<Byte> {
    { let xs: [Byte; 2] = [4, 5]; }
    let xs: List<Byte> = [7, 8]; xs
}
fn probe() -> Int { let mut xs = make(); xs.push(9 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 7); assert_eq(xs[2], 9); 1 }
"#);
}

#[test]
fn deferred_packed_assignment_does_not_relabel_the_current_list() {
    runs(r#"
fn array_value() -> [Byte; 2] { [11 as Byte, 12 as Byte] }
fn make() -> List<Byte> {
    let mut xs = array_value();
    defer { xs = { let replacement: [Byte; 2] = [1, 2]; replacement }; }
    return xs;
}
fn probe() -> Int { let mut xs = make(); xs.push(13 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 11); assert_eq(xs[1], 12); 1 }
"#);
}

#[test]
fn deferred_call_does_not_erase_the_current_packed_producer() {
    runs(r#"
fn cleanup() -> Int { 7 }
fn make() -> List<Byte> {
    let xs: [Byte; 2] = [4, 5];
    defer { cleanup(); }
    return xs;
}
fn probe() -> Int { let mut xs = make(); xs.push(6 as Byte);
    assert_eq(xs.len(), 3); assert_eq(xs[0], 4); assert_eq(xs[1], 5); 1 }
"#);
}

#[test]
fn empty_list_infers_its_receiver_from_the_selected_method_arguments() {
    let module = declared_list::compile_consumer(r#"
        module consumer;
        mount core.collections.list.List;
        fn collect<T>(item:T) -> List<T> { let mut values = []; values.push(item); values }
        fn probe() -> Int {
            let mut values = collect(31);
            values.push(11);
            values[0] + values[1]
        }
    "#);
    for module in declared_list::source_and_wire(module) {
        let entry = module.find_function_by_name("consumer.probe").expect("consumer entry");
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 42);
    }
}

#[test]
fn returned_sum_payload_types_a_fresh_list_before_loop_entry() {
    let module = declared_list::compile_consumer(
        r#"
        module consumer;
        mount core.collections.list.List;
        mount core.base.maybe.Maybe;
        fn collect(enabled: Bool) -> Maybe<List<Int>> {
            match enabled {
                true => {
                    let mut values = List.new();
                    let mut i = 20;
                    while i < 22 {
                        values.push(i);
                        i = i + 1;
                    }
                    Maybe.Some(values)
                },
                false => Maybe.None,
            }
        }
        fn probe() -> Int {
            match collect(true) {
                Maybe.Some(xs) => xs[0] + xs[1],
                Maybe.None => 0,
            }
        }
    "#,
    );
    for module in declared_list::source_and_wire(module) {
        let entry = module.find_function_by_name("consumer.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 41);
    }
}
