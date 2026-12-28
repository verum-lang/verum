//! Packed local allocations retain their source array declaration beside a real List.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_ast::{FileId, ItemKind};
use verum_fast_parser::FastParser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn compile(body: &str) -> Result<VbcModule, verum_vbc::codegen::CodegenError> {
    let mut list = FastParser::new()
        .parse_module_str(
            include_str!("../../../core/collections/list.vr"),
            FileId::new(1),
        )
        .unwrap();
    list.items.retain(|item| {
        matches!(&item.kind, ItemKind::Module(_))
            || matches!(&item.kind, ItemKind::Type(decl) if decl.name.name == "List")
    });
    assert_eq!(
        list.items
            .iter()
            .filter(|item| matches!(&item.kind, ItemKind::Type(_)))
            .count(),
        1
    );
    let source = FastParser::new()
        .parse_module_str(&format!("module app; {body}"), FileId::new(2))
        .unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app").with_validation());
    let units = [&list, &source];
    codegen.collect_unit_declarations(&units)?;
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict)?;
    codegen.finalize_module_from_state()
}
fn execute(body: &str) {
    execute_image(compile(body).expect("declared fixed array must not become a List"));
}

fn execute_image(module: VbcModule) {
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    for module in [module, wire] {
        verum_vbc::validate::validate_module(&module).unwrap();
        let entry = module.find_function_by_name("app.main").unwrap();
        let mut vm = Interpreter::new(Arc::new(module));
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
#[test]
fn annotated_byte_array_repeats_keep_the_selected_array() {
    execute("fn main()->Int { let data:[Byte;4]=[73_u8;4]; let part=&data[..]; part[3] as Int }");
}
#[test]
fn annotated_byte_array_literals_keep_the_selected_array() {
    execute(
        "fn main()->Int { let data:[Byte;4]=[1_u8,2_u8,3_u8,73_u8]; let part=&data[..]; part[3] as Int }",
    );
}
#[test]
fn nonconstant_byte_array_repeats_keep_the_selected_array() {
    execute(
        "fn byte()->Byte {73_u8} fn main()->Int {let value=byte(); let data:[Byte;4]=[value;4]; let part=&data[..]; part[3] as Int}",
    );
}
#[test]
fn user_byte_array_factory_runs_even_when_named_zeroed() {
    execute(
        r#"
        fn zeroed(calls: &mut Int) -> [Byte; 2] {
            *calls = *calls + 1;
            [7_u8, 9_u8]
        }
        fn main() -> Int {
            let mut calls = 0;
            let bytes: [Byte; 2] = zeroed(&mut calls);
            assert(calls == 1);
            assert(bytes[0] == 7_u8);
            bytes[1] as Int + 64
        }
    "#,
    );
}

#[test]
fn nullary_and_qualified_byte_array_factories_keep_their_bodies() {
    execute(
        r#"
        fn uninit() -> [Byte; 2] {
            let bytes: [Byte; 2] = [33_u8; 2];
            bytes
        }
        type Factory is {};
        implement Factory {
            fn zeroed() -> [Byte; 2] { [40_u8; 2] }
        }
        fn main() -> Int {
            let first: [Byte; 2] = uninit();
            let second: [Byte; 2] = Factory.zeroed();
            first[1] as Int + second[0] as Int
        }
    "#,
    );
}

#[test]
fn byte_array_storage_follows_the_selected_registry_operation() {
    execute(
        r#"
        @intrinsic("zeroed") unsafe fn cleared() -> [Byte; 2];
        @intrinsic("uninit") unsafe fn reserve() -> [Byte; 2];
        fn main() -> Int {
            let initial: [Byte; 2] = unsafe { cleared() };
            let mut scratch: [Byte; 2] = unsafe { reserve() };
            scratch[0] = 37_u8;
            scratch[1] = 36_u8;
            assert(initial[0] == 0_u8);
            assert(initial[1] == 0_u8);
            scratch[0] as Int + scratch[1] as Int
        }
    "#,
    );
}

#[test]
fn byte_array_intrinsic_cannot_discard_an_extra_argument() {
    use verum_vbc::codegen::{CodegenErrorKind, SkipClass};
    let call = r#"@intrinsic("zeroed", 1)"#;
    let body = format!("fn invalid() -> [Byte; 2] {{ {call} }} fn main() -> Int {{ 73 }}");
    let error = compile(&body).expect_err("a zero-operand initializer cannot discard an argument");
    assert_eq!(error.skip_class(), SkipClass::Fatal);
    assert!(
        matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(reason)
            if reason == "zeroed expected 0 operands, found 1"),
        "{error}"
    );
    let source = format!("module app; {body}");
    let span = error.span.expect("locate the invalid initializer");
    assert_eq!(span.file_id, FileId::new(2));
    assert_eq!(&source[span.start as usize..span.end as usize], call);
}

#[test]
fn annotated_wide_array_repeats_keep_the_selected_array() {
    execute("fn main()->Int {let data:[Int;4]=[73;4]; let part=&data[..]; part[3]}");
}
#[test]
fn packed_repeat_preserves_negative_seeds_and_independent_slots() {
    execute(
        r#"
        fn main() -> Int {
            let mut data: [Int; 2] = [-1; 2];
            assert(data[0] == -1);
            assert(data[1] == -1);
            data[0] = 74;
            data[0] + data[1]
        }
    "#,
    );
}

#[test]
fn packed_repeat_resolves_a_computed_seed_before_shadowing() {
    execute(
        r#"
        fn main() -> Int {
            let seed: Int = 77;
            let seed: [Int; 3] = [seed - 4; 3];
            assert(seed[0] == 73);
            assert(seed[1] == 73);
            seed[2]
        }
    "#,
    );
}

#[test]
fn packed_repeat_evaluates_a_call_once_even_at_zero_extent() {
    execute(
        r#"
        fn next(calls: &mut Int) -> Int {
            *calls = *calls + 1;
            72 + *calls
        }
        fn main() -> Int {
            let mut calls = 0;
            let values: [Int; 4] = [next(&mut calls); 4];
            assert(calls == 1);
            assert(values[0] == 73);
            assert(values[3] == 73);
            let empty: [Int; 0] = [next(&mut calls); 0];
            assert(calls == 2);
            values[2] + empty.len()
        }
    "#,
    );
}

#[test]
fn packed_repeat_preserves_width_and_signedness() {
    execute(
        r#"
        type Delta is Int16;
        fn main() -> Int {
            let seed: Delta = -3;
            let narrow: [Delta; 2] = [seed; 2];
            assert(narrow[0] as Int == -3);
            let word: UInt32 = 76_u32;
            let wide: [UInt32; 2] = [word; 2];
            narrow[1] as Int + wide[1] as Int
        }
    "#,
    );
}

#[test]
fn packed_repeat_float_calls_do_not_expand_the_bytecode_per_slot() {
    use verum_vbc::bytecode::decode_instructions;
    use verum_vbc::instruction::{Instruction, MemSubOpcode};

    let module = compile(
        r#"
        fn sample(calls: &mut Int) -> Float {
            *calls = *calls + 1;
            -1.25
        }
        fn main() -> Int {
            let mut calls = 0;
            let samples: [Float; 4096] = [sample(&mut calls); 4096];
            assert(samples[0] == -1.25);
            assert(samples[4095] == -1.25);
            72 + calls
        }
    "#,
    )
    .unwrap();
    let id = module.find_function_by_name("app.main").unwrap();
    let main = module.functions.iter().find(|f| f.id == id).unwrap();
    let start = main.bytecode_offset as usize;
    let end = start + main.bytecode_length as usize;
    let code = decode_instructions(&module.bytecode[start..end]).unwrap();
    assert_eq!(
        code.iter()
            .filter(|op| matches!(op, Instruction::MemExtended { sub_op, .. }
                if *sub_op == MemSubOpcode::TypedArrayStore.to_byte()))
            .count(),
        1
    );
    execute_image(module);
}

#[test]
fn packed_repeat_rejects_an_unresolved_seed_even_at_zero_extent() {
    let error = compile("fn main() -> Int { let empty: [Int; 0] = [missing_seed; 0]; 73 }")
        .expect_err("a missing initializer must fail compilation");
    assert!(error.to_string().contains("missing_seed"), "{error}");
}

#[test]
fn annotated_wide_array_literals_keep_the_selected_array() {
    execute("fn main()->Int {let data:[Int;4]=[1,2,3,73]; let part=&data[..]; part[3]}");
}
#[test]
fn shadowed_array_bindings_retain_their_own_element_types() {
    execute(
        "fn main()->Int {let data:[Int;2]=[31,42]; {let data:[Byte;1]=[5_u8]; assert((&data[..])[0]==5_u8);} let part=&data[..]; part[0]+part[1]}",
    );
}
#[test]
fn a_foreign_same_leaf_record_does_not_gain_array_projection() {
    let error = compile(
        "type List<T> is { value: T }; fn probe(data: &List<Int>) -> Int { data[0] } fn main() -> Int { 73 }",
    )
    .expect_err("an unrelated List declaration is not indexed storage");
    assert!(
        error.to_string().contains("no declared read projection"),
        "{error}"
    );
}

#[test]
fn packed_array_operands_keep_wide_registers_for_literals_and_repeats() {
    let mut source = verum_common::Text::from("fn main() -> Int {");
    for index in 0..270 {
        use std::fmt::Write;
        writeln!(source, "let value_{index} = {index};").unwrap();
    }
    source.push_str("
        let mut a: [Byte; 3] = [1_u8, 2_u8, 3_u8];
        let mut b: [Byte; 3] = [9_u8; 3];
        let mut c: [Int32; 2] = [17_i32, 4_i32];
        let mut d: [Int32; 2] = [21_i32; 2];
        a[0] = 11_u8;
        b[2] = a[1];
        c[1] = d[1];
        (a[0] as Int) + (b[2] as Int) + (c[0] as Int) + (c[1] as Int) + (d[0] as Int) + value_1
    }");
    let module = compile(&source).unwrap();
    let entry = module.find_function_by_name("app.main").unwrap();
    let descriptor = module.functions.iter().find(|f| f.id == entry).unwrap();
    assert!(descriptor.register_count > 256);
    execute_image(module);
}

#[test]
fn byte_array_geometry_survives_wrapping_the_record_and_returning_it() {
    for element in ["UInt8", "Byte", "Octet"] {
        let source = format!(r#"
            type Octet is UInt8;
            type Packet is {{ bytes: [{element}; 16] }};
            type Outcome<T> is Present(T) | Missing;
            fn make() -> Outcome<Packet> {{
                let mut bytes: [{element}; 16] = [0; 16];
                bytes[15] = 73;
                Outcome.Present(Packet {{ bytes }})
            }}
            fn last(packet: &Packet) -> {element} {{ packet.bytes[15] }}
            fn main() -> Int {{ match make() {{
                Outcome.Present(p) => last(&p) as Int, Outcome.Missing => 0
            }} }}
        "#);
        execute(&source);
    }
}

#[test]
fn a_fixed_array_alias_preserves_geometry_across_a_record_field() {
    execute(r#"
        type Bytes is [UInt8; 4];
        type Packet is { bytes: Bytes };
        fn last(packet: &Packet) -> UInt8 { packet.bytes[3] }
        fn main() -> Int {
            let mut bytes: Bytes = [0; 4];
            bytes[3] = 73;
            let packet = Packet { bytes };
            last(&packet) as Int
        }
    "#);
}

#[test]
fn boolean_and_character_array_fields_preserve_the_original_values() {
    execute(r#"
        type Flags is { ok: [Bool; 2], labels: [Char; 2] };
        fn read(flags: &Flags) -> Int {
            if flags.ok[1] && flags.labels[1] == 'x' { 73 } else { 0 }
        }
        fn main() -> Int {
            let flags = Flags { ok: [false, true], labels: ['a', 'x'] };
            read(&flags)
        }
    "#);
}

#[test]
fn a_record_named_like_a_scalar_does_not_acquire_packed_storage() {
    execute(r#"
        type Byte is { value: Int };
        type Packet is { rows: [app.Byte; 2] };
        fn read(p: &Packet) -> Int { p.rows[1].value }
        fn main() -> Int {
            let rows: [app.Byte; 2] = [app.Byte {value: 1}, app.Byte {value: 73}];
            let packet = Packet { rows };
            read(&packet)
        }
    "#);
}

#[test]
fn generic_element_and_runtime_extent_are_independent() {
    execute(r#"
        type Table<K, V> is { key: K, value: V };
        implement<K, V> Table<K, V> {
            fn size(pairs: [(K, V); _]) -> Int { pairs.len() }
        }
        type Triples<T> is [(T, T); 3];
        fn fixed<T>(pairs: &Triples<T>) -> Int { pairs.len() }
        fn main() -> Int {
            let triples: [(Int, Int); 3] = [(1, 2), (3, 4), (5, 6)];
            10 * Table<Int, Int>.size([(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6)]) + fixed<Int>(&triples)
        }
    "#);
}

#[test]
fn symbolic_extents_initialize_independent_nested_byte_arrays() {
    execute(r#"
        type Rows<const WIDTH: Int, const HEIGHT: Int> is { bytes: [[Byte; WIDTH]; HEIGHT] };
        implement<const WIDTH: Int, const HEIGHT: Int> Rows<WIDTH, HEIGHT> {
            fn filled(value: Byte) -> Self {
                let row: [Byte; WIDTH] = [value; WIDTH];
                Self { bytes: [row; HEIGHT] }
            }
        }
        fn main() -> Int {
            let mut rows = Rows<3, 2>.filled(5_u8);
            rows.bytes[1][2] = 68_u8;
            let empty = Rows<3, 0>.filled(11_u8);
            rows.bytes[0][2] as Int + rows.bytes[1][2] as Int + empty.bytes.len()
        }
    "#);
}

#[test]
fn a_symbolic_count_does_not_make_a_foreign_record_an_array() {
    let error = compile(r#"
        type Bucket<T> is { item: T };
        fn create<const N: Int>() -> Int {
            let wrong: Bucket<Byte> = [5_u8; N];
            wrong.item as Int
        }
        fn main() -> Int { create<3>() }
    "#).unwrap_err();
    assert!(error.to_string().contains("no declared array construction"), "{error}");
}

#[test]
fn a_symbolic_repeat_preserves_the_affine_seed_obligation() {
    let error = compile(r#"
        type affine Ticket is { number: Int };
        fn duplicate<const N: Int>(ticket: Ticket) -> Int {
            let values: [Ticket; N] = [ticket; N];
            values.len()
        }
        fn main() -> Int { duplicate<2>(Ticket { number: 73 }) }
    "#).unwrap_err();
    assert!(error.to_string().contains("cannot duplicate an exclusive element"), "{error}");
}

#[test]
fn a_symbolic_extent_packs_positional_and_repeated_numeric_elements() {
    execute(r#"
        fn total<const N: Int>(seed: Int32) -> Int {
            let terms: [Int32; N] = [seed; N];
            let additional: [Int32; N] = [1_i32, 2_i32, 3_i32];
            let components = &terms[..];
            components[2] as Int + additional[1] as Int
        }
        fn main() -> Int { total<3>(71_i32) }
    "#);
}
