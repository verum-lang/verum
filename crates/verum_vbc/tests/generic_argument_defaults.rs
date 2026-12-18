//! Default and inactive-variant arguments retain actual producer declarations.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
    module::VbcModule,
};

fn compiler() -> VbcCodegen {
    VbcCodegen::with_config(CodegenConfig::new("fixture").with_validation().with_strict_codegen())
}

fn compile(source: &str) -> Result<VbcModule, CodegenError> {
    compiler().compile_module(&Parser::new(source).parse_module().unwrap())
}

fn source_and_wire(module: VbcModule, expected: i64) {
    verum_vbc::validate::validate_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    for module in [module, decoded] {
        verum_vbc::validate::validate_module(&module).unwrap();
        let entry = module.find_function_by_name("fixture.probe")
            .or_else(|| module.find_function_by_name("fixture.consumer.probe")).unwrap();
        let actual = Interpreter::new(Arc::new(module)).execute_function(entry).unwrap();
        assert_eq!(actual.try_as_i64(), Some(expected));
    }
}

#[test]
fn returned_record_infers_each_local_from_its_instantiated_field() {
    let declarations = r#"
        type Witness<T> is { bytes: Int };
        type Pair<A, B> is { small: Witness<A>, wide: Witness<B> };
        fn witness<T>() -> Witness<T> { Witness { bytes: T.size } }
    "#;
    let correct = format!(r#"{declarations}
        fn assemble() -> Pair<UInt8, UInt64> {{
            let wide = witness<UInt16>();
            assert(wide.bytes == 2);
            let wide = witness();
            let small = witness();
            Pair {{ wide: wide, small }}
        }}
        fn probe() -> Int {{
            let pair = assemble();
            pair.small.bytes * 100 + pair.wide.bytes
        }}
    "#);
    source_and_wire(compile(&correct).unwrap(), 108);
    let conflicting = format!(r#"{declarations}
        fn assemble() -> Pair<UInt8, UInt64> {{
            let both = witness();
            Pair {{ wide: both, small: both }}
        }}
    "#);
    assert!(compile(&conflicting).is_err(), "conflicting fields selected an arbitrary type argument");
}

#[test]
fn omitted_concrete_default_preserves_inferred_and_explicit_witnesses() {
    source_and_wire(compile(r#"
        fn selected<T>(value: T, extra: Int = 41) -> Int { extra + T.size }
        fn probe() -> Int { selected(true) + selected<Int>(7) }
    "#).unwrap(), 91);
}

#[test]
fn emitted_default_binds_an_otherwise_unconstrained_generic_slot() {
    // The result is always Int, so no expected-result equation can supply T.
    source_and_wire(compile(r#"
        fn selected<T>(value: T = 41) -> Int { T.size }
        fn probe() -> Int { selected() }
    "#).unwrap(), 8);
    source_and_wire(compile(r#"
        type Payload is { first: Int, second: Int };
        fn selected<T>(value: T = Payload { first: 3, second: 7 }) -> Int { T.size }
        fn probe() -> Int { selected() - Payload.size }
    "#).unwrap(), 0);
}

#[test]
fn generic_defaults_remain_with_the_selected_declaration_owner() {
    let provider = Parser::new("module fixture.provider; public fn selected<T>(value:T=41)->Int {T.size}")
        .parse_module().unwrap();
    let sibling = Parser::new("module fixture.sibling; public fn selected<T>(value:T=false)->Int {T.size}")
        .parse_module().unwrap();
    let consumer = Parser::new("module fixture.consumer; mount fixture.provider.selected; public fn probe()->Int {selected()}")
        .parse_module().unwrap();
    for reverse in [false, true] {
        let mut files = [("fixture", &provider), ("fixture", &sibling), ("fixture", &consumer)];
        if reverse { files.reverse(); }
        let mut generator = compiler();
        generator.initialize();
        generator.collect_owned_unit_declarations(&files).unwrap();
        generator.resolve_pending_imports();
        generator.compile_owned_unit_items(&files, ItemFailurePolicy::Strict).unwrap();
        source_and_wire(generator.finalize_module().unwrap(), 8);
    }
}

#[test]
fn omitted_required_extra_and_conflicting_default_arguments_are_refused() {
    for source in [
        "fn selected<T>(value:T, extra:Int=41)->Int {T.size} fn probe()->Int {selected()}",
        "fn selected<T>(value:T=41)->Int {T.size} fn probe()->Int {selected(1,2)}",
        "fn selected<T>(value:T, other:T=41)->Int {T.size} fn probe()->Int {selected(true)}",
        "fn selected<T>(value:T=41)->Int {T.size} fn probe()->Int {selected<Bool>()}",
        "fn selected<T>(value:T)->Int {T.size} fn probe()->Int {selected<Bool>(41)}",
        "fn selected<T>(value:T)->Int {T.size} fn probe()->Int {let value=41; selected<Bool>(value)}",
        "fn selected<T>(value:T)->Int {T.size} fn probe()->Int {selected<Int>(false)}",
    ] {
        assert!(compile(source).is_err(), "unproved default argument accepted: {source}");
    }
}

#[test]
fn contextual_numeric_arguments_and_defaults_obey_the_selected_range() {
    source_and_wire(compile(r#"
        fn selected<T>(value:T=41)->Int {T.size}
        fn probe()->Int {selected<UInt8>()+selected<UInt8>(255)+selected<Int8>(-128)}
    "#).unwrap(), 3);
    for call in ["selected<UInt8>(256)", "selected<Int8>(128)", "selected<UInt8>(-1)"] {
        assert!(compile(&format!("fn selected<T>(value:T)->Int {{T.size}} fn probe()->Int {{{call}}}")).is_err(),
            "out-of-range argument accepted: {call}");
    }
    assert!(compile("fn selected<T>(value:T=256)->Int {T.size} fn probe()->Int {selected<UInt8>()}").is_err());
}

#[test]
fn method_and_constructor_arguments_cannot_overwrite_explicit_witnesses() {
    for source in [
        "type Holder<T> is (T); fn probe()->Int {let value=Holder<Bool>(41); 0}",
        "type Receiver is (); implement Receiver {fn selected<T>(&self,value:T)->Int {T.size}} fn probe()->Int {Receiver().selected<Bool>(41)}",
    ] {
        assert!(compile(source).is_err(), "contradictory explicit witness accepted: {source}");
    }
    source_and_wire(compile(r#"
        type Receiver is ();
        implement Receiver {fn selected<T>(&self,value:T)->Int {T.size}}
        fn probe()->Int {Receiver().selected<UInt8>(255)}
    "#).unwrap(), 1);
}

#[test]
fn explicit_holes_are_checked_against_actual_operand_declarations() {
    source_and_wire(compile(r#"
        type Holder<T> is { value:T };
        fn selected<T>(value:T)->Int {T.size}
        fn probe()->Int {selected<_>(41)+selected<Holder<_>>(Holder{value:7})}
    "#).unwrap(), 16);
    assert!(compile(r#"
        type Holder<T> is { value:T };
        fn selected<T>(value:T)->Int {T.size}
        fn probe()->Int {selected<Holder<_>>(true)}
    "#).is_err());
}

#[test]
fn inactive_variants_use_the_actual_owner_and_contextual_arguments() {
    source_and_wire(compile(r#"
        type Packet<T> is Empty | Number(Int) | Held(T);
        fn selected<T>(value:T)->Int {1}
        fn probe()->Int {
            selected<Packet<Bool>>(Packet.Empty) + selected<Packet<Int>>(Packet.Number(27))
        }
    "#).unwrap(), 2);
}

#[test]
fn inactive_variants_cannot_invent_arguments_or_change_nominal_owner() {
    for argument in ["Packet.Empty", "Other.Empty", "Other.Number(27)"] {
        let call = if argument == "Packet.Empty" {
            "selected(Packet.Empty)".to_owned()
        } else {
            format!("selected<Packet<Int>>({argument})")
        };
        let source = format!(r#"
            type Packet<T> is Empty | Number(Int) | Held(T);
            type Other<T> is Empty | Number(Int) | Held(T);
            fn selected<T>(value:T)->Int {{1}}
            fn probe()->Int {{{call}}}
        "#);
        assert!(compile(&source).is_err(), "unproved constructor accepted: {call}");
    }
}

#[test]
fn byte_and_character_literals_supply_distinct_generic_witnesses() {
    let module = compile(r#"
        fn width<T>(value: T) -> Int { T.size }
        fn probe() -> Int {
            let byte = b'+';
            let character = '+';
            if width(byte) != 1 || width(b'+') != 1 { return 0; }
            if width<Byte>(b'+') != 1 || width<Char>('+') != Char.size { return 0; }
            if width(character) == Char.size && width('+') == Char.size { 1 } else { 0 }
        }
    "#).unwrap();
    source_and_wire(module, 1);

    for call in ["width<Char>(b'+')", "width<Byte>('+')"] {
        let source = format!("fn width<T>(value:T)->Int {{T.size}} fn probe()->Int {{{call}}}");
        assert!(compile(&source).is_err(), "accepted mismatched literal: {call}");
    }
}

#[test]
fn byte_strings_retain_their_shared_slice_and_structural_length() {
    let module = compile(r#"
        fn same<T>(value:T) -> T { value }
        fn offset(pos:Int) -> Int { pos }
        fn first(bytes:&[Byte]) -> Int { bytes[0] as Int }
        fn probe() -> Int {
            let marker = b"\xFF\0A";
            let saved = same(marker);
            let start = 7 + marker.len();
            offset(start) + first(saved) + (saved[1] as Int) + b"".len()
        }
    "#).unwrap();
    source_and_wire(module, 265);

    for call in [r#"same<Text>(b"\xFF")"#, r#"change(b"\xFF")"#] {
        let source = format!(r#"
            fn same<T>(value:T) -> T {{ value }}
            fn change(bytes:&mut [Byte]) {{ bytes[0] = 0_u8; }}
            fn probe() {{ {call}; }}
        "#);
        assert!(compile(&source).is_err(), "accepted incompatible byte string: {call}");
    }
}

#[test]
fn byte_slice_constants_keep_their_borrow_on_normal_and_unwind_paths() {
    use verum_vbc::{Instruction, TypeId, TypeRef, bytecode::decode_instructions, drop_plan};
    use verum_vbc::types::{CbgrTier, Mutability};

    let module = compile(r#"
        const MAGIC: &[Byte] = b"ustar\0";
        const VERSION: &[Byte] = b"00";
        fn count(n: Int) -> Int { n }
        fn probe() -> Int {
            let magic = MAGIC;
            let version = VERSION;
            count(magic.len() + version.len()) + (magic[0] as Int) + (version[1] as Int)
        }
    "#).unwrap();
    let slice = TypeRef::Slice(verum_common::Heap::new(TypeRef::Concrete(TypeId::U8)));
    let borrowed = TypeRef::reference(slice.clone(), Mutability::Immutable, CbgrTier::Tier0);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [&module, &wire] {
        let probe = image.get_function(image.find_function_by_name("fixture.probe").unwrap()).unwrap();
        let start = probe.bytecode_offset as usize;
        let body = decode_instructions(&image.bytecode[start..start + probe.bytecode_length as usize]).unwrap();
        for instruction in &body {
            if let Instruction::DropTyped { type_ref, .. } = instruction {
                drop_plan::build(image, type_ref).expect("all cleanup paths need a concrete owner");
            }
        }
        for name in ["fixture.MAGIC", "fixture.VERSION"] {
            let constant = image.get_function(image.find_function_by_name(name).unwrap()).unwrap();
            assert!(constant.is_const);
            assert_eq!(constant.return_type, slice);
            assert_eq!(constant.semantic_return.as_ref(), Some(&borrowed));
        }
        assert!(drop_plan::build(image, &slice).is_err(), "bare storage is not a borrow");
    }
    source_and_wire(module, 173);
}

#[test]
fn only_compatible_slice_parameters_accept_a_borrowed_constant() {
    let source = r#"
        const BYTES: &[Byte] = b"AB";
        fn first(bytes: &[Byte]) -> Int { bytes[0] as Int }
        fn change(bytes: &mut [Byte]) { bytes[0] = 0_u8; }
        fn words(data: &[UInt16]) -> Int { data.len() }
    "#;
    source_and_wire(compile(&format!(r#"{source}
        fn probe() -> Int {{
            let named: &[Byte] = BYTES;
            first(named) + first(BYTES)
        }}
    "#)).unwrap(), 130);
    for call in ["change(BYTES)", "words(BYTES)"] {
        let rejected = format!("{source} fn probe() {{ {call}; }}");
        assert!(compile(&rejected).is_err(), "accepted incompatible constant: {call}");
    }
}

fn variant_local_images(source: &str, expected: i64) {
    source_and_wire(compile(source).unwrap(), expected);
    let ast = Parser::new(source).parse_module().unwrap();
    let mut unit = compiler();
    unit.collect_unit_declarations(&[&ast]).unwrap();
    unit.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
        .unwrap();
    source_and_wire(unit.finalize_module_from_state().unwrap(), expected);
}

#[test]
fn an_empty_local_has_a_complete_declaration_before_either_branch() {
    for annotation in ["", ": Maybe<Int>"] {
        let source = r#"
            type Maybe<T> is None | Some(T);
            type StoredAlignment is { align: Maybe<Int> };
            fn alignment(flag: Bool) -> Maybe<StoredAlignment> {
                let mut alignANNOTATION = Maybe.None;
                if flag { align = Maybe.Some(4); }
                Maybe.Some(StoredAlignment { align })
            }
            fn read_alignment(flag: Bool) -> Int {
                match alignment(flag) {
                    Maybe.Some(stored) => match stored.align {
                        Maybe.None => 69,
                        Maybe.Some(n) => n,
                    },
                    Maybe.None => 0,
                }
            }
            fn probe() -> Int { read_alignment(false) + read_alignment(true) }
        "#
        .replace("ANNOTATION", annotation);
        variant_local_images(&source, 73);
    }
}

#[test]
fn later_payload_and_record_uses_resolve_their_own_empty_constructor() {
    variant_local_images(
        r#"
        type Packet<T> is Vacant | Item(T);
        type Holder is { packet: Packet<Bool> };
        fn classify(flag: Bool, n: Int) -> Int {
            let mut slot = Packet.Vacant;
            if flag { slot = Packet.Item(n); }
            if !flag {
                let slot = Packet.Vacant;
                let other = Holder { packet: slot };
                assert(other.packet is Packet.Vacant);
            }
            match slot { Packet.Item(value) => value, Packet.Vacant => 70 }
        }
        fn probe() -> Int { classify(true, 3) + classify(false, 3) }
    "#,
        73,
    );
}

#[test]
fn contradictory_or_unconstrained_empty_locals_fail_before_execution() {
    for body in [
        "let slot = Packet.Vacant;",
        "let slot = Packet.Vacant; let pair = Fields { a: slot, b: slot };",
        "let slot = Packet.Vacant; let holder = Foreign { payload: slot };",
        "let mut slot = Packet.Vacant; if flag { slot = Packet.Item(3); }
         else { slot = Packet.Item(false); }",
        "let mut slot = Packet.Vacant; if flag { slot = Packet.Item(3); }
         else { slot = Other.Item(3); }",
        "let mut slot = Packet.Vacant; if flag {
            let mut slot: Packet<Int> = Packet.Vacant; slot = Packet.Item(4);
         }",
    ] {
        let source = format!(
            r#"
            type Packet<T> is Vacant | Item(T);
            type Other<T> is Vacant | Item(T);
            type Fields is {{ a: Packet<Int>, b: Packet<Bool> }};
            type Foreign is {{ payload: Other<Int> }};
            fn rejected(flag: Bool) -> Int {{ {body} 0 }}
        "#
        );
        let error = compile(&source)
            .err()
            .unwrap_or_else(|| panic!("accepted {body}"));
        assert!(error.to_string().contains("variant"), "{body}: {error}");
        assert!(error.span.is_some(), "{body}: missing source location");
    }
}
