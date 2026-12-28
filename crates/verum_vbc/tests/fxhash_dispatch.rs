//! A matching digest alone cannot distinguish the bulk override from the
//! default loop. Observe the method frame selected by Text.hash as well.
#![cfg(feature = "codegen")]

use verum_common::runtime_diagnostics::MethodDispatchOutcome;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, VbcModule, bytecode::decode_instructions, codegen::VbcCodegen,
    deserialize::deserialize_module_validated, instruction::ArithSubOpcode,
    interpreter::Interpreter, serialize::serialize_module, types::ProtocolId, value::Value,
};

fn program() -> VbcModule {
    let protocols = include_str!("../../../core/base/protocols.vr");
    let protocols = &protocols[protocols.find("public type Hash is protocol").unwrap()..];
    let protocols = &protocols[..protocols.find("// Clone Protocol").unwrap()];
    let text = include_str!("../../../core/text/text.vr");
    let text = &text[text.find("implement Hash for Text").unwrap()..];
    let text = &text[..text.find("implement Default for Text").unwrap()];
    let client = r#"
        type Recorder is { state: Int };
        implement Hasher for Recorder {
            fn write_byte(&mut self, byte: Byte) {
                self.state = (self.state * 257 + (byte as Int)) % 65521;
            }
            fn finish(&self) -> Int { self.state }
        }
        fn feed<T: Hash>(input: &T, sink: &mut Hasher) { input.hash(sink); }
        fn direct_default(input: Text) -> Int {
            let mut h = DefaultHasher { state: 23 };
            input.hash(&mut h);
            h.finish()
        }
        fn direct_custom(input: Text) -> Int {
            let mut h = Recorder { state: 23 };
            input.hash(&mut h);
            h.finish()
        }
        fn bound_default(input: Text) -> Int {
            let mut h = DefaultHasher { state: 23 };
            feed(&input, &mut h);
            h.finish()
        }
        fn bound_custom(input: Text) -> Int {
            let mut h = Recorder { state: 23 };
            feed(&input, &mut h);
            h.finish()
        }
    "#;
    let source = format!("{protocols}\n{text}\n{client}");
    let parsed = Parser::new(&source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&parsed).unwrap();
    deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap()
}

fn check(entries: [&str; 2]) {
    let module = program();
    let id = |name: &str| {
        module
            .types
            .iter()
            .find(|ty| module.get_string(ty.name) == Some(name))
            .unwrap()
            .id
    };
    let hasher = ProtocolId(id("Hasher").0);
    let writes = ["DefaultHasher", "Recorder"].map(|owner| {
        let target = module
            .implementation_method(id(owner), hasher, "write", None)
            .unwrap()
            .unwrap();
        let function = module.get_function(target).unwrap();
        let start = function.bytecode_offset as usize;
        let code = &module.bytecode[start..start + function.bytecode_length as usize];
        let bulk = decode_instructions(code)
            .unwrap()
            .iter()
            .filter(|op| {
                matches!(op, Instruction::ArithExtended { sub_op, .. }
                if *sub_op == ArithSubOpcode::FxHashBytes.to_byte())
            })
            .count();
        assert_eq!(bulk, usize::from(owner == "DefaultHasher"));
        target.0
    });
    assert_ne!(writes[0], writes[1]);
    let functions = entries.map(|name| module.find_function_by_name(name).unwrap());
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    // Alternate receiver types at the same write site, including on a warm VM.
    for text in ["a", "π\0hello世界", "", "a"] {
        let bulk = text.bytes().fold(23u64, |state, b| {
            (state.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95)
        }) as i64;
        let custom = text
            .bytes()
            .fold(23i64, |state, b| (state * 257 + i64::from(b)) % 65521);
        if !text.is_empty() {
            assert_ne!(bulk, custom);
        }
        for (index, expected) in [bulk, custom].into_iter().enumerate() {
            vm.state.enable_method_dispatch_profile(16).unwrap();
            let input = Value::from_small_string(text).unwrap_or_else(|| {
                Value::from_ptr(vm.state.heap.alloc_text(text.as_bytes()).unwrap().as_ptr())
            });
            let result = vm
                .execute_function_with_args(functions[index], &[input])
                .unwrap();
            let report = vm.state.method_dispatch_report().unwrap();
            assert_eq!(
                result.try_as_i64(),
                Some(expected),
                "{} {text:?} {report:?}",
                entries[index]
            );
            assert_eq!(report.dropped_calls, 0);
            let mut calls = report.rows.iter().filter(|row| {
                row.function
                    .as_deref()
                    .is_some_and(|name| name.ends_with("Text.hash"))
                    && row
                        .selector
                        .as_deref()
                        .is_some_and(|name| name.ends_with(".write"))
            });
            let write = calls
                .next()
                .unwrap_or_else(|| panic!("missing Text.hash → write in {report:?}"));
            assert_eq!(
                write.outcome,
                MethodDispatchOutcome::EnteredFrame {
                    function_id: writes[index]
                }
            );
            assert_eq!(write.count, 1);
            assert!(calls.next().is_none());
        }
    }
}

#[test]
fn concrete_text_hash_enters_the_selected_write() {
    check(["direct_default", "direct_custom"]);
}

#[test]
fn bound_text_hash_enters_the_selected_write() {
    check(["bound_default", "bound_custom"]);
}

#[test]
fn text_byte_views_supply_only_their_declared_immutable_elements() {
    for (param, receiver, message) in [
        ("&[Int]", "Text", "slice argument element differs"),
        ("&mut [Byte]", "Text", "mutable slice parameter"),
        ("&[Byte]", "Decoy", "explicit source borrow"),
    ] {
        let source = format!(
            r#"
            type Decoy is {{ value: Int }};
            implement Decoy {{ fn as_bytes(&self) -> Int {{ self.value }} }}
            fn consume(bytes: {param}) {{}}
            fn probe(input: {receiver}) {{ consume(input.as_bytes()); }}
            "#
        );
        let parsed = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::new().compile_module(&parsed).unwrap_err();
        assert!(error.to_string().contains(message), "{source}: {error}");
        let span = error.span.unwrap();
        assert_eq!(
            &source[span.start as usize..span.end as usize],
            "input.as_bytes()"
        );
    }
}

#[test]
fn record_name_and_size_do_not_override_user_scalar_methods() {
    let parsed = Parser::new(
        r#"
        type DefaultHasher is { state: Int };
        implement DefaultHasher {
            fn write_byte(&mut self, b: Byte) { self.state += (b as Int) + 1; }
            fn write_int(&mut self, n: Int) { self.state += n * 3; }
            fn finish(&self) -> Int { self.state + 5 }
        }
        fn probe(seed: Int) -> Int {
            let mut h = DefaultHasher { state: seed };
            h.write_byte(7 as Byte);
            h.write_int(2);
            h.finish()
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&parsed).unwrap();
    let module = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    let probe = module.find_function_by_name("probe").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    for seed in [23, 1, -5, 23] {
        let result = vm
            .execute_function_with_args(probe, &[Value::from_i64(seed)])
            .unwrap();
        assert_eq!(result.as_i64(), seed + 19);
    }
}
