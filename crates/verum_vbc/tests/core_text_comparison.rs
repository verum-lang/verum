//! Exercise the actual core.text.text protocol bodies in both interpreter images.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "support/selected_stdlib.rs"]
mod source;

use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::{
    FunctionId, Value, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    instruction::{Instruction as I, TextSubOpcode},
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage},
    serialize::serialize_module,
    types::TypeId,
};

fn comparison(module: &VbcModule, name: &str) -> FunctionId {
    let id = module
        .find_function_by_name(name)
        .unwrap_or_else(|| panic!("missing {name}"));
    let function = module.get_function(id).unwrap();
    let start = function.bytecode_offset as usize;
    let ops =
        decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize])
            .unwrap();
    for op in &ops {
        assert!(
            !matches!(
                op,
                I::CallM { .. }
                    | I::CallG { .. }
                    | I::Call { .. }
                    | I::IterNew { .. }
                    | I::IterNext { .. }
            ),
            "{name}: {op:?}"
        );
        assert!(
            !matches!(op, I::MakeVariantTyped {type_id, ..} if *type_id == TypeId::MAYBE.0),
            "{name}: {op:?}"
        );
    }
    for opcode in [TextSubOpcode::ByteLen, TextSubOpcode::AsBytes] {
        assert!(
            ops.iter()
                .any(|op| matches!(op, I::TextExtended {sub_op, ..} if *sub_op == opcode as u8)),
            "{name}: {opcode:?}"
        );
    }
    assert!(ops.iter().any(|op| matches!(op, I::GetE { .. })), "{name}");
    id
}

fn text(vm: &mut Interpreter, s: &str, force_heap: bool) -> Value {
    if !force_heap && let Some(value) = Value::from_small_string(s) {
        return value;
    }
    Value::from_ptr(vm.state.heap.alloc_text(s.as_bytes()).unwrap().as_ptr())
}

fn text_module() -> VbcModule {
    let ordering = source::nominal_declaration("base/ordering.vr", "Ordering", 0);
    let intrinsics = source::source_unit(
        "intrinsics/runtime/text.vr",
        "text_as_bytes text_byte_len",
        1,
    );
    let mut text = source::source_unit(
        "text/text.vr",
        "Text PartialEq@Text.eq Ord@Text.cmp mount:text_byte_len mount:text_as_bytes",
        2,
    );
    let probe = FastParser::new()
        .parse_module_str(
            r#"
        fn ordering_code(value: Ordering) -> Int {
            match value {
                Ordering.Less => -1,
                Ordering.Equal => 0,
                Ordering.Greater => 1,
            }
        }
    "#,
            FileId::new(4),
        )
        .unwrap();
    text.items.extend(probe.items);
    let units = [&ordering, &intrinsics, &text];
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("core"));
    codegen.initialize();
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = codegen.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}

#[test]
fn core_text_comparison_uses_bounded_storage() {
    let module = text_module();
    let eq = comparison(&module, "Text.eq");
    let cmp = comparison(&module, "Text.cmp");
    let sign = module
        .find_function_by_name("core.text.text.ordering_code")
        .unwrap();
    let mut image = InterpreterImage::decode(&serialize_module(&module).unwrap()).unwrap();
    image.prepare_dispatch();
    let long = "x".repeat(4096);
    let late = format!("{}y", &long[..4095]);
    for mut vm in [
        Interpreter::try_new(module.into()).unwrap(),
        image.instantiate(InterpreterConfig::default()).unwrap(),
    ] {
        vm.run_global_ctors().unwrap();
        for (a, b) in [
            ("", ""),
            ("", "\0"),
            ("abc", "abc"),
            ("abc", "abcd"),
            ("a\0x", "a\0y"),
            ("a\0x", "a\0x"),
            ("é", "z"),
            ("é", "e\u{301}"),
            ("世界β", "世界γ"),
            (&long, &long),
            (&long, &late),
            (&long, &long[..4095]),
        ] {
            for (left, right, mixed) in [(a, b, false), (b, a, false), (a, b, true), (b, a, true)] {
                let args = [text(&mut vm, left, mixed), text(&mut vm, right, false)];
                let before = vm.state.heap.stats().total_allocs;
                let equal = vm.execute_function_with_args(eq, &args).unwrap();
                assert_eq!(equal.try_as_bool(), Some(left == right));
                let ordering = vm.execute_function_with_args(cmp, &args).unwrap();
                // Two byte views per method, at most one backing allocation per
                // inline value and one Ordering result, independent of input length.
                let allocated = vm.state.heap.stats().total_allocs - before;
                assert!(
                    allocated <= 9,
                    "{allocated} allocations for {} / {} bytes",
                    left.len(),
                    right.len()
                );
                let code = vm.execute_function_with_args(sign, &[ordering]).unwrap();
                assert_eq!(
                    code.try_as_i64(),
                    Some(left.as_bytes().cmp(right.as_bytes()) as i64)
                );
            }
        }
    }
}
