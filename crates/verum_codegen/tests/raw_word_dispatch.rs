//! The selected declaration owns a call. Only a registered operation may
//! read or write an integer at a supplied address.
use std::sync::Arc;
use verum_codegen::llvm::{LlvmLoweringError, LoweringConfig, VbcToLlvmLowering};
use verum_common::{List, Text};
#[allow(dead_code)]
#[path = "support/native_library.rs"]
mod native_library;
use verum_fast_parser::Parser;
use verum_llvm::{
    context::Context,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::{
    Instruction, Value, VbcModule,
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    instruction::MemSubOpcode as Mem,
    interpreter::{Interpreter, InterpreterError},
    serialize::serialize_module,
};

const SENTINEL: u64 = 0x0102_0304_0506_0708;

fn routes(source: &str) -> [VbcModule; 2] {
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    verum_vbc::validate::validate_module(&module).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    [module, wire]
}

fn inspect(source: &str, checks: &[(&str, i64, u64)], verify: impl Fn(&VbcModule, &str, &str)) {
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    for module in routes(source) {
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("raw_words").with_debug_info(false),
        );
        lower.lower_module(&module).expect("source and runtime");
        let native = lower.into_module();
        native.verify().unwrap();
        for &(name, _, _) in checks {
            let function = native.get_function(name).expect(name);
            let body = function.print_to_string();
            verify(&module, name, body.to_str().unwrap());
        }
        for &(name, expected, stored) in checks {
            let id = module.find_function_by_name(name).expect(name);
            let mut vm_word = SENTINEL;
            let address = std::ptr::from_mut(&mut vm_word) as i64;
            let result = Interpreter::new(Arc::new(module.clone()))
                .execute_function_with_args(id, &[Value::from_i64(address)])
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(expected), "{name} interpreter");
            assert_eq!(vm_word, stored, "{name} interpreter storage");
        }
        // Resolve the direct source entries, including the first-class
        // aliases, before the linked harness adds its own export wrappers.
        let word = context.i64_type();
        let signature = word.fn_type(&[word.into()], false);
        let roots: List<_> = checks.iter().map(|&(name, _, _)| (name, signature)).collect();
        let engine = verum_codegen::llvm::jit::prepare(native.clone(), roots.as_slice())
            .expect("materialized word probes");
        for &(name, expected, stored) in checks {
            let mut jit_word = SENTINEL;
            // SAFETY: prepare checked i64(i64) for each root. Only this
            // independent, aligned fixture word is passed to each probe.
            let actual = unsafe {
                engine
                    .get_function::<unsafe extern "C" fn(i64) -> i64>(name)
                    .unwrap()
                    .call(std::ptr::from_mut(&mut jit_word) as i64)
            };
            assert_eq!(actual, expected, "{name} JIT");
            assert_eq!(jit_word, stored, "{name} JIT storage");
        }
        let names: List<Text> = checks
            .iter()
            .map(|(name, _, _)| format!("word_probe_{name}").into())
            .collect();
        let exports: List<_> = checks
            .iter()
            .zip(&names)
            .map(|(&(name, _, _), symbol)| (name, symbol.as_str()))
            .collect();
        native_library::with_lowered_library(&context, &native, exports.as_slice(), |library| {
            for (&(name, expected, stored), symbol) in checks.iter().zip(&names) {
                let mut native_word = SENTINEL;
                // SAFETY: each probe has one Int argument and an Int result.
                // This live, aligned word also covers the widest authorized access.
                let actual = unsafe {
                    let probe = library
                        .get::<unsafe extern "C" fn(i64) -> i64>(symbol.as_bytes())
                        .unwrap();
                    probe(std::ptr::from_mut(&mut native_word) as i64)
                };
                assert_eq!(actual, expected, "{name} native");
                assert_eq!(native_word, stored, "{name} native storage");
            }
        });
    }
}

#[test]
fn same_leaf_and_qualified_bodies_remain_calls_even_for_the_old_raw_names() {
    let source = r#"
        fn __load_byte(p: Int) -> Int { 11 }
        fn __load_i32(p: Int) -> Int { 13 }
        fn __load_i64(p: Int) -> Int { 17 }
        fn __store_byte(p: Int, n: Int) -> Int { n + 1 }
        fn __store_i32(p: Int, n: Int) -> Int { n + 2 }
        fn __store_i64(p: Int, n: Int) -> Int { n + 3 }
        module other {
            public fn __load_i64(p: Int) -> Int { 89 }
            public fn __store_i64(p: Int, n: Int) -> Int { n + 7 }
        }
        fn reads(p: Int) -> Int { __load_byte(p) + __load_i32(p) + __load_i64(p) }
        fn writes(p: Int) -> Int { __store_byte(p, 2) + __store_i32(p, 3) + __store_i64(p, 4) }
        fn qualified(p: Int) -> Int { other.__load_i64(p) + other.__store_i64(p, 5) }
    "#;
    inspect(
        source,
        &[
            ("reads", 41, SENTINEL),
            ("writes", 15, SENTINEL),
            ("qualified", 101, SENTINEL),
        ],
        |_, name, ir| {
            let calls: &[&str] = match name {
                "reads" => &["__load_byte", "__load_i32", "__load_i64"],
                "writes" => &["__store_byte", "__store_i32", "__store_i64"],
                "qualified" => &["other.__load_i64", "other.__store_i64"],
                _ => unreachable!(),
            };
            for target in calls {
                assert!(ir.contains(&format!("@{target}(")), "{ir}");
            }
        },
    );
}

#[test]
fn direct_and_first_class_aliases_use_the_registered_width_and_sign() {
    let source = r#"
        @intrinsic("load_byte") fn fetch_byte(p: Int) -> Int;
        @intrinsic("store_byte") fn emit_byte(p: Int, n: Int) -> Int;
        @intrinsic("load_i32") fn fetch_signed(p: Int) -> Int;
        @intrinsic("store_i32") fn emit_signed(p: Int, n: Int) -> Int;
        @intrinsic("load_i64") fn fetch_word(p: Int) -> Int;
        @intrinsic("store_i64") fn emit_word(p: Int, n: Int) -> Int;
        fn narrow(p: Int) -> Int { emit_byte(p, 457); fetch_byte(p) }
        fn signed_word(p: Int) -> Int { emit_signed(p, -37); fetch_signed(p) }
        fn full_word(p: Int) -> Int { emit_word(p, 4294967331); fetch_word(p) }
        fn indirect(p: Int) -> Int {
            let put = emit_signed;
            let get = fetch_signed;
            put(p, -37);
            get(p)
        }
    "#;
    let mut byte = SENTINEL.to_ne_bytes();
    byte[0] = 201;
    let mut signed = SENTINEL.to_ne_bytes();
    signed[..4].copy_from_slice(&(-37i32).to_ne_bytes());
    inspect(
        source,
        &[
            ("narrow", 201, u64::from_ne_bytes(byte)),
            ("signed_word", -37, u64::from_ne_bytes(signed)),
            ("full_word", 4294967331, 4294967331),
            ("indirect", -37, u64::from_ne_bytes(signed)),
        ],
        |module, name, ir| {
            let fd = module
                .get_function(module.find_function_by_name(name).unwrap())
                .unwrap();
            let start = fd.bytecode_offset as usize;
            let body = verum_vbc::bytecode::decode_instructions(
                &module.bytecode[start..start + fd.bytecode_length as usize],
            )
            .unwrap();
            let raw: List<_> = body
                .iter()
                .filter_map(|op| match op {
                    Instruction::MemExtended { sub_op, .. } if (0x20..=0x25).contains(sub_op) => {
                        Some(*sub_op)
                    }
                    _ => None,
                })
                .collect();
            let (store, load) = match name {
                "narrow" => (Mem::RawStoreU8, Mem::RawLoadU8),
                "signed_word" => (Mem::RawStoreI32, Mem::RawLoadI32),
                "full_word" => (Mem::RawStoreI64, Mem::RawLoadI64),
                "indirect" => {
                    assert!(raw.is_empty(), "expected actual function values: {body:?}");
                    assert!(
                        body.iter().any(|op| matches!(
                            op,
                            Instruction::CallR { .. }
                                | Instruction::CallClosure { .. }
                                | Instruction::CallClosureTyped { .. }
                        )),
                        "{body:?}"
                    );
                    return;
                }
                _ => unreachable!(),
            };
            assert_eq!(raw.as_slice(), [store.to_byte(), load.to_byte()], "{ir}");
        },
    );
}

#[test]
fn a_retired_spelling_is_not_an_intrinsic_identity() {
    for module in routes(
        r#"
        @intrinsic("__load_i64") fn rejected(p: Int) -> Int;
        fn probe(p: Int) -> Int { let read = rejected; read(p) }
    "#,
    ) {
        let mut word = 17u64;
        let address = std::ptr::from_mut(&mut word) as i64;
        let id = module.find_function_by_name("probe").unwrap();
        let result = Interpreter::new(Arc::new(module.clone()))
            .execute_function_with_args(id, &[Value::from_i64(address)]);
        assert!(
            matches!(&result, Err(InterpreterError::UnsupportedIntrinsic { intrinsic, .. })
            if intrinsic.as_str() == "__load_i64"),
            "{result:?}"
        );
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(&context, LoweringConfig::debug("refused_raw"));
        let error = lower.lower_module(&module).unwrap_err();
        assert!(
            matches!(&error, LlvmLoweringError::UnsupportedIntrinsic { intrinsic, .. }
            if intrinsic.as_str() == "__load_i64"),
            "{error}"
        );
    }
}

#[test]
fn unresolved_core_suffix_cannot_synthesize_a_raw_memory_access() {
    use verum_vbc::module::{FunctionId, XMOD_CALL_ID_BAND_BASE};
    let mut module = VbcModule::new("unresolved".into());
    let name = module.intern_string("core.unrelated.load_i64");
    module
        .external_function_names
        .push((FunctionId(XMOD_CALL_ID_BAND_BASE), name));
    assert_eq!(module.synthesize_intrinsic_band_wrappers(), 0);
    assert!(module.resolve_band_id(XMOD_CALL_ID_BAND_BASE).is_none());

    let forged = module.intern_string("__band_wrapper$core$unrelated$load_i64");
    module.add_function(verum_vbc::FunctionDescriptor::new(forged));
    assert_eq!(module.synthesize_intrinsic_band_wrappers(), 0);
    assert!(module.resolve_band_id(XMOD_CALL_ID_BAND_BASE).is_none());
}

#[test]
fn malformed_raw_result_is_rejected_before_execution() {
    for mut module in routes(
        r#"
        @intrinsic("load_i64") fn fetch_word(p: Int) -> Int;
        fn probe(p: Int) -> Int { let read = fetch_word; read(p) }
    "#,
    ) {
        let id = module.find_function_by_name("fetch_word").unwrap();
        let declaration = module.get_function_mut(id).unwrap();
        declaration.return_type = verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::BOOL);
        let error = verum_vbc::validate::validate_module(&module).unwrap_err();
        let message = error.to_string();
        assert!(
            message.contains("load_i64 requires (Int) -> Int"),
            "{message}"
        );
    }
}

#[test]
fn byte_spans_lower_to_guarded_llvm_operations_for_both_images() {
    let source = r#"
        fn copy_part(p: Int) -> Int { @intrinsic("memcpy", p + 4, p, 4); 1 }
        fn slide(p: Int) -> Int { @intrinsic("memmove", p + 1, p, 7); 2 }
        fn paint(p: Int) -> Int { @intrinsic("memset", p + 1, 511, 6); 3 }
    "#;
    let mut copied = SENTINEL.to_ne_bytes();
    copied.copy_within(0..4, 4);
    let mut moved = SENTINEL.to_ne_bytes();
    moved.copy_within(0..7, 1);
    let mut filled = SENTINEL.to_ne_bytes();
    filled[1..7].fill(255);
    inspect(
        source,
        &[
            ("copy_part", 1, u64::from_ne_bytes(copied)),
            ("slide", 2, u64::from_ne_bytes(moved)),
            ("paint", 3, u64::from_ne_bytes(filled)),
        ],
        |_, name, ir| {
            let expected = match name {
                "copy_part" => "llvm.memcpy.",
                "slide" => "llvm.memmove.",
                "paint" => "llvm.memset.",
                _ => unreachable!(),
            };
            assert!(ir.contains(expected) && ir.contains("llvm.trap"), "{ir}");
        },
    );
}
