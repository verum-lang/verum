//! Direct calls retain the selected source declaration, including receiver methods.
#[cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "support/canonical_hash_source.rs"]
mod canonical_hash_source;
use canonical_hash_source::compile;
use verum_codegen::llvm::context::FunctionContext;
use verum_codegen::llvm::instruction::lower_instruction;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_common::{Map, Text};
use verum_llvm::OptimizationLevel;
use verum_llvm::context::Context;
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_llvm::targets::{InitializationConfig, Target};
use verum_llvm::values::AnyValue;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::{Instruction, Reg, RegRange};
use verum_vbc::module::{FunctionId, VbcModule};
use verum_vbc::types::StringId;

#[cfg(target_os = "macos")]
fn run_checked(source: &str) {
    let bytes = verum_vbc::serialize::serialize_module(&compile(source)).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

fn roundtrip(source: &VbcModule) -> VbcModule {
    let mut module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(source).expect("serialize"),
    )
    .expect("deserialize");
    // The LLVM API consumes decoded bodies, just as the archive loader does.
    for function in &mut module.functions {
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let mut instructions =
            verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end])
                .expect("decode loaded body");
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
        function.instructions = Some(instructions);
    }
    module
}

fn assert_source_call(source: &str, probe: &str, expected: u64, target: &str) {
    Target::initialize_native(&InitializationConfig::default()).expect("native target");
    // The loaded descriptor must preserve the same negative authority as
    // the local source descriptor, rather than depend on an AST side table.
    let original = compile(source);
    for vbc in [original.clone(), roundtrip(&original)] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("user_hash").with_debug_info(false),
        );
        lowering.lower_module(&vbc).expect("source LLVM");
        let function = lowering.module().get_function(probe).expect("caller");
        let llvm = function.print_to_string();
        let body = llvm.to_str().expect("LLVM text");
        assert!(
            body.contains(&format!("@{target}(")),
            "selected declaration: {body}"
        );
        assert!(
            !body.contains("@verum_generic_hash("),
            "ordinary body replaced: {body}"
        );
        // Execute only the emitted source functions. This keeps the focused
        // JIT control independent of process/runtime initialization.
        let mut definitions = Text::new();
        for descriptor in &vbc.functions {
            let name = vbc.get_string(descriptor.name).expect("name");
            let lowered = lowering.module().get_function(name).expect(name);
            assert!(lowered.verify(true));
            definitions.push_str(lowered.print_to_string().to_str().expect("UTF-8 IR"));
            definitions.push('\n');
        }
        let module = context
            .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                definitions.as_bytes(),
                "source_hash",
            ))
            .expect("source IR");
        module.verify().expect("valid source module");
        let engine = module
            .create_jit_execution_engine(OptimizationLevel::None)
            .expect("JIT");
        // SAFETY: the source probe has no parameters and returns one Int slot.
        let actual = unsafe {
            engine
                .get_function::<unsafe extern "C" fn() -> u64>(probe)
                .expect("probe")
                .call()
        };
        assert_eq!(actual, expected, "{probe}");
    }
}

#[test]
fn native_user_hash_value_calls_its_declared_body() {
    assert_source_call(
        "fn hash_value(value: Int) -> Int { value + 30 } fn probe() -> Int { hash_value(7) }",
        "probe",
        37,
        "hash_value",
    );
}

#[test]
fn qualified_same_leaf_functions_keep_their_selected_bodies() {
    let source = r#"
        module alpha { public fn hash_value(value: Int) -> Int { value + 30 } }
        module beta { public fn hash_value(value: Int) -> Int { value + 70 } }
        fn left_probe() -> Int { alpha.hash_value(7) }
        fn right_probe() -> Int { beta.hash_value(7) }
    "#;
    assert_source_call(source, "left_probe", 37, "alpha.hash_value");
    assert_source_call(source, "right_probe", 77, "beta.hash_value");
}

#[test]
fn mounted_alias_retains_the_original_regular_parameter_declaration() {
    assert_source_call(
        r#"
        module upstream { public fn hash_value(value: Int) -> Int { value + 30 } }
        mount upstream.{hash_value as renamed};
        fn probe() -> Int { renamed(7) }
    "#,
        "probe",
        37,
        "upstream.hash_value",
    );
}

#[test]
fn zero_argument_free_function_never_reads_a_phantom_hash_receiver() {
    assert_source_call(
        "fn hash_value() -> Int { 73 } fn probe() -> Int { hash_value() }",
        "probe",
        73,
        "hash_value",
    );
}

#[test]
fn two_argument_free_function_keeps_its_original_arity() {
    assert_source_call(
        "fn hash_value(a: Int, b: Int) -> Int { a + b } fn probe() -> Int { hash_value(30, 7) }",
        "probe",
        37,
        "hash_value",
    );
}

fn direct_call_ir(vbc: &VbcModule, name: &str) -> Text {
    direct_call_ir_with_target(vbc, name, true).expect("selected direct lowering")
}

fn direct_call_ir_with_target(
    vbc: &VbcModule, name: &str, publish_target: bool,
) -> verum_codegen::llvm::error::Result<Text> {
    let mut image = vbc.clone();
    let id = image.find_function_by_name(name).expect("selected callee");
    let call = Instruction::Call {
        dst: Reg(1),
        func_id: id.0,
        args: RegRange { start: Reg(0), count: 1 },
    };
    // Supply the caller of this isolated instruction with the same eager
    // value-parameter convention as an emitted source function.
    let caller = FunctionId(image.functions.len() as u32);
    let probe = image.intern_string("probe");
    assert_eq!(image.add_function(verum_vbc::module::FunctionDescriptor {
        id: caller,
        name: probe,
        has_source_body: true,
        owned_value_parameters: true,
        register_count: 2,
        return_type: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::INT),
        instructions: Some(vec![
            Instruction::LoadI { dst: Reg(0), value: 7 },
            call.clone(),
            Instruction::Ret { value: Reg(1) },
        ].into()),
        ..Default::default()
    }), caller);
    let context = Context::create();
    let module = context.create_module("direct_hash");
    let i64_type = context.i64_type();
    let target = module.add_function(name, i64_type.fn_type(&[i64_type.into()], false), None);
    let function = module.add_function("probe", i64_type.fn_type(&[], false), None);
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &image, function, "probe");
    ctx.set_vbc_function_id(caller);
    ctx.set_current_vbc_instr_idx(1);
    if publish_target {
        ctx.set_func_id_map(std::sync::Arc::new([(id.0, target)].into_iter().collect()));
    }
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(0, i64_type.const_int(7, false).into());
    lower_instruction(&mut ctx, &call)?;
    ctx.builder()
        .build_return(Some(&ctx.get_register(1).expect("result")))
        .expect("return");
    module.verify().expect("valid direct IR");
    Ok(Text::from(function.print_to_string().to_str().expect("UTF-8 IR")))
}

use canonical_hash_source::canonical_hash_source;

fn canonical_hash_declarations() -> VbcModule { compile(&canonical_hash_source()) }

fn assert_self_declaration(vbc: &VbcModule, descriptor: &verum_vbc::module::FunctionDescriptor) {
    let source = descriptor.source_signature.as_ref().expect("retained source signature");
    assert!(matches!(source.params[0].kind, verum_ast::FunctionParamKind::SelfRef));
    assert_eq!(vbc.get_string(descriptor.params[0].type_name), Some("&Self"));
}

#[test]
fn real_inherited_defaults_keep_their_selected_owner_and_body() {
    let source = canonical_hash_declarations();
    for vbc in [source.clone(), roundtrip(&source)] {
        for name in ["Int.hash_value", "Unit.hash_value"] {
            let descriptor = vbc
                .get_function(vbc.find_function_by_name(name).unwrap())
                .unwrap();
            assert_eq!(descriptor.params.len(), 1);
            assert_self_declaration(&vbc, descriptor);
            let owner = if name == "Unit.hash_value" {
                verum_vbc::types::TypeId::UNIT
            } else {
                verum_vbc::types::TypeId::INT
            };
            assert_eq!(descriptor.parent_type, Some(owner));
            assert_eq!(descriptor.source_receiver,
                Some(verum_vbc::types::TypeRef::Concrete(owner)));
            let ir = direct_call_ir(&vbc, name);
            assert!(ir.contains(&format!("@{name}(")), "{ir}");
            assert!(!ir.contains("@verum_generic_hash("), "{ir}");
        }
    }
}

#[test]
fn absent_optional_spelling_does_not_replace_the_selected_regular_body() {
    let mut vbc = compile("fn hash_value(value: Int) -> Int { value + 30 }");
    let id = vbc.find_function_by_name("hash_value").unwrap();
    assert_ne!(
        vbc.get_function(id).unwrap().params[0].type_name,
        StringId::EMPTY
    );
    vbc.functions
        .iter_mut()
        .find(|f| f.id == id)
        .unwrap()
        .params[0]
        .type_name = StringId::EMPTY;
    // Optional display spelling is not authority for replacing the selected
    // callable. The actual declaration remains a Regular source parameter.
    assert_eq!(vbc.get_string(StringId::EMPTY), Some(""));
    let ir = direct_call_ir(&vbc, "hash_value");
    assert!(ir.contains("@hash_value("));
    assert!(!ir.contains("@verum_generic_hash("));
}

fn import_bodies(source: &VbcModule) -> VbcModule {
    let source = roundtrip(source);
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    for i in 0..20 {
        codegen
            .ctx_mut()
            .intern_string_raw(&format!("unrelated_{i}"));
    }
    codegen.import_archive_module_types(&source);
    let remap: Map<_, _> = source
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.id.0, FunctionId(7000 + i as u32)))
        .collect();
    codegen.merge_archive_function_bodies(&source, &remap.into());
    codegen
        .finalize_module_from_state()
        .expect("imported source descriptors")
}

#[test]
fn actual_archive_body_merge_keeps_self_and_regular_selected_bodies() {
    let defaults = canonical_hash_declarations();
    assert_eq!(defaults.get_string(StringId::EMPTY), Some(""));
    let imported = import_bodies(&defaults);
    assert_eq!(imported.get_string(StringId::EMPTY), Some(""));
    for name in ["Int.hash_value", "Unit.hash_value"] {
        let descriptor = imported
            .get_function(imported.find_function_by_name(name).unwrap())
            .unwrap();
        assert_self_declaration(&imported, descriptor);
        let ir = direct_call_ir(&imported, name);
        assert!(ir.contains(&format!("@{name}(")), "{ir}");
        assert!(!ir.contains("@verum_generic_hash("), "{ir}");
    }
    let regular = import_bodies(&compile("fn hash_value(value: Int) -> Int { value + 30 }"));
    let ir = direct_call_ir(&regular, "hash_value");
    assert!(ir.contains("@hash_value("));
    assert!(!ir.contains("@verum_generic_hash("));
}

#[test]
fn missing_or_misleading_optional_spelling_cannot_replace_a_selected_body() {
    let source = compile("fn hash_value(value: Int) -> Int { value + 30 }");
    for spelling in [None, Some(""), Some("Self")] {
        let mut module = source.clone();
        let marker = spelling.map_or(StringId(u32::MAX), |name| module.strings.intern(name));
        assert_eq!(module.get_string(marker), spelling);
        assert_eq!(marker == StringId::EMPTY, spelling == Some(""));
        let id = module.find_function_by_name("hash_value").unwrap();
        module
            .functions
            .iter_mut()
            .find(|f| f.id == id)
            .unwrap()
            .params[0]
            .type_name = marker;
        let ir = direct_call_ir(&module, "hash_value");
        assert!(ir.contains("@hash_value("));
        assert!(!ir.contains("@verum_generic_hash("));
    }
}

#[test]
fn explicitly_typed_self_and_ordinary_uppercase_name_are_regular_parameters() {
    for name in ["self", "Receiver"] {
        let source = format!(
            "fn hash_value({name}: Int) -> Int {{ {name} + 30 }} fn probe() -> Int {{ hash_value(7) }}"
        );
        let vbc = compile(&source);
        let descriptor = vbc.get_function(vbc.find_function_by_name("hash_value").unwrap()).unwrap();
        assert!(matches!(descriptor.source_signature.as_ref().unwrap().params[0].kind,
            verum_ast::FunctionParamKind::Regular { .. }));
        assert_source_call(&source, "probe", 37, "hash_value");
    }
}

#[test]
fn self_spelling_or_absent_source_header_cannot_replace_a_selected_body() {
    for remove_header in [false, true] {
        let mut vbc = compile("fn hash_value(value: Int) -> Int { value + 30 }");
        let spelling = vbc.strings.intern("&Self");
        let id = vbc.find_function_by_name("hash_value").unwrap();
        let descriptor = vbc.functions.iter_mut().find(|function| function.id == id).unwrap();
        descriptor.params[0].type_name = spelling;
        if remove_header { descriptor.source_signature = None; }
        if remove_header {
            let error = verum_vbc::serialize::serialize_module(&vbc).unwrap_err();
            assert!(matches!(error, verum_vbc::error::VbcError::Serialization(_)));
            assert!(error.to_string().contains("callable declaration identity has no source signature"), "{error}");
        } else {
            for module in [vbc.clone(), roundtrip(&vbc)] {
                let ir = direct_call_ir(&module, "hash_value");
                assert!(ir.contains("@hash_value("), "{ir}");
                assert!(!ir.contains("@verum_generic_hash("), "{ir}");
            }
        }
    }
}

#[test]
fn missing_selected_native_target_refuses_even_when_a_same_named_symbol_exists() {
    let vbc = compile("fn hash_value(value: Int) -> Int { value + 30 }");
    let error = direct_call_ir_with_target(&vbc, "hash_value", false).unwrap_err();
    assert!(matches!(error, verum_codegen::llvm::error::LlvmLoweringError::MissingFunction(_)));
    assert!(error.to_string().contains("has no native target"), "{error}");
}

#[cfg(target_os = "macos")]
#[test]
fn direct_user_self_method_executes_its_actual_body() {
    let source = r#"
        type Key is { value:Int };
        implement Key { fn hash_value(&self)->Int { 73 } }
        fn probe(value:&Key)->Int { Key.hash_value(value) }
        fn main()->Int { let key=Key{value:7}; probe(&key) }
    "#;
    let vbc = compile(source);
    let target = vbc.find_function_by_name("Key.hash_value").unwrap();
    let probe = vbc.get_function(vbc.find_function_by_name("probe").unwrap()).unwrap();
    assert!(probe.instructions.as_ref().unwrap().iter().any(|instruction|
        matches!(instruction, Instruction::Call { func_id, .. } if *func_id == target.0)
    ), "control must use the selected direct Call");
    let wire = roundtrip(&vbc);
    verum_vbc::validate::validate_module(&wire).unwrap();
    let entry = wire.find_function_by_name("main").unwrap();
    let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(wire.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    source_image::run(source);
}

#[cfg(target_os = "macos")]
#[test]
fn actual_default_body_executes_without_direct_name_substitution() {
    let mut source = canonical_hash_source();
    source.push_str(r#"
        fn main()->Int {
            let value:Int=7;
            let mut hasher=DefaultHasher.new();
            DefaultHasher.write_int(&mut hasher, value);
            let expected=DefaultHasher.finish(&hasher);
            let actual=Int.hash_value(&value);
            if actual == expected && actual == -1747035056885442531 {73} else {0}
        }
    "#);
    // No runtime body substitution is performed by this fixture. If the actual
    // source dependency graph cannot execute, retain its exact refusal.
    run_checked(&source);
}

fn qualified_hash_source() -> Text {
    let mut source = Text::from("module hashing;\n");
    source.push_str(&canonical_hash_source());
    source.push_str(r#"
        type Counter is { state: Int };
        implement Hasher for Counter {
            fn write_byte(&mut self, byte: Byte) { self.state += 1; }
            fn write_int(&mut self, n: Int) { self.state += n; }
            fn finish(&self) -> Int { self.state }
        }
        type Unrelated is { state: Int };
        implement Unrelated { fn write_int(&mut self, n: Int) { self.state = 0; } }
        fn main() -> Int {
            let value: Int = 7;
            let mut first = DefaultHasher.new();
            let mut second = Counter { state: 66 };
            Int.hash(&value, &mut first);
            Int.hash(&value, &mut second);
            if first.finish() != -1747035056885442531 { return 1; }
            second.state
        }
    "#);
    source
}

#[test]
fn qualified_hash_dispatch_requires_actual_slots_even_with_matching_linkage_names() {
    Target::initialize_native(&InitializationConfig::default()).expect("native target");
    let mut image = roundtrip(&compile(&qualified_hash_source()));
    let selector = image.strings.lookup("dyn:hashing.Hasher.write_int").expect("qualified selector");
    let caller = image.functions.iter().find(|f| f.instructions.as_ref().is_some_and(|body| {
        body.iter().any(|op| matches!(op, Instruction::CallM { method_id, .. } if *method_id == selector.0))
    })).expect("Int.hash calls the protocol");
    let name = Text::from(image.get_string(caller.name).unwrap());
    assert!(name.ends_with("Int.hash"), "{name}");
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("qualified_hash").with_debug_info(false),
    );
    lowering.lower_module(&image).expect("native protocol dispatch");
    let ir = lowering.module().get_function(&name).unwrap().print_to_string();
    let body = ir.to_str().unwrap();
    assert!(body.contains("DefaultHasher.write_int("), "{body}");
    assert!(body.contains("Counter.write_int("), "{body}");
    assert!(!body.contains("Unrelated.write_int("), "{body}");

    // Keep every body and its symbol but remove the declaration's selected slots.
    let protocol = image.types.iter().find(|ty| image.get_string(ty.name) == Some("Hasher")).unwrap();
    let slot = protocol.variants.iter()
        .find(|member| image.get_string(member.name) == Some("write_int")).unwrap().tag as usize;
    let protocol = protocol.id;
    for owner in &mut image.types {
        for row in owner.protocols.iter_mut().filter(|row| row.protocol.0 == protocol.0) {
            row.methods[slot] = u32::MAX;
        }
    }
    let mut lowering = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("missing_slots").with_debug_info(false),
    );
    let error = lowering.lower_module(&image).expect_err("body names cannot establish membership");
    assert!(error.to_string().contains("no declared implementation of `dyn:hashing.Hasher.write_int`"), "{error}");
}

#[cfg(target_os = "macos")]
#[test]
fn int_hash_selects_the_materialized_default_or_override_by_receiver() {
    run_checked(&qualified_hash_source());
}

#[test]
fn root_protocol_identity_requires_an_exact_owner_after_reload() {
    let mut image = roundtrip(&canonical_hash_declarations());
    let selector = image.strings.lookup("dyn:Hasher.write_int").expect("root selector");
    let protocol = image.types.iter().find(|ty| image.get_string(ty.name) == Some("Hasher")).unwrap().id;
    let bound = image.nominal_protocol_receiver(selector).unwrap().expect("root declaration");
    assert_eq!(bound.bounds[0].protocol.0, protocol.0);
    let imported = image.intern_string("foreign");
    let index = image.type_index_by_id(protocol).unwrap();
    image.types[index].origin_module = Some(imported);
    assert!(image.nominal_protocol_receiver(selector).unwrap().is_none());
    let qualified = image.intern_string("dyn:foreign.Hasher.write_int");
    assert_eq!(image.nominal_protocol_receiver(qualified).unwrap().unwrap().bounds[0].protocol.0, protocol.0);
}

#[cfg(target_os = "macos")]
#[test]
fn root_protocol_write_reaches_the_record_and_preserves_a_scalar_place() {
    source_image::run(r#"
        type Sink is protocol { fn push(&mut self, n: Int); };
        type Bucket is { count: Int };
        implement Sink for Bucket {
            fn push(&mut self, n: Int) { self.count += n; }
        }
        fn feed(target: &mut Sink, n: Int) { target.push(n); }
        fn update(slot: &mut Int) { *slot = 31; }
        fn main() -> Int {
            let mut item = Bucket { count: 42 };
            let mut n: Int = 0;
            update(&mut n);
            if n != 31 { return 1; }
            feed(&mut item, n);
            item.count
        }
    "#);
}
