//! Lower the public context facade, including the scope delimiters, into one linked program.
#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/context_slots.rs"]
mod fixture;
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn protocol_results_keep_their_value_type_for_borrowing_methods() {
    let bytes = verum_vbc::serialize::serialize_module(&fixture::returned_wrapper()).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let measure = wire.get_function(wire.find_function_by_name("measure").unwrap()).unwrap();
    let start = measure.bytecode_offset as usize;
    let body = verum_vbc::bytecode::decode_instructions(
        &wire.bytecode[start..start + measure.bytecode_length as usize],
    ).unwrap();
    assert_eq!(body.iter().filter(|op| matches!(op, verum_vbc::instruction::Instruction::Ref { .. })).count(), 3,
        "expected a borrow of the scalar payload in {body:?}");
    source_image::run_module(wire, |_| {});
}

#[test]
fn leaving_either_provider_branch_restores_the_callers_binding() {
    let source = r#"
        context Counter { fn number() -> Int; }
        type Reading is { value: Int };
        implement Reading { fn number(&self) -> Int { self.value } }
        fn observe() -> Int using [Counter] { Counter.number() }
        fn scoped(early: Bool) -> Int {
            provide Counter = Reading { value: 11 };
            if early { return observe(); }
            observe() + 1
        }
        fn main() -> Int {
            provide Counter = Reading { value: 50 };
            let first = scoped(true);
            let second = scoped(false);
            first + second + observe()
        }
    "#;
    let mut ast = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let mut checker = verum_types::infer::TypeChecker::new();
    checker.set_current_module_path("branch");
    checker.register_primitives();
    assert!(checker.prepare_module_declarations(&ast).is_empty());
    for item in &ast.items { checker.check_item(item).unwrap(); }
    checker.commit_resolved_call_targets(&mut ast);
    let mut compiler = verum_vbc::codegen::VbcCodegen::with_config(
        verum_vbc::codegen::CodegenConfig::new("branch"),
    );
    let image = compiler.compile_module(&ast).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn slots_and_lexical_providers_share_native_inherited_context_frames() {
    let bytes = verum_vbc::serialize::serialize_module(&fixture::module()).unwrap();
    let module = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(module, |_| {});
}

#[test]
fn forked_context_restores_the_native_parent_after_return_panic_and_overflow() {
    let bytes = verum_vbc::serialize::serialize_module(&fixture::forked_module()).unwrap();
    let module = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(module, |_| {});
}

#[test]
fn existing_named_handler_images_keep_native_scope_order() {
    let mut bytes = verum_vbc::serialize::serialize_module(&fixture::legacy_module()).unwrap();
    bytes[6..8].copy_from_slice(&70u16.to_le_bytes());
    source_image::run_module(
        verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap(),
        |_| {},
    );
}

#[test]
fn existing_numeric_slot_images_keep_their_native_calling_convention() {
    let mut bytes = verum_vbc::serialize::serialize_module(&fixture::numeric_module()).unwrap();
    bytes[6..8].copy_from_slice(&71u16.to_le_bytes());
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn elf_context_lookups_address_tls_without_a_libc_resolver() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_llvm::{
        OptimizationLevel, ThreadLocalMode,
        context::Context,
        memory_buffer::MemoryBuffer,
        targets::{CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetTriple},
        values::AnyValue,
    };
    Target::initialize_all(&InitializationConfig::default());
    let vbc = source_image::module("fn main() -> Int { 73 }");
    for target in [
        "x86_64-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "x86_64-unknown-freebsd",
    ] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("context_tls")
                .with_target(target)
                .with_debug_info(false),
        );
        lowering.lower_module(&vbc).unwrap();
        let module = lowering.module();
        let mut ir = String::new();
        for line in module.print_to_string().to_str().unwrap().lines() {
            if line.starts_with("%context.entry") && line.contains(" = type ") {
                ir.push_str(line);
                ir.push('\n');
            }
        }
        for name in ["context.head", "context.depth"] {
            let global = module.get_global(name).unwrap();
            assert_eq!(
                global.get_thread_local_mode(),
                Some(ThreadLocalMode::InitialExecTLSModel),
                "{target}"
            );
            ir.push_str(global.print_to_string().to_str().unwrap());
            ir.push('\n');
        }
        for name in ["context.find", "context.read", "verum_ctx_slot_get"] {
            ir.push_str(
                module
                    .get_function(name)
                    .unwrap()
                    .print_to_string()
                    .to_str()
                    .unwrap(),
            );
            ir.push('\n');
        }
        let lookup = context
            .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(),
                "context_lookup",
            ))
            .unwrap();
        let triple = TargetTriple::create(target);
        let machine = Target::from_triple(&triple)
            .unwrap()
            .create_target_machine(
                &triple,
                "generic",
                "",
                OptimizationLevel::Default,
                RelocMode::PIC,
                CodeModel::Default,
            )
            .unwrap();
        lookup.set_triple(&triple);
        lookup.set_data_layout(&machine.get_target_data().get_data_layout());
        lookup.verify().unwrap();
        let object = machine
            .write_to_memory_buffer(&lookup, FileType::Object)
            .unwrap()
            .create_object_file()
            .unwrap();
        let mut found_lookup = false;
        for symbol in object.get_symbols().filter_map(|symbol| {
            symbol
                .get_name()
                .map(|name| name.to_string_lossy().into_owned())
        }) {
            found_lookup |= symbol == "verum_ctx_slot_get";
            assert!(
                !symbol.contains("tls_get_addr"),
                "{target} imports {symbol}"
            );
        }
        assert!(found_lookup, "{target}");
    }
}
