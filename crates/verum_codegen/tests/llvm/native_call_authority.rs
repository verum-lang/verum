//! Shared actual emission authority; no speculative reference loads are enabled.
use super::VbcToLlvmLowering;
use crate::llvm::{
    LoweringConfig,
    native_call::{ArgumentView, ResultView},
};

use verum_fast_parser::Parser;
use verum_llvm::{context::Context, module::Linkage, values::{AnyValue, BasicValue}};
use verum_vbc::{codegen::VbcCodegen, module::VbcModule};

fn compile(source: &str) -> VbcModule {
    VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap()
}
fn id(module: &VbcModule, name: &str) -> u32 {
    module
        .functions
        .iter()
        .find(|fd| module.get_string(fd.name) == Some(name))
        .unwrap()
        .id
        .0
}

#[test]
fn recovery_keeps_the_uses_of_the_selected_callee_and_handler() {
    let vbc = compile(r#"
        type Cell is { value: Int };
        fn read(cell: &Cell) -> Int { cell.value }
        fn write(cell: &mut Cell) -> Int { cell.value = 7; cell.value }
        fn read_or_recover(cell: &Cell) -> Int {
            try { read(cell) } recover |_| { cell.value }
        }
        fn write_or_recover(cell: &mut Cell) -> Int {
            try { write(cell) } recover |_| { cell.value }
        }
        fn publish_on_recovery(cell: &Cell, other: &Cell) -> &Cell {
            try { read(cell); other } recover |_| { cell }
        }
    "#);
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("recovery").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let calls = lower.native_calls.resolve(lower.module());
    let sites = lower.native_calls.resolve_reference_sites(&calls);
    let mut analysis = crate::llvm::return_representation::Analysis::new(&vbc, &calls, &sites);
    let mut facts = |name| analysis.body(vbc.find_function_by_name(name).unwrap());
    let read = facts("read_or_recover");
    assert_eq!(read.parameter_uses[0], 1);
    assert!(!read.may_write);
    let write = facts("write_or_recover");
    assert!(write.may_write);
    assert_ne!(write.parameter_uses[0], 1);
    let published = facts("publish_on_recovery");
    assert_ne!(published.parameter_uses[0], 1);
}

#[test]
fn native_lowering_rejects_a_cache_slot_even_if_it_names_a_real_callee() {
    use verum_vbc::{Instruction, VbcError, bytecode, deserialize, serialize};

    let source = compile(
        "fn probe(value: Int) -> Int { later(value) + 1 } fn later(value: Int) -> Int { value + 7 }",
    );
    let bytes = serialize::serialize_module(&source).unwrap();
    let mut wire = deserialize::deserialize_module_validated(&bytes).unwrap();
    let context = Context::create();
    let lower = |module: &VbcModule| {
        VbcToLlvmLowering::new(&context, LoweringConfig::debug("call_wire").with_debug_info(false))
            .lower_module(module)
    };
    lower(&wire).expect("ordinary direct call must lower from wire");

    let caller = &wire.functions[id(&wire, "probe") as usize];
    let mut pc = caller.bytecode_offset as usize;
    let end = pc + caller.bytecode_length as usize;
    let site = loop {
        assert!(pc < end, "expected direct call to later");
        let site = pc;
        let instruction = bytecode::decode_instruction(&wire.bytecode[..end], &mut pc).unwrap();
        if matches!(instruction, Instruction::Call { func_id, .. } if func_id == id(&wire, "later")) {
            break site;
        }
    };
    wire.bytecode[site] = 0x82;
    let error = lower(&wire).unwrap_err().to_string();
    assert!(error.contains(&VbcError::InvalidOpcode(0x82).to_string()), "{error}");
}

#[test]
fn native_receipts_follow_forward_calls_and_actual_result_words() {
    let vbc = compile(
        "fn probe(value: Int) -> Int { later(value) } fn later(value: Int) -> Int { value + 7 }",
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("calls").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let facts = lower.native_calls.resolve(lower.module());
    let calls = facts.get(&id(&vbc, "probe")).unwrap();
    assert_eq!(calls.len(), 1);
    let (callee, receipt) = &calls[0];
    assert_eq!(*callee, id(&vbc, "later"));
    assert_eq!(receipt.arguments.len(), 1);
    assert_eq!(receipt.result_view, ResultView::Word);
    assert_eq!(receipt.result, receipt.call.try_as_basic_value().basic());
    assert!(matches!(
        receipt.arguments[0].view,
        ArgumentView::Register(_)
    ));
    assert!(
        receipt.instruction
            < vbc
                .get_function(verum_vbc::module::FunctionId(id(&vbc, "probe")))
                .unwrap()
                .instructions
                .as_ref()
                .unwrap()
                .len()
    );
}

#[test]
fn reference_arguments_record_the_original_cell_adapter() {
    let vbc = compile(
        "type Cell is { padding: Int, value: Int }; fn put(p: &mut Int) { *p = 77; } fn probe(c: &mut Cell) { put(&mut c.value); }",
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("cells").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let facts = lower.native_calls.resolve(lower.module());
    let calls = facts.get(&id(&vbc, "probe")).unwrap();
    let (_, receipt) = calls
        .iter()
        .find(|(callee, _)| *callee == id(&vbc, "put"))
        .unwrap();
    assert!(matches!(
        receipt.arguments[0].view,
        ArgumentView::FieldCellOrRegister(_)
    ));
    assert!(
        receipt.arguments[0]
            .value
            .print_to_string()
            .to_str()
            .unwrap()
            .contains("refield_arg_addr")
    );
}

#[test]
fn changed_callee_or_caller_body_cannot_reuse_source_receipts() {
    let vbc = compile(
        "fn probe(value: Int) -> Int { selected(value) } fn selected(value: Int) -> Int { value + 7 }",
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("mutation").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let probe = id(&vbc, "probe");
    assert_eq!(
        lower
            .native_calls
            .resolve(lower.module())
            .get(&probe)
            .unwrap()
            .len(),
        1
    );
    let selected = lower.module().get_function("selected").unwrap();
    selected.set_linkage(Linkage::External);
    assert_eq!(
        lower
            .native_calls
            .resolve(lower.module())
            .get(&probe)
            .unwrap()
            .len(),
        1,
        "linkage does not rewrite a body"
    );
    // SAFETY: no execution is active; no instruction handles from a removed
    // body are read. The resolver checks the live caller seal first.
    unsafe {
        for block in selected.get_basic_blocks() {
            block.delete().unwrap();
        }
    }
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(selected, "replacement"));
    builder
        .build_return(Some(&context.i64_type().const_int(99, false)))
        .unwrap();
    assert!(
        lower
            .native_calls
            .resolve(lower.module())
            .get(&probe)
            .unwrap()
            .is_empty()
    );
    let caller = lower.module().get_function("probe").unwrap();
    unsafe {
        for block in caller.get_basic_blocks() {
            block.delete().unwrap();
        }
    }
    builder.position_at_end(context.append_basic_block(caller, "replacement"));
    builder
        .build_return(Some(&context.i64_type().const_int(3, false)))
        .unwrap();
    assert!(
        !lower
            .native_calls
            .resolve(lower.module())
            .contains_key(&probe)
    );
}

#[test]
fn pending_source_bodies_survive_native_arity_collisions_in_both_orders() {
    use verum_llvm::{memory_buffer::MemoryBuffer, targets::{InitializationConfig, Target}, OptimizationLevel};
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    for reverse in [false, true] {
        let alpha = "module alpha { public fn choose(value: Int) -> Int { value + 1 } }";
        let beta = "module beta { public fn choose(left: Int, right: Int) -> Int { left + right } }";
        let source = if reverse { format!("{beta} {alpha}") } else { format!("{alpha} {beta}") };
        let mut vbc = compile(&format!("{source} fn probe(value: Int) -> Int {{ alpha.choose(value) + beta.choose(value, 7) }} fn main() {{ probe(11); }}"));
        let one = id(&vbc, "alpha.choose");
        let two = id(&vbc, "beta.choose");
        let probe = id(&vbc, "probe");
        let name = vbc.strings.intern("choose");
        for fd in &mut vbc.functions {
            if fd.id.0 == one || fd.id.0 == two { fd.name = name; }
        }
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(&context,
            LoweringConfig::debug("arity").with_debug_info(false));
        lower.lower_module(&vbc).unwrap();
        lower.module().verify().expect("source and runtime bodies must verify together");
        let facts = lower.native_calls.resolve(lower.module());
        let calls = facts.get(&probe).unwrap();
        assert_eq!(calls.len(), 2, "each call has its actually emitted source body");
        assert!(calls.iter().any(|(callee, _)| *callee == one));
        assert!(calls.iter().any(|(callee, _)| *callee == two));
        let mut ir = verum_common::Text::new();
        for id in [one, two, probe] {
            let function = lower.functions.get(&id).unwrap();
            assert!(function.count_basic_blocks() > 0);
            function.set_linkage(Linkage::External);
            ir.push_str(function.print_to_string().to_str().unwrap());
            ir.push('\n');
        }
        let executable = context.create_module_from_ir(
            MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "arity-bodies"))
            .unwrap();
        executable.verify().unwrap();
        let engine = executable.create_jit_execution_engine(OptimizationLevel::None).unwrap();
        // SAFETY: the source probe has one Int parameter and an Int result.
        assert_eq!(unsafe { engine.get_function::<unsafe extern "C" fn(i64) -> i64>("probe").unwrap().call(11) }, 30);
    }
}

#[test]
fn a_source_method_named_like_a_runtime_operation_keeps_its_body_receipt() {
    let vbc = compile(
        "type Boxed is { value: Int }; implement Boxed { fn hash_value(&self) -> Int { 37 } } fn probe(value: &Boxed) -> Int { value.hash_value() }",
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("opaque").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let body = lower
        .module()
        .get_function("probe")
        .unwrap()
        .print_to_string();
    assert!(
        body.to_str().unwrap().contains("@Boxed.hash_value("),
        "the selected source declaration owns this call: {body}"
    );
    assert!(!body.to_str().unwrap().contains("@verum_generic_hash("));
    let facts = lower.native_calls.resolve(lower.module());
    let calls = facts.get(&id(&vbc, "probe")).unwrap();
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].0, id(&vbc, "Boxed.hash_value"));
    assert_eq!(calls[0].1.arguments.len(), 1);
    assert_eq!(calls[0].1.result_view, ResultView::Word);
    lower.module().verify().unwrap();
}

#[test]
fn a_registered_runtime_intrinsic_has_no_source_body_receipt() {
    for call in ["processor_count()", "{ let operation = processor_count; operation() }"] {
        let vbc = compile(&format!(
            "@intrinsic(\"num_cpus\") fn processor_count() -> Int; fn probe() -> Int {{ {call} }}",
        ));
        let intrinsic_id = id(&vbc, "processor_count");
        let descriptor = vbc
            .get_function(verum_vbc::module::FunctionId(intrinsic_id))
            .unwrap();
        assert!(descriptor.requires_intrinsic_implementation());
        assert!(!descriptor.has_source_body);
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("runtime-authority").with_debug_info(false),
        );
        lower.lower_module(&vbc).unwrap();
        let implementation = lower.functions.get(&intrinsic_id).unwrap();
        assert!(implementation.count_basic_blocks() > 0);
        assert!(
            implementation.print_to_string().to_str().unwrap().contains("@verum_num_cpus("),
            "the actual registered runtime implementation must be selected",
        );
        let facts = lower.native_calls.resolve(lower.module());
        assert!(!facts.contains_key(&intrinsic_id));
        assert!(facts.get(&id(&vbc, "probe")).unwrap().is_empty());
        lower.module().verify().unwrap();
    }
}

#[test]
fn generic_calls_record_the_selected_body_without_discarding_the_inline_witness() {
    let vbc = compile(
        "fn identity<T>(value: T) -> T { value } fn probe(value: Int) -> Int { identity<Int>(value) }",
    );
    let probe = id(&vbc, "probe");
    let descriptor = vbc
        .get_function(verum_vbc::module::FunctionId(probe))
        .unwrap();
    assert!(
        descriptor
            .instructions
            .as_ref()
            .unwrap()
            .iter()
            .any(|instruction| matches!(
                instruction,
                verum_vbc::instruction::Instruction::CallG { .. }
            ))
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("generic").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let facts = lower.native_calls.resolve(lower.module());
    let calls = facts.get(&probe).unwrap();
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].0, id(&vbc, "identity"));
    assert_eq!(calls[0].1.arguments.len(), 1);
    assert_eq!(calls[0].1.result_view, ResultView::Word);
}

#[test]
fn static_method_receipt_does_not_invent_a_receiver_parameter() {
    let vbc = compile(
        "type Factory is { padding: Int }; implement Factory { fn make(value: Int) -> Int { value + 7 } } fn probe(factory: &Factory, value: Int) -> Int { factory.make(value) }",
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("static").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let facts = lower.native_calls.resolve(lower.module());
    let calls = facts.get(&id(&vbc, "probe")).unwrap();
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].0, id(&vbc, "Factory.make"));
    assert_eq!(calls[0].1.arguments.len(), 1);
    assert_eq!(calls[0].1.call.count_arguments(), 1);
    let fd = vbc
        .get_function(verum_vbc::module::FunctionId(id(&vbc, "probe")))
        .unwrap();
    assert!(matches!(
        fd.instructions.as_ref().unwrap()[calls[0].1.instruction],
        verum_vbc::instruction::Instruction::CallM { .. }
    ));
}

#[test]
fn mutually_recursive_calls_have_finite_exact_edges_without_a_return_classification() {
    let vbc = compile(
        "fn alpha(value: Int) -> Int { beta(value) } fn beta(value: Int) -> Int { alpha(value) }",
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("cycle").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let facts = lower.native_calls.resolve(lower.module());
    assert_eq!(
        facts.get(&id(&vbc, "alpha")).unwrap()[0].0,
        id(&vbc, "beta")
    );
    assert_eq!(
        facts.get(&id(&vbc, "beta")).unwrap()[0].0,
        id(&vbc, "alpha")
    );
    // Receipts are edges only: no recursion=true address classification exists.
}

#[test]
fn late_abi_attribute_change_invalidates_source_evidence() {
    let vbc =
        compile("fn selected(p: &Int) -> Int { *p } fn probe(p: &Int) -> Int { selected(p) }");
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("abi").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let probe = id(&vbc, "probe");
    assert_eq!(
        lower
            .native_calls
            .resolve(lower.module())
            .get(&probe)
            .unwrap()
            .len(),
        1
    );
    let selected = lower.module().get_function("selected").unwrap();
    let attr = context.create_enum_attribute(
        verum_llvm::attributes::Attribute::get_named_enum_kind_id("inreg"),
        0,
    );
    selected.add_attribute(verum_llvm::attributes::AttributeLoc::Param(0), attr);
    assert!(
        lower
            .native_calls
            .resolve(lower.module())
            .get(&probe)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn native_argument_conversions_never_reuse_an_unchanged_register_fact() {
    for (source, expected_instruction, float_result) in [
        (
            "fn selected(value: Float32) -> Float32 { value } fn probe(value: Float32) -> Float32 { selected(value) }",
            "fptrunc",
            true,
        ),
        (
            "fn selected<T>(value: T) -> T { value } fn probe(value: Float32) -> Float32 { selected<Float32>(value) }",
            "bitcast",
            false,
        ),
        (
            "type Factory is { padding: Int }; implement Factory { fn selected(value: Float32) -> Float32 { value } } fn probe(factory: &Factory, value: Float32) -> Float32 { factory.selected(value) }",
            "fptrunc",
            true,
        ),
    ] {
        let vbc = compile(source);
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("narrow").with_debug_info(false),
        );
        lower.lower_module(&vbc).unwrap();
        let facts = lower.native_calls.resolve(lower.module());
        let calls = facts.get(&id(&vbc, "probe")).unwrap();
        assert_eq!(calls.len(), 1, "{source}");
        assert!(
            matches!(calls[0].1.arguments[0].view, ArgumentView::Adjusted(_)),
            "{:?}",
            calls[0].1.arguments[0]
        );
        if float_result {
            assert_eq!(calls[0].1.result_view, ResultView::Opaque);
        }
        assert!(
            calls[0].1.arguments[0]
                .value
                .print_to_string()
                .to_str()
                .unwrap()
                .contains(expected_instruction)
        );
    }
}

#[test]
fn address_word_receipts_require_the_original_register_and_full_target_width() {
    use crate::llvm::target_settings::TargetSettings;
    let context = Context::create();
    let module = context.create_module("address_word");
    let i64_type = context.i64_type();
    let ptr_type = context.ptr_type(verum_llvm::AddressSpace::default());
    let function = module.add_function("probe", context.void_type().fn_type(&[i64_type.into(), ptr_type.into()], false), None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(function, "entry"));
    let input = function.get_first_param().unwrap().into_int_value();
    let pointer = function.get_nth_param(1).unwrap().into_pointer_value();
    let as_pointer = builder.build_int_to_ptr(input, ptr_type, "as_pointer").unwrap();
    let as_word = builder.build_ptr_to_int(pointer, i64_type, "as_word").unwrap();
    let changed = builder.build_int_add(input, i64_type.const_int(8, false), "offset").unwrap();
    let changed_pointer = builder.build_int_to_ptr(changed, ptr_type, "changed_pointer").unwrap();
    builder.build_return(None).unwrap();
    let original = ArgumentView::Register(7);
    for (triple, expected) in [
        ("x86_64-unknown-linux-gnu", original),
        ("i686-unknown-linux-gnu", ArgumentView::Adjusted(7)),
    ] {
        let machine = TargetSettings::resolve(Some(triple), None, None).unwrap().machine().unwrap();
        assert_eq!(original.after_coercion(input.into(), as_pointer.into(), Some(&machine)), expected);
        assert_eq!(original.after_coercion(pointer.into(), as_word.into(), Some(&machine)), expected);
        assert_eq!(original.after_coercion(input.into(), changed_pointer.into(), Some(&machine)), ArgumentView::Adjusted(7));
    }
    assert_eq!(original.after_coercion(input.into(), as_pointer.into(), None), ArgumentView::Adjusted(7));
}

#[test]
fn retained_abi_attributes_do_not_claim_a_transparent_parameter_or_result_adapter() {
    use verum_llvm::attributes::{Attribute, AttributeLoc};
    let vbc = compile(
        "fn selected(value: Int) -> Int { value } fn probe(value: Int) -> Int { selected(value) }",
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("abi_adapter").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let selected = lower.module().get_function("selected").unwrap();
    let attr = context.create_enum_attribute(Attribute::get_named_enum_kind_id("inreg"), 0);
    selected.add_attribute(AttributeLoc::Param(0), attr);
    selected.add_attribute(AttributeLoc::Return, attr);
    // Model an emitter that carries this ABI from declaration onward: recapture
    // its source body with the attributes present, rather than a stale seal.
    lower
        .native_calls
        .capture(
            id(&vbc, "selected"), selected,
            verum_common::List::new(), verum_common::List::new(),
        );
    let facts = lower.native_calls.resolve(lower.module());
    let calls = facts.get(&id(&vbc, "probe")).unwrap();
    assert_eq!(calls.len(), 1);
    assert!(matches!(
        calls[0].1.arguments[0].view,
        ArgumentView::Adjusted(_)
    ));
    assert_eq!(calls[0].1.result_view, ResultView::Opaque);
}


#[test]
fn preexisting_native_declarations_are_not_source_forward_stubs() {
    for native_arity in [0, 1] {
        for state in ["unused", "referenced", "defined"] {
            let vbc = compile("fn choose(value: Int) -> Int { value + 1 }");
            let context = Context::create();
            let mut lower = VbcToLlvmLowering::new(&context,
                LoweringConfig::debug("forward-arity").with_debug_info(false));
            let ty = context.i64_type();
            let parameters = verum_common::List::from_iter((0..native_arity).map(|_| ty.into()));
            let existing = lower.module().add_function("choose", ty.fn_type(&parameters, false), None);
            let builder = context.create_builder();
            if state == "referenced" {
                let caller = lower.module().add_function("existing_caller", ty.fn_type(&[], false), None);
                builder.position_at_end(context.append_basic_block(caller, "entry"));
                let arguments = verum_common::List::from_iter(
                    (0..native_arity).map(|_| ty.const_int(7, false).into()),
                );
                let value = builder.build_call(existing, &arguments, "old_call").unwrap()
                    .try_as_basic_value().basic().unwrap();
                builder.build_return(Some(&value)).unwrap();
            } else if state == "defined" {
                builder.position_at_end(context.append_basic_block(existing, "entry"));
                builder.build_return(Some(&ty.const_int(19, false))).unwrap();
            }
            assert_eq!(vbc.entry_main(), verum_vbc::module::EntryMain::None);
            lower.declare_functions(&vbc, None, None).unwrap();
            let selected = lower.functions.get(&id(&vbc, "choose")).unwrap();
            assert_eq!(selected.count_params(), 1);
            let primary = lower.module().get_function("choose").unwrap();
            // A preexisting native ABI symbol is never a source forward stub,
            // including an unused declaration with an identical physical ABI.
            assert_eq!(primary, existing);
            assert_ne!(*selected, primary);
            assert_eq!(primary.count_params(), native_arity);
            assert_eq!(primary.count_basic_blocks(), u32::from(state == "defined"));
            assert_eq!(
                primary.as_global_value().as_pointer_value().get_first_use().is_some(),
                state == "referenced",
            );
            assert!(!lower.has_arity_collisions);
            lower.module().verify().unwrap();
        }
    }
}

#[test]
fn unused_in_pass_source_forward_stubs_are_replaced_without_dangling_ids() {
    use verum_vbc::{module::{FunctionDescriptor, FunctionId}, types::{TypeId, TypeRef}};
    let mut vbc = compile("fn choose(value: Int) -> Int { value + 1 }");
    let selected_id = id(&vbc, "choose");
    let stub_id = vbc.functions.iter().map(|function| function.id.0).max().unwrap() + 1;
    let name = vbc.strings.intern("choose");
    // This declaration-phase gate supplies a genuinely bodyless source stub
    // before the actual source descriptor, not an existing native ABI symbol.
    // It makes no claim about executing an incomplete source declaration.
    vbc.functions.insert(0, FunctionDescriptor {
        id: FunctionId(stub_id),
        name,
        return_type: TypeRef::Concrete(TypeId::INT),
        ..FunctionDescriptor::default()
    });
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("source-forward-arity").with_debug_info(false),
    );
    lower.declare_functions(&vbc, None, None).unwrap();
    let selected = lower.functions.get(&selected_id).unwrap();
    assert_eq!(selected.count_params(), 1);
    assert_eq!(*selected, lower.module().get_function("choose").unwrap());
    assert!(!lower.functions.contains_key(&stub_id));
    assert_eq!(lower.functions.len(), 1);
    assert!(!lower.has_arity_collisions);
    lower.module().verify().unwrap();
}

#[test]
fn archived_pending_body_reserves_its_symbol_before_decoding() {
    let mut vbc = compile("module alpha { public fn choose(value: Int) -> Int { value + 1 } } module beta { public fn choose(left: Int, right: Int) -> Int { left + right } }");
    let one = id(&vbc, "alpha.choose");
    let two = id(&vbc, "beta.choose");
    let name = vbc.strings.intern("choose");
    for fd in &mut vbc.functions {
        if fd.id.0 == one || fd.id.0 == two { fd.name = name; }
        if fd.id.0 == one {
            // This declaration-only gate models a body stored in an archive;
            // no claim about executing an undecoded bytecode range is made.
            fd.instructions = None;
            fd.bytecode_length = 1;
        }
    }
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(&context,
        LoweringConfig::debug("archived-arity").with_debug_info(false));
    assert_eq!(vbc.entry_main(), verum_vbc::module::EntryMain::None);
    lower.declare_functions(&vbc, None, None).unwrap();
    assert_eq!(lower.functions.get(&one).unwrap().count_params(), 1);
    assert_eq!(lower.functions.get(&two).unwrap().count_params(), 2);
    assert_ne!(lower.functions.get(&one), lower.functions.get(&two));
    lower.module().verify().unwrap();
}

#[test]
fn record_projection_is_refused_before_function_abi_erasure() {
    use verum_vbc::types::{TypeId, TypeRef};
    let projection = TypeRef::RecordFieldProjection { owner: TypeId(2048), ordinal: 0 };
    for ty in [
        projection.clone(),
        TypeRef::Instantiated { base: TypeId::LIST, args: vec![projection] },
        TypeRef::Concrete(TypeId::INT),
    ] {
        for position in ["parameter", "return", "semantic_parameter", "semantic_return", "generic_default", "generic_bound"] {
            let mut vbc = compile("fn ordinary(value: Int) -> Int { value }");
            let function_id = id(&vbc, "ordinary");
            let function = vbc.functions.iter_mut().find(|f| f.id.0 == function_id).unwrap();
            match position {
                "parameter" => function.params[0].type_ref = ty.clone(),
                "return" => function.return_type = ty.clone(),
                "semantic_parameter" => function.semantic_params = Some(vec![Some(ty.clone())].into()),
                "semantic_return" => function.semantic_return = Some(ty.clone()),
                "generic_default" => function.type_params.push(verum_vbc::types::TypeParamDescriptor {
                    default: Some(ty.clone()), ..Default::default()
                }),
                "generic_bound" => {
                    let mut parameter = verum_vbc::types::TypeParamDescriptor::default();
                    parameter.type_bounds.push(TypeRef::Function {
                        is_async: false,
                        params: vec![], return_type: Box::new(ty.clone()), contexts: Default::default(),
                    });
                    function.type_params.push(parameter);
                }
                _ => unreachable!(),
            }
            let context = Context::create();
            let mut lower = VbcToLlvmLowering::new(&context,
                LoweringConfig::debug("record-signature").with_debug_info(false));
            let result = lower.lower_module(&vbc);
            if ty.contains_record_field_projection() {
                let error = result.unwrap_err().to_string();
                assert!(error.contains("receiver witness"), "{position}: {error}");
                assert!(lower.module().get_function("ordinary").is_none());
            } else {
                result.unwrap();
                assert_eq!(lower.functions.get(&function_id).unwrap().count_params(), 1);
                lower.module().verify().unwrap();
            }
        }
    }
}

#[test]
fn owned_list_drop_tracks_every_physical_call_to_the_shared_helper() {
    use crate::llvm::{LlvmLoweringError, native_call::ReferenceSiteKind};
    use verum_common::List;
    use verum_vbc::{Instruction, TypeId, TypeRef};

    // The two source paths select the very same helper. The loan does
    // not establish the operand sent through Drop, or vice versa.
    let module = compile(
        r#"
        module core.collections.list;
        mount core.base.protocols.Drop;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn measure(&mut self) -> Int { checkpoint(self); self.len }
            public fn retire(&mut self) { checkpoint(self); }
        }
        implement<T> Drop for List<T> {
            fn drop(&mut self) { self.retire(); }
        }
        fn checkpoint<T>(dst: &mut List<T>) {}
        fn main() -> Int {
            let packed: [Byte; 2] = [1, 2];
            let mut input: List<Byte> = List.new();
            input.measure();
            input.len()
        }
    "#,
    );
    let graph = verum_vbc::mono::module_instantiations(&module).unwrap();
    let mut image = verum_vbc::mono::monomorphize_minimal(module, &graph)
        .unwrap()
        .module;
    let ctx = Context::create();
    let lower = |image: &VbcModule| {
        let mut compiler = VbcToLlvmLowering::new(
            &ctx,
            LoweringConfig::debug("owned_list").with_debug_info(false),
        );
        compiler.lower_module(image)?;
        compiler.verify()?;
        Ok::<_, LlvmLoweringError>(compiler)
    };
    let compiler = lower(&image).expect("both ordinary and unwind paths");
    let authority = &compiler.native_calls;
    let calls = authority.resolve(compiler.module());
    let sites = authority.resolve_reference_sites(&calls);
    let drops: List<_> = sites
        .values()
        .flatten()
        .filter(|site| matches!(site.kind, ReferenceSiteKind::OwnedByteListDrop { .. }))
        .collect();
    assert_eq!(drops.len(), 2);
    assert_ne!(drops[0].instruction, drops[1].instruction);
    let complete = authority.owned_list_drops(&sites);
    assert_eq!(complete.len(), 2);
    authority
        .verify_list_uses(&image, &calls, complete, &sites)
        .unwrap();

    // Suppressing every receipt reproduces the unproved helper edge.
    let missing = authority
        .verify_list_uses(&image, &calls, List::new(), &sites)
        .unwrap_err();
    assert!(
        matches!(missing, LlvmLoweringError::UnprovenArrayStorage(ref msg)
        if msg.contains("unproved incoming argument")),
        "{missing}"
    );

    // Suppressing just one observation leaves a live LLVM use. The
    // remaining observation cannot cover this physical call.
    for removed in &drops {
        let mut incomplete = sites.clone();
        for body in incomplete.values_mut() {
            body.retain(|site| site.anchor != removed.anchor);
        }
        let partial = authority.owned_list_drops(&incomplete);
        let error = authority
            .verify_list_uses(&image, &calls, partial, &incomplete)
            .unwrap_err();
        assert!(
            matches!(error, LlvmLoweringError::UnprovenArrayStorage(ref msg)
            if msg.contains("unrecorded or indirect caller")),
            "{error}"
        );
    }

    let captured = authority.owned_list_drops(&sites);
    let call = drops[1].anchor.unwrap();
    let operand = call.get_operand(0).unwrap().value().unwrap();
    assert!(call.set_operand(0, operand.get_type().const_zero()));
    let changed = authority
        .verify_list_uses(&image, &calls, captured, &sites)
        .unwrap_err();
    assert!(
        matches!(changed, LlvmLoweringError::UnprovenArrayStorage(_)),
        "{changed}"
    );
    assert!(call.set_operand(0, operand));

    // Keep the exact declaration, selected witness and helper. Send a
    // raw cell from only the cleanup path instead of the object word.
    let retire = image
        .find_function_by_name("core.collections.list.List.retire")
        .unwrap();
    let selected = image
        .specialized_function_id(retire, &[TypeRef::Concrete(TypeId::U8)])
        .unwrap();
    let transfer = &mut image.functions[selected.0 as usize]
        .instructions
        .as_mut()
        .unwrap()[0];
    let Instruction::Mov { dst, src } = *transfer else {
        panic!("expected an object transfer")
    };
    *transfer = Instruction::RefLocal { dst, src };
    let failed = lower(&image).err().expect("unproved raw cell");
    assert!(
        matches!(failed, LlvmLoweringError::UnprovenArrayStorage(ref msg)
        if msg.contains("replacement or unsupported use")),
        "{failed}"
    );
}

#[test]
fn independent_list_loans_follow_the_selected_call_graph() {
    use crate::llvm::LlvmLoweringError;
    use verum_llvm::values::{CallSiteValue, InstructionOpcode as Op};
    use verum_vbc::Instruction;

    // A different owner reaches both the shared helper and its method
    // through a forwarding parameter. Only main contains a packed array.
    let source = r#"
        module core.collections.list;
        mount core.base.protocols.Drop;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn measured(&mut self) -> Int { self.len }
        }
        implement<T> Drop for List<T> {
            fn drop(&mut self) {}
        }
        fn shared(input: &mut List<Byte>) { input.measured(); }
        fn observe(input: &mut List<Byte>) {
            if input.len() > 0 { let byte = input[0]; }
            input.measured();
        }
        fn sibling(input: &mut List<Byte>) -> Int { input.len() }
        fn read_word(input: &List<Byte>) -> Int { input.len() }
        fn shared_owner() -> Int {
            let owned: List<Byte> = List.new();
            read_word(&owned)
        }
        fn literal_owner() -> Int {
            let mut local: List<Byte> = List.new();
            local.measured()
        }
        fn other_owner() -> Int {
            let mut another: List<Byte> = List.new();
            sibling(&mut another);
            read_word(&another)
        }
        fn route(flag: Bool, input: &mut List<Byte>) {
            if flag { shared(input); } else { observe(input); }
            sibling(input);
        }
        fn independently(flag: Bool) {
            let mut owned: List<Byte> = List.new();
            if flag { route(flag, &mut owned); } else { owned.measured(); }
        }
        fn main() -> Int {
            let packed: [Byte; 2] = [2, 3];
            let mut output: List<Byte> = List.new();
            shared(&mut output);
            independently(false);
            other_owner();
            literal_owner();
            shared_owner();
            output.len()
        }
    "#;
    let module = compile(source);
    let graph = verum_vbc::mono::module_instantiations(&module).unwrap();
    let mut image = verum_vbc::mono::monomorphize_minimal(module, &graph)
        .unwrap()
        .module;
    let context = Context::create();
    let lower = |module: &VbcModule| {
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("list_graph").with_debug_info(false),
        );
        lower.lower_module(module)?;
        lower.verify()?;
        Ok::<_, LlvmLoweringError>(lower)
    };
    let lowered = lower(&image).expect("all incoming List calls have independent owners");
    // Reaching shared, then route, then sibling and its other caller
    // requires alternating between callers and callees. The other
    // owner has no direct edge to shared or the original mixed region.
    let other = lowered.module().get_function("core.collections.list.other_owner").unwrap();
    let sibling = lowered.module().get_function("core.collections.list.sibling").unwrap();
    assert!(other.get_basic_blocks().iter().flat_map(|b| b.get_instructions())
        .filter_map(|inst| CallSiteValue::try_from(inst).ok())
        .any(|call| call.get_called_fn_value() == Some(sibling)));
    let function = lowered
        .module()
        .get_function("core.collections.list.independently")
        .unwrap();
    let selected = lowered
        .module()
        .get_function("core.collections.list.route")
        .unwrap();
    let method = image
        .find_function_by_name("core.collections.list.List.measured")
        .unwrap();
    let direct = image
        .specialized_function_id(
            method,
            &[verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::U8)],
        )
        .unwrap();
    let selector = image
        .get_string(image.get_function(direct).unwrap().name)
        .unwrap();
    let receiver = lowered.module().get_function(selector).unwrap();
    let mut cells = [None, None];
    for instruction in function
        .get_basic_blocks()
        .iter()
        .flat_map(|bb| bb.get_instructions())
    {
        let Ok(call) = CallSiteValue::try_from(instruction) else {
            continue;
        };
        let index = match call.get_called_fn_value() {
            Some(target) if target == selected => 1,
            Some(target) if target == receiver => 0,
            _ => continue,
        };
        let mut value = instruction.get_operand(index).unwrap().value().unwrap();
        if let Some(cast) = value.as_instruction_value()
            && cast.get_opcode() == Op::IntToPtr
        {
            value = cast.get_operand(0).unwrap().value().unwrap();
        }
        let load = value.as_instruction_value().unwrap();
        assert_eq!(load.get_opcode(), Op::Load);
        let address = load
            .get_operand(0)
            .unwrap()
            .value()
            .unwrap()
            .into_pointer_value();
        let cell = address.as_instruction_value().unwrap();
        assert_eq!(cell.get_opcode(), Op::Alloca);
        assert_eq!(
            cell.get_allocated_type().unwrap(),
            context.i64_type().into()
        );
        assert!(
            function
                .get_basic_blocks()
                .iter()
                .flat_map(|bb| bb.get_instructions())
                .any(|op| {
                    op.get_opcode() == Op::PtrToInt
                        && op.get_operand(0).and_then(|arg| arg.value()) == Some(address.into())
                }),
            "the actual forced-local cell must supply the value"
        );
        assert!(cells[index as usize].replace(address).is_none());
    }
    assert!(cells[0].is_some());
    assert_eq!(cells[0], cells[1]);

    // Both owners pass an object word. One of them has no mutable slot.
    // Changing a selected formal must invalidate the shared edges even
    // though the two reference types have identical native widths.
    let read = id(&image, "core.collections.list.read_word") as usize;
    let word = image.functions[read].semantic_params.clone();
    let verum_vbc::TypeRef::Reference { mutability, .. } =
        image.functions[read].semantic_params.as_mut().unwrap()[0].as_mut().unwrap() else { panic!("expected &List") };
    *mutability = verum_vbc::types::Mutability::Mutable;
    let failure = lower(&image).err().expect("a shared input cannot supply a mutable formal");
    assert!(matches!(failure, LlvmLoweringError::UnprovenArrayStorage(ref detail)
        if detail.contains("shared object requires an immutable List reference")), "{failure}");
    image.functions[read].semantic_params = None;
    let missing = lower(&image).err().expect("no shared mode without retained evidence");
    assert!(matches!(missing, LlvmLoweringError::UnprovenArrayStorage(_)), "{missing}");
    image.functions[read].semantic_params = word;
    let caller = id(&image, "core.collections.list.independently") as usize;
    let original = image.functions[caller]
        .instructions
        .as_ref()
        .unwrap()
        .clone();
    let mut tested = 0;
    for (pc, instruction) in original.iter().enumerate() {
        let Instruction::RefLocal { dst, src } = *instruction else {
            continue;
        };
        for mutation in [
            Instruction::RefLocal {
                dst,
                src: verum_vbc::Reg(0),
            },
            Instruction::RefMut { dst, src },
        ] {
            let mut body = original.clone();
            body[pc] = mutation;
            image.functions[caller].instructions = Some(body);
            let err = lower(&image).err().expect("no selected owner");
            assert!(
                matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
                "{err}"
            );
        }
        tested += 1;
    }
    assert_eq!(tested, 2);
    image.functions[caller].instructions = Some(original);
    let route = id(&image, "core.collections.list.route") as usize;
    let code = image.functions[route].instructions.as_mut().unwrap();
    code.insert(
        0,
        Instruction::DerefMut {
            ref_reg: verum_vbc::Reg(1),
            value: verum_vbc::Reg(1),
        },
    );
    let failure = lower(&image)
        .err()
        .expect("the selected callee may replace the List");
    assert!(
        matches!(failure,LlvmLoweringError::UnprovenArrayStorage(ref detail) if detail.contains("replacement or unsupported use")),
        "{failure}"
    );
}

#[test]
fn prior_receiver_requires_a_unique_private_live_register_cell() {
    use crate::llvm::native_call::{NativeCallAuthority, ReferenceSite, ReferenceSiteKind};
    use verum_vbc::Reg;
    let ctx = Context::create();
    let module = ctx.create_module("reuse");
    let builder = ctx.create_builder();
    let ty = ctx.void_type().fn_type(&[], false);
    let f = module.add_function("caller", ty, None);
    let other = module.add_function("other", ty, None);
    builder.position_at_end(ctx.append_basic_block(other, "entry"));
    builder.build_return(None).unwrap();
    builder.position_at_end(ctx.append_basic_block(f, "entry"));
    let word = ctx.i64_type();
    let slot = builder.build_alloca(word, "cell").unwrap();
    builder.build_store(slot, word.const_zero()).unwrap();
    let value = builder.build_load(word, slot, "old").unwrap();
    builder.build_store(slot, value).unwrap();
    let site = ReferenceSite {
        instruction: 4,
        kind: ReferenceSiteKind::MethodReceiverSlot(3),
        anchor: slot.as_instruction_value(),
    };
    let prove = NativeCallAuthority::private_receiver_slot;
    let sites = std::slice::from_ref(&site);
    assert!(prove(f, sites, 4, Reg(3), &mut 64).is_ok());
    assert!(prove(f, sites, 4, Reg(3), &mut 1).is_err());
    assert!(prove(f, sites, 5, Reg(3), &mut 64).is_err());
    assert!(prove(f, sites, 4, Reg(2), &mut 64).is_err());
    assert!(prove(other, sites, 4, Reg(3), &mut 64).is_err());
    assert!(prove(f, &[], 4, Reg(3), &mut 64).is_err());
    assert!(prove(f, &[site.clone(), site.clone()], 4, Reg(3), &mut 64).is_err());
    builder.build_ptr_to_int(slot, word, "exposed").unwrap();
    builder.build_return(None).unwrap();
    module.verify().unwrap();
    assert!(prove(f, sites, 4, Reg(3), &mut 64).is_err());
}

#[test]
fn returned_slice_requires_the_live_word_through_the_entire_chain() {
    let module = compile(
        r#"
        fn assemble(seed: Int) -> [Byte; 4] {
            let mut data: [Byte; 4] = [0_u8; 4];
            let mut i: Int = 0;
            while i < 4 {
                data[i] = (seed + i) as Byte;
                i = i + 1;
            }
            data
        }
        fn relay(seed: Int) -> [Byte; 4] { assemble(seed) }
        fn sample(bytes: &[Byte]) -> Int { bytes[0] as Int }
        fn consume(seed: Int) -> Int {
            let data: [Byte; 4] = relay(seed);
            let first = sample(&data[..]);
            first + sample(&data[..])
        }
        "#,
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("returned_slices").with_debug_info(false),
    );
    lower.lower_module(&module).unwrap();
    lower.module().verify().unwrap();
    let calls = lower.native_calls.resolve(lower.module());
    let sites = lower.native_calls.resolve_reference_sites(&calls);
    let check = |edges: &_| {
        lower.native_calls.verify_byte_copies(edges, &sites, &lower.array_returns)
    };
    check(&calls).unwrap();
    // Mutate only the inner edge. The call and both projections in the
    // consumer remain intact, as do the declarations and all source bodies.
    let wrapper = lower.native_calls.declarations().iter()
        .find_map(|(&instance, declaration)| (declaration.0 == id(&module, "relay")).then_some(instance))
        .unwrap();
    for mutation in 0..5 {
        let mut changed = calls.clone();
        let edges = changed.get_mut(&wrapper).unwrap();
        assert_eq!(edges.len(), 1);
        match mutation {
            0 => edges.clear(),
            1 => edges[0].1.result = None,
            2 => edges[0].1.result_view = ResultView::Opaque,
            3 => edges[0].1.destination += 1,
            _ => edges.push(edges[0].clone()),
        }
        assert!(check(&changed).is_err());
    }
}

/// Use a real LLVM call and real field addresses. Here the captured graph,
/// not execution of the helper, is the subject of the negative controls.
#[test]
fn incoming_field_array_requires_every_original_direct_argument() {
    use crate::llvm::{
        array_storage::ArrayReturns,
        native_call::{
            NativeArgument, NativeCallAuthority, NativeCallReceipt, ReferenceSite,
            ReferenceSiteKind,
        },
        vbc_lowering::instruction_flow::parameter_fields::Requirement,
    };
    use verum_common::List;
    use verum_vbc::{
        FunctionId, Instruction as I, Reg,
        array_storage::ArrayResultFact as Fact,
        instruction::RegRange,
        module::{FunctionDescriptor, ParamDescriptor},
        types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeRef},
    };
    let id = TypeId(TypeId::FIRST_USER);
    let owner = TypeRef::Concrete(id);
    let array = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U32)),
        length: 1,
    };
    let mut wire = VbcModule::new("incoming_arrays".into());
    let mut record = TypeDescriptor {
        id,
        kind: TypeKind::Record,
        resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
        ..Default::default()
    };
    record.fields.push(FieldDescriptor {
        type_ref: array.clone(),
        declaration_type: Some(array.clone()),
        ..Default::default()
    });
    wire.add_type(record);
    let mut reader = FunctionDescriptor {
        id: FunctionId(0),
        semantic_params: Some(List::from_iter([Some(owner.clone())])),
        instructions: Some(vec![
            I::GetF {
                dst: Reg(1),
                obj: Reg(0),
                field_idx: 0,
            },
            I::CloneTyped {
                dst: Reg(2),
                src: Reg(1),
                type_ref: array,
            },
            I::RetV,
        ]),
        ..Default::default()
    };
    reader.params.push(ParamDescriptor {
        type_ref: owner,
        ..Default::default()
    });
    wire.add_function(reader);
    wire.add_function(FunctionDescriptor {
        id: FunctionId(1),
        instructions: Some(vec![
            I::New {
                dst: Reg(0),
                type_id: id.0,
                field_count: 1,
            },
            I::NewList {
                dst: Reg(1),
                capacity_hint: 1,
            },
            I::LoadI {
                dst: Reg(2),
                value: 7,
            },
            I::ListPush {
                list: Reg(1),
                val: Reg(2),
            },
            I::SetF {
                obj: Reg(0),
                field_idx: 0,
                value: Reg(1),
            },
            I::Call {
                dst: Reg(3),
                func_id: 0,
                args: RegRange::new(Reg(0), 1),
            },
            I::RetV,
        ]),
        ..Default::default()
    });
    let context = Context::create();
    let module = context.create_module("field_edges");
    let ptr = context.ptr_type(Default::default());
    let word = context.i64_type();
    let signature = context.void_type().fn_type(&[ptr.into()], false);
    let selected = module.add_function("inspect", signature, Some(Linkage::Internal));
    let caller = module.add_function("supply", context.void_type().fn_type(&[], false), None);
    let mut authority = NativeCallAuthority::default();
    let builder = context.create_builder();
    let mut anchors = List::new();
    let mut allocation = None;
    for function in [selected, caller] {
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let base = if function == selected {
            function.get_first_param().unwrap().into_pointer_value()
        } else {
            let storage = builder.build_alloca(word.array_type(4), "record").unwrap();
            allocation = Some(storage);
            storage
        };
        // SAFETY: this non-inbounds GEP forms a field address in the synthetic
        // IR only. The fixture is verified and inspected without execution.
        let address = unsafe {
            builder
                .build_gep(
                    context.i8_type(),
                    base,
                    &[word.const_int(24, false)],
                    "field",
                )
                .unwrap()
        };
        anchors.push(address.as_instruction_value().unwrap());
        if function == selected {
            builder.build_return(None).unwrap();
        }
    }
    let arg = allocation.unwrap();
    let call = builder.build_call(selected, &[arg.into()], "").unwrap();
    builder.build_return(None).unwrap();
    module.verify().unwrap();
    let field = Requirement {
        read: 0,
        parameter: Reg(0),
        owner: id,
        field: 0,
        expected: Fact::List,
    };
    authority.require_field_copies(selected, List::from_iter([field]), true, FunctionId(0));
    let site = |instruction, anchor| ReferenceSite {
        instruction,
        kind: ReferenceSiteKind::BoxedWordField { base: 0, field: 0 },
        anchor: Some(anchor),
    };
    authority.capture(
        0,
        selected,
        List::new(),
        List::from_iter([site(0, anchors[0])]),
    );
    authority.require_field_copies(caller, List::new(), true, FunctionId(1));
    authority.capture(
        1,
        caller,
        List::from_iter([NativeCallReceipt {
            instruction: 5,
            destination: 3,
            call,
            arguments: List::from_iter([NativeArgument {
                view: ArgumentView::Register(0),
                value: arg.into(),
            }]),
            result: None,
            result_view: ResultView::Opaque,
        }]),
        List::from_iter([
            ReferenceSite {
                instruction: 0,
                kind: ReferenceSiteKind::RecordAllocation { fields: 1 },
                anchor: arg.as_instruction_value(),
            },
            site(4, anchors[1]),
        ]),
    );
    let edges = authority.discard_stale(&module);
    let sites = authority.resolve_reference_sites(&edges);
    let returns = ArrayReturns::default();
    authority
        .verify_field_copies(&wire, &edges, &sites, &returns, &Default::default())
        .unwrap();
    let mut missing = sites.clone();
    missing.get_mut(&1).unwrap().remove(0);
    assert!(
        authority
            .verify_field_copies(&wire, &edges, &missing, &returns, &Default::default())
            .is_err()
    );
    missing.remove(&1);
    assert!(
        authority
            .verify_field_copies(&wire, &edges, &missing, &returns, &Default::default())
            .is_err()
    );
    let mut adjusted = edges.clone();
    adjusted.get_mut(&1).unwrap()[0].1.arguments[0].view = ArgumentView::Adjusted(0);
    assert!(
        authority
            .verify_field_copies(&wire, &adjusted, &sites, &returns, &Default::default())
            .is_err()
    );
    let mut absent = edges.clone();
    absent.remove(&1);
    assert!(
        authority
            .verify_field_copies(&wire, &absent, &sites, &returns, &Default::default())
            .is_err()
    );
    selected.set_linkage(Linkage::External);
    assert!(
        authority
            .verify_field_copies(&wire, &edges, &sites, &returns, &Default::default())
            .is_err()
    );
}

#[test]
fn runtime_array_copy_checks_the_final_selected_argument() {
    use crate::llvm::{LlvmLoweringError, array_storage::ArrayReturns};
    use verum_vbc::{Instruction as I, Reg, TypeId, TypeRef};

    let mut image = compile(
        r#"
        fn copy_length(items: [Int; _]) -> Int { items.len() }
        fn main() -> Int { copy_length([1, 2, 3]) }
    "#,
    );
    // Isolate the typed copy produced by a specialized consuming iteration
    // while leaving the parser, parameter declarations and caller unchanged.
    let selected = id(&image, "copy_length");
    let f = &mut image.functions[selected as usize];
    let ty = TypeRef::Instantiated {
        base: TypeId::ARRAY,
        args: vec![TypeRef::Concrete(TypeId::INT)],
    };
    assert_eq!(f.params[0].type_ref, ty);
    f.register_count = f.register_count.max(3);
    f.instructions = Some(vec![
        I::CloneTyped {
            src: Reg(0),
            dst: Reg(1),
            type_ref: ty.clone(),
        },
        I::Len {
            dst: Reg(2),
            arr: Reg(1),
            type_hint: 0,
        },
        I::DropTyped {
            src: Reg(1),
            type_ref: ty.clone(),
        },
        I::DropTyped {
            src: Reg(0),
            type_ref: ty,
        },
        I::Ret { value: Reg(2) },
    ]);
    let ctx = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &ctx,
        LoweringConfig::debug("array_literal").with_debug_info(false),
    );
    lower.lower_module(&image).unwrap();
    lower.verify().unwrap();
    let authority = &lower.native_calls;
    let calls = authority.resolve(lower.module());
    let sites = authority.resolve_reference_sites(&calls);
    let returns = ArrayReturns::default();
    authority
        .verify_field_copies(&image, &calls, &sites, &returns, &Default::default())
        .unwrap();
    let target = lower.functions[&selected];
    let mut adjusted = calls.clone();
    let edge = adjusted
        .values_mut()
        .flat_map(|outgoing| outgoing.iter_mut())
        .find(|(_, receipt)| receipt.call.get_called_fn_value() == Some(target))
        .expect("the native graph must contain the real source call");
    edge.1.arguments[0].view = ArgumentView::Adjusted(0);
    assert!(matches!(
        authority.verify_field_copies(&image, &adjusted, &sites, &returns, &Default::default()),
        Err(LlvmLoweringError::UnprovenArrayStorage(_))
    ));
    let mut absent = calls;
    for entries in absent.values_mut() {
        entries.retain(|(_, receipt)| receipt.call.get_called_fn_value() != Some(target));
    }
    assert!(
        authority
            .verify_field_copies(&image, &absent, &sites, &returns, &Default::default())
            .is_err()
    );
}

#[test]
fn method_array_reads_require_the_selected_native_word_after_adaptation() {
    use verum_vbc::Instruction as I;
    let module = compile(
        r#"
        implement UInt64 {
            public fn to_be_bytes(self) -> [Byte; 8] {
                let bytes: [Byte; 8] = [17; 8];
                bytes
            }
        }
        fn consume(index: Int) -> Int {
            let word: UInt64 = 7;
            let bytes: [Byte; 8] = word.to_be_bytes();
            if index == 0 { bytes[0] as Int } else { bytes[index] as Int }
        }
        "#,
    );
    let consumer = module.find_function_by_name("consume").unwrap();
    let instructions = module
        .get_function(consumer)
        .unwrap()
        .instructions
        .as_deref()
        .unwrap();
    let pc = instructions
        .iter()
        .position(|op| matches!(op, I::CallM { .. }))
        .unwrap();
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("returned_method").with_debug_info(false),
    );
    lower.lower_module(&module).unwrap();
    lower.module().verify().unwrap();
    let calls = lower.native_calls.resolve(lower.module());
    let sites = lower.native_calls.resolve_reference_sites(&calls);
    let verify = |edges: &_| {
        lower
            .native_calls
            .verify_byte_copies(edges, &sites, &lower.array_returns)
    };
    verify(&calls).unwrap();
    let caller = lower
        .native_calls
        .declarations()
        .iter()
        .find_map(|(&instance, declaration)| (*declaration == consumer).then_some(instance))
        .unwrap();
    let edges = calls.get(&caller).unwrap();
    assert_eq!(edges.len(), 1);
    assert_eq!(edges[0].1.instruction, pc);
    assert_eq!(
        lower.native_calls.declarations()[&edges[0].0].0,
        id(&module, "UInt64.to_be_bytes")
    );
    // Change only the captured producer, while source, method name, declared
    // array extent, and both reads remain the same.
    for mutation in 0..6 {
        let mut changed = calls.clone();
        let edges = changed.get_mut(&caller).unwrap();
        match mutation {
            0 => edges.clear(),
            1 => edges[0].1.result = None,
            2 => edges[0].1.result_view = ResultView::Opaque,
            3 => edges[0].1.destination += 1,
            4 => edges[0].1.instruction += 1,
            _ => edges.push(edges[0].clone()),
        }
        assert!(verify(&changed).is_err());
    }
}

#[test]
fn record_load_is_bound_to_the_original_cell_register_and_final_operand() {
    use crate::llvm::{
        native_call::{
            NativeArgument, NativeCallAuthority, NativeCallReceipt, ReferenceSite,
            ReferenceSiteKind,
        },
        return_representation::{self, RecordLoads},
    };
    use verum_common::List;
    use verum_llvm::values::{AsValueRef, InstructionValue};
    use verum_vbc::{Instruction as I, Reg, instruction::RegRange};

    // Keep a real mutable record and shared slice declaration. Fix the
    // operand registers so mutations can distinguish both physical words.
    let mut vbc = compile(
        r#"
        type Cell is { value: Int };
        fn measure(cell: &mut Cell, data: &[Byte]) { cell.value = data.len(); }
        fn caller(data: &[Byte]) {
            let mut cell = Cell { value: 0 };
            measure(&mut cell, data);
        }
    "#,
    );
    let measure = id(&vbc, "measure");
    let caller = id(&vbc, "caller");
    vbc.functions[measure as usize].instructions = Some(vec![
        I::Len {
            dst: Reg(2),
            arr: Reg(1),
            type_hint: 0,
        },
        I::SetF {
            obj: Reg(0),
            value: Reg(2),
            field_idx: 0,
        },
        I::RetV,
    ]);
    let f = &mut vbc.functions[caller as usize];
    let cell_type = f
        .instructions
        .as_ref()
        .unwrap()
        .iter()
        .find_map(|op| {
            if let I::New { type_id, .. } = op {
                Some(*type_id)
            } else {
                None
            }
        })
        .unwrap();
    f.register_count = f.register_count.max(6);
    f.instructions = Some(vec![
        I::New {
            dst: Reg(1),
            type_id: cell_type,
            field_count: 1,
        },
        I::RefLocal {
            dst: Reg(2),
            src: Reg(1),
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(0),
        },
        I::Call {
            dst: Reg(5),
            func_id: measure,
            args: RegRange::new(Reg(3), 2),
        },
        I::RetV,
    ]);
    let ctx = Context::create();
    let module = ctx.create_module("record_load");
    module.set_triple(&verum_llvm::targets::TargetTriple::create(
        "aarch64-apple-darwin",
    ));
    let word = ctx.i64_type();
    let unit = ctx.void_type();
    let callee = module.add_function(
        "measure",
        unit.fn_type(&[word.into(), word.into()], false),
        Some(Linkage::Internal),
    );
    let owner = module.add_function("caller", unit.fn_type(&[word.into()], false), None);
    let builder = ctx.create_builder();
    builder.position_at_end(ctx.append_basic_block(callee, "entry"));
    let ptr = ctx.ptr_type(Default::default());
    let object = builder
        .build_int_to_ptr(
            callee.get_first_param().unwrap().into_int_value(),
            ptr,
            "object",
        )
        .unwrap();
    let shared = builder
        .build_int_to_ptr(
            callee.get_nth_param(1).unwrap().into_int_value(),
            ptr,
            "slice",
        )
        .unwrap();
    // SAFETY: plain non-inbounds address calculations in this IR-only
    // fixture. No test invokes the callee with fabricated object storage.
    let (field, extent) = unsafe {
        (
            builder
                .build_gep(
                    ctx.i8_type(),
                    object,
                    &[word.const_int(verum_common::layout::object_field_offset(0), false)],
                    "value",
                )
                .unwrap(),
            builder
                .build_gep(word, shared, &[word.const_int(1, false)], "extent")
                .unwrap(),
        )
    };
    let size = builder.build_load(word, extent, "size").unwrap();
    builder.build_store(field, size).unwrap();
    builder.build_return(None).unwrap();
    builder.position_at_end(ctx.append_basic_block(owner, "entry"));
    let slot = builder.build_alloca(word, "local").unwrap();
    let record = builder.build_alloca(word.array_type(4), "record").unwrap();
    let bits = builder
        .build_ptr_to_int(record, word, "owner_word")
        .unwrap();
    builder.build_store(slot, bits).unwrap();
    let original = builder
        .build_ptr_to_int(slot, word, "original_cell")
        .unwrap();
    let slice = owner.get_first_param().unwrap();
    let call = builder
        .build_call(callee, &[original.into(), slice.into()], "")
        .unwrap();
    builder.build_return(None).unwrap();
    module.verify().unwrap();

    let mut authority = NativeCallAuthority::default();
    authority.capture(measure, callee, List::new(), List::new());
    authority.capture(
        caller,
        owner,
        List::from_iter([NativeCallReceipt {
            instruction: 4,
            destination: 5,
            call,
            arguments: List::from_iter([
                NativeArgument {
                    view: ArgumentView::Register(3),
                    value: original.into(),
                },
                NativeArgument {
                    view: ArgumentView::Register(4),
                    value: slice.into(),
                },
            ]),
            result: None,
            result_view: ResultView::Word,
        }]),
        List::from_iter([ReferenceSite {
            instruction: 1,
            kind: ReferenceSiteKind::SlotOutput(2),
            anchor: slot.as_instruction_value(),
        }]),
    );
    let calls = authority.discard_stale(&module);
    let sites = authority.resolve_reference_sites(&calls);
    let edge = &calls.values().flatten().next().unwrap().1;
    let mut loads = RecordLoads::default();
    assert!(!loads.matches(edge, Reg(3)));
    return_representation::apply(&ctx, &module, &vbc, &authority, &calls, &sites, false, &mut loads)
        .unwrap();
    module.verify().unwrap();
    assert!(loads.matches(edge, Reg(3)));
    assert!(!loads.matches(edge, Reg(4)));
    let mut adjusted = edge.clone();
    adjusted.arguments[0].view = ArgumentView::Adjusted(3);
    assert!(!loads.matches(&adjusted, Reg(3)));
    let mut other = edge.clone();
    other.arguments[0].value = slice.into();
    assert!(!loads.matches(&other, Reg(3)));
    // SAFETY: the module owns this live, verified call throughout the test.
    let instruction = unsafe { InstructionValue::new(edge.call.as_value_ref()) };
    assert_eq!(instruction.get_operand(1).unwrap().value(), Some(slice));
    let loaded = instruction.get_operand(0).unwrap().value().unwrap();
    assert_ne!(loaded.as_value_ref(), original.as_value_ref());
    assert!(instruction.set_operand(0, original));
    assert!(!loads.matches(edge, Reg(3)));
    assert!(instruction.set_operand(0, loaded));
    assert!(loads.matches(edge, Reg(3)));
}

#[test]
fn borrowed_scalar_results_keep_the_full_word_through_forwarding() {
    use verum_vbc::TypeRef;

    let module = compile(r#"
        type Cell is { pad: Int, flag: Bool, sample: Float32 };
        fn field(cell: &Cell) -> &Bool { &cell.flag }
        fn relay(cell: &Cell) -> &Bool { field(cell) }
        fn writable(cell: &mut Cell) -> &mut Bool { &mut cell.flag }
        fn sample(cell: &Cell) -> &Float32 { &cell.sample }
        fn value(cell: &Cell) -> Bool { cell.flag }
    "#);
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("borrowed_scalar").with_debug_info(false),
    );
    lower.lower_module(&module).unwrap();
    lower.module().verify().unwrap();
    for name in ["field", "relay", "writable", "sample", "value"] {
        let key = id(&module, name);
        let body = module.get_function(verum_vbc::module::FunctionId(key)).unwrap();
        assert_eq!(
            matches!(body.semantic_return.as_ref(), Some(TypeRef::Reference { .. })),
            name != "value",
            "{name}",
        );
        let signature = lower.functions.get(&key).unwrap().get_type();
        let bits = signature.get_return_type().unwrap().into_int_type().get_bit_width();
        assert_eq!(bits, if name == "value" { 1 } else { 64 }, "{name}");
    }
    let calls = lower.native_calls.resolve(lower.module());
    let relay = calls.get(&id(&module, "relay")).unwrap();
    let (_, receipt) = relay.iter().find(|(target, _)| *target == id(&module, "field")).unwrap();
    assert_eq!(receipt.result_view, ResultView::Word);
}
