//! Formation owns a snapshot; copying a callable shares that owned environment.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_fast_parser::Parser;
use verum_vbc::{Instruction, VbcModule, codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated, interpreter::Interpreter, serialize::serialize_module};

const DECLARATIONS: &str = r#"
mount core.base.protocols.Drop;
type Count is { value: Int };
type Payload is { count: &mut Count, value: Int };
implement Drop for Payload {
    fn drop(&mut self) { self.count.value = self.count.value + 1; }
}
fn make(count: &mut Count) -> fn() -> Int {
    let payload = Payload { count, value: 73 };
    || payload.value
}
fn invoke(callback: fn() -> Int) -> Int { callback() }
fn wrap(callback: fn() -> Int) -> fn() -> Int { || callback() }
"#;

fn compile(source: &str, unit: bool) -> VbcModule {
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("owned_callables"));
    canonical_drop::initialize(&mut codegen);
    compile_source(&mut codegen, &format!("{DECLARATIONS}\n{source}"), unit)
}

fn compile_source(codegen: &mut VbcCodegen, source: &str, unit: bool) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    if unit {
        codegen.collect_unit_declarations(&[&ast]).unwrap();
        codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
        codegen.finalize_module_from_state().unwrap()
    } else { codegen.compile_additional_module(&ast).unwrap() }
}

fn execute(module: VbcModule) -> Result<i64, String> {
    let entry = module.find_function_by_name("owned_callables.probe").unwrap();
    Interpreter::try_new_validated(module.into()).unwrap().execute_function(entry)
        .map(|value| value.try_as_i64().expect("Int result")).map_err(|error| error.to_string())
}

fn check(source: &str) {
    for unit in [false, true] {
        let module = compile(source, unit);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for (route, module) in [("source", module), ("wire", wire)] {
            assert_eq!(execute(module).unwrap(), 73, "unit={unit}, {route}");
        }
    }
}

#[test]
fn async_capable_fields_keep_named_and_captured_synchronous_producers() {
    check(r#"
        type Slot<A, B> is { call: async fn(A) -> B };
        fn successor(value: Int) -> Int { value + 1 }
        fn probe() -> Int {
            let named: Slot<Int, Int> = Slot { call: successor };
            let offset = 12;
            let captured: Slot<Int, Int> = Slot { call: move |value: Int| -> Int { value + offset } };
            (named.call)(20) + (captured.call)(40)
        }
    "#);
}

#[test]
fn field_allowances_preserve_direction_and_generic_binders() {
    for (field, supplied) in [
        ("fn(A) -> B", "async fn(A) -> B"),
        ("async fn(A) -> B", "fn(B) -> A"),
        ("async fn(A) -> B", "fn(A) -> A"),
        ("async fn(A) -> B", "fn(B) -> B"),
    ] {
        let source = format!(
            "type Slot<A, B> is {{ call: {field} }};\n\
             fn build<A, B>(source: {supplied}) -> Slot<A, B> {{ Slot {{ call: source }} }}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::with_config(CodegenConfig::new("field_allowances"))
            .compile_module(&ast)
            .expect_err("the producer cannot fulfill the field contract");
        assert!(error.to_string().contains("callable"), "{supplied} -> {field}: {error}");
    }
}

#[test]
fn escaped_capture_survives_its_source_owner_and_shared_handles_drop_once() {
    check(r#"
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let callback = make(&mut count);
                if count.value != 1 { return 10 + count.value; }
                {
                    let copied = callback;
                    if invoke(copied) != 73 { return 20; }
                }
                if count.value != 1 { return 30 + count.value; }
                if callback() != 73 { return 40; }
            }
            if count.value == 2 { 73 } else { 50 + count.value }
        }
    "#);
}

#[test]
fn captured_callable_keeps_its_owned_environment_alive() {
    check(r#"
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let callback = wrap(make(&mut count));
                if count.value != 1 { return 10 + count.value; }
                if invoke(callback) != 73 { return 20; }
                if callback() != 73 { return 30; }
            }
            if count.value == 2 { 73 } else { 40 + count.value }
        }
    "#);
}

#[test]
fn immutable_capture_formation_copies_nested_owned_values() {
    check(r#"
        type Outer is { payload: Payload };
        fn nested(count: &mut Count) -> fn() -> Int {
            let outer = Outer { payload: Payload { count, value: 73 } };
            || outer.payload.value
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            { let callback = nested(&mut count); if callback() != 73 { return 10; } }
            if count.value == 2 { 73 } else { 20 + count.value }
        }
    "#);
}

#[test]
fn callable_field_binding_retains_the_environment_owned_by_the_record() {
    check(r#"
        type Factory is { create: fn() -> Int };
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let factory = Factory { create: make(&mut count) };
                { let callback = factory.create; if callback() != 73 { return 10; } }
                if count.value != 1 { return 20 + count.value; }
                if (factory.create)() != 73 { return 30; }
            }
            if count.value == 2 { 73 } else { 40 + count.value }
        }
    "#);
}

#[test]
fn a_returned_callback_table_keeps_its_capture_but_each_custom_record_runs_drop() {
    check(r#"
        type Table is { call: fn() -> Int };
        type Stored is { table: Table };
        type StoredPayload is { payload: Payload };
        fn store(input: Table) -> Stored { Stored { table: input } }
        fn store_payload(input: Payload) -> StoredPayload { StoredPayload { payload: input } }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let kept = store(Table { call: make(&mut count) });
                if count.value != 1 || (kept.table.call)() != 73 { return 10; }
            }
            if count.value != 2 { return 20; }
            let mut copies = Count { value: 0 };
            {
                let kept = store_payload(Payload { count: &mut copies, value: 73 });
                if copies.value != 1 { return 30; }
            }
            if copies.value != 2 { return 40; }
            let mut last = Count { value: 0 };
            if invoke(make(&mut last)) != 73 || last.value != 2 { return 50; }
            73
        }
    "#);
}

#[test]
fn an_earlier_field_destructor_observes_the_not_yet_retired_sibling() {
    check(r#"
        type Watch is { sibling: &Int, count: &mut Count };
        type Slot is Vacant | Full(Watch);
        type Pair is { first: Slot, second: Int };
        implement Drop for Watch {
            fn drop(&mut self) { self.count.value = *self.sibling; }
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let mut pair = Pair { first: Vacant, second: 73 };
                pair.first = Full(Watch { sibling: &pair.second, count: &mut count });
            }
            count.value
        }
    "#);
}

#[test]
fn owned_capture_instructions_require_their_declared_wire_version() {
    use verum_vbc::instruction::{Reg, RegRange};
    use verum_vbc::types::{TypeId, TypeRef};

    for unit in [false, true] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("owned_callables"));
        codegen.initialize();
        let mut module = compile_source(&mut codegen,
            "fn probe()->Int { let n=73; let captured=||n; captured() }", unit);
        let capture = module.functions.iter().find(|f| f.closure_capture_count == Some(1)).unwrap().id;
        let probe = module.find_function_by_name("owned_callables.probe").unwrap();
        let int = TypeRef::Concrete(TypeId::INT);
        // Encode the 2.63 program directly. Today's source lowering also emits
        // unwind handlers, which have their own, later version requirements.
        let start = module.bytecode.len();
        for instruction in [
            Instruction::LoadI { dst: Reg(0), value: 73 },
            Instruction::NewClosure {
                dst: Reg(1), func_id: capture.0, captures: vec![Reg(0)], owns_captures: true,
                capture_types: Some(vec![Some(int.clone())]), lexical_types: vec![],
            },
            Instruction::CallClosure { dst: Reg(2), closure: Reg(1), args: RegRange::new(Reg(0), 0) },
            Instruction::DropTyped { src: Reg(1), type_ref: TypeRef::Function {
                is_async: false, params: vec![], return_type: Box::new(int), contexts: Default::default(),
            } },
            Instruction::Ret { value: Reg(2) },
        ] {
            verum_vbc::bytecode::encode_instruction(&instruction, &mut module.bytecode);
        }
        let descriptor = module.functions.iter_mut().find(|f| f.id == probe).unwrap();
        descriptor.bytecode_offset = start as u32;
        descriptor.bytecode_length = (module.bytecode.len() - start) as u32;
        descriptor.register_count = 3;
        descriptor.instructions = None;
        descriptor.value_uses = None;
        let current = serialize_module(&module).unwrap();
        let floor = verum_vbc::format::OWNED_CLOSURE_ENVIRONMENT_VERSION;
        for minor in [floor - 1, floor] {
            let mut direct = module.clone();
            direct.header.version_minor = minor;
            let direct_result = verum_vbc::validate::validate_module(&direct);
            let mut wire = current.clone();
            wire[6..8].copy_from_slice(&minor.to_le_bytes());
            let wire_result = deserialize_module_validated(&wire);
            if minor < floor {
                for error in [direct_result.unwrap_err(), wire_result.unwrap_err()] {
                    assert!(error.to_string().contains("owned closure environments require VBC minor 63"), "{error}");
                }
            } else {
                direct_result.unwrap();
                for image in [direct, wire_result.unwrap()] {
                    let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
                    assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(73));
                    let heap = vm.state.heap.stats();
                    assert_eq!(heap.total_allocs, heap.total_frees);
                }
            }
        }
    }
}

#[test]
fn a_legacy_capture_flag_cannot_authorize_shared_ownership() {
    for unit in [false, true] {
        let mut module = compile("fn probe()->Int {let value=73; let callback=||value; invoke(callback)}", unit);
        let original = std::mem::take(&mut module.bytecode);
        let mut changed = 0;
        for function in &mut module.functions {
            let start = function.bytecode_offset as usize;
            let mut body = verum_vbc::bytecode::decode_instructions(
                &original[start..start + function.bytecode_length as usize]).unwrap();
            verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut body);
            for instruction in &mut body {
                if let Instruction::NewClosure { captures, owns_captures, .. } = instruction
                    && !captures.is_empty() {
                    *owns_captures = false;
                    changed += 1;
                }
            }
            verum_vbc::bytecode::fixup_jump_offsets(&mut body);
            function.bytecode_offset = module.bytecode.len() as u32;
            for instruction in body { verum_vbc::bytecode::encode_instruction(&instruction, &mut module.bytecode); }
            function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
            function.instructions = None;
        }
        assert!(changed > 0);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for module in [module, wire] {
            let error = execute(module).unwrap_err();
            assert!(error.contains("captured environment requires an owned lifecycle"), "{error}");
        }
    }
}

#[test]
fn callable_field_retains_its_declared_refined_result() {
    check(r#"
        type NonNegative is Float{>= 0.0};
        type Meter<T> is { state: T, read: fn(T) -> NonNegative };
        fn squared(x: Float) -> NonNegative { x * x }
        fn observed<T>(meter: &Meter<T>) -> Float { (meter.read)(meter.state) }
        fn probe() -> Int {
            let meter: Meter<Float> = Meter { state: -7.0, read: squared };
            if observed(&meter) == 49.0 { 73 } else { 0 }
        }
    "#);
}
