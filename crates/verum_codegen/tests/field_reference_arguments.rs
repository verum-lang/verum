//! T1537: references passed across a call keep the original field address.
use verum_codegen::llvm::{LoweringConfig, RefTier, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_vbc::codegen::VbcCodegen;

fn ir(source: &str) -> String {
    let ast = Parser::new(source).parse_module().expect("parse");
    let vbc = VbcCodegen::new().compile_module(&ast).expect("VBC");
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("field_refs")
            .with_default_tier(RefTier::Tier1)
            .with_debug_info(false),
    );
    lower.lower_module(&vbc).expect("LLVM");
    assert!(lower.module().get_function("probe").unwrap().verify(true));
    lower.get_ir().to_string()
}

#[test]
fn scalar_reference_call_keeps_field_address() {
    let output = ir(r#"
        type Cell is { padding: Int, value: Int };
        fn replace_value(p: &mut Int) { *p = 77; }
        fn probe(c: &mut Cell) { replace_value(&mut c.value); }
    "#);
    assert!(output.contains("refield_arg_addr"), "{output}");
}

#[test]
fn borrowed_field_forwarding_keeps_address_across_alias() {
    let output = ir(r#"
        type Cell is { padding: Int, value: Int };
        fn inspect(p: &Int) -> Int { *p }
        fn forward(p: &Int) -> Int { inspect(p) }
        fn probe(c: &Cell) -> Int { let alias = &c.value; forward(alias) }
    "#);
    assert!(output.contains("refield_arg_addr"), "{output}");
}

#[test]
fn generic_call_reads_the_original_scalar_field_cell() {
    let source = r#"
        type Cell is { padding: Int, value: Int };
        fn inspect<T>(marker: T, field: &Int) -> Int { *field }
        fn probe(cell: &Cell, unused: Bool) -> Int { inspect<Int>(0, &cell.value) }
    "#;
    // The concrete specialization installs a cleanup handler. Exercise it
    // through the linked runtime on targets with a native image harness.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    check_linked_probe(&format!(r#"{source}
        fn main() -> Int {{
            let cell = Cell {{ padding: 11, value: 73 }};
            let result = probe(&cell, false);
            if cell.padding != 11 || cell.value != 73 {{ return 1; }}
            result
        }}
    "#));
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let (value, fields) = execute(source, 11, 73, false);
        assert_eq!(value, 73);
        assert_eq!(&fields[3..], &[11, 73]);
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn generic_exchange_returns_the_old_record_and_updates_only_the_selected_field() {
    source_image::run(r#"
        type Number is { value: Int };
        type Pair is { left: Number, right: Number };
        fn exchange<T>(place: &mut T, new_value: T) -> T {
            @intrinsic("replace", place, new_value)
        }
        fn change(pair: &mut Pair, left: Bool, value: Int) -> Int {
            let place = if left { &mut pair.left } else { &mut pair.right };
            let old = exchange(place, Number { value });
            old.value
        }
        fn main() -> Int {
            let mut pair = Pair { left: Number { value: 11 }, right: Number { value: 31 } };
            if change(&mut pair, false, 42) != 31 { return 1; }
            if pair.left.value != 11 || pair.right.value != 42 { return 2; }
            if change(&mut pair, true, 23) != 11 { return 3; }
            if pair.left.value != 23 || pair.right.value != 42 { return 4; }
            73
        }
    "#);
}

#[test]
fn field_reference_cast_has_explicit_raw_address_conversion() {
    let output = ir(r#"
        type Cell is { padding: Int, value: Int };
        fn probe(c: &Cell) -> &unsafe Byte { &c.value as &unsafe Byte }
    "#);
    assert!(output.contains("refield_raw_addr"), "{output}");
}

#[test]
fn returned_call_result_does_not_retain_field_reference_identity() {
    let output = ir(r#"
        type Value is { count: Int };
        type Pair is { left: Value, right: Value };
        implement Value {
            fn equal(&self, other: &Value) -> Bool { self.count == other.count }
        }
        fn compare(left: &Value, right: &Value) -> Bool { left.equal(right) }
        fn probe(pair: &Pair) -> Bool { pair.left.equal(&pair.right) }
        fn direct(pair: &Pair) -> Bool { compare(&pair.left, &pair.right) }
    "#);
    for name in ["probe", "direct"] {
        let start = output.find(&format!("@{name}(")).expect("declared function");
        let body = output[start..].split_once("\n}").unwrap().0;
        assert!(body.contains("refield_loaded"), "{body}");
        assert!(!body.contains("refield_slot_addr"), "{body}");
    }
}

#[test]
fn comparing_a_nested_field_and_returning_a_variant_preserves_the_receiver() {
    source_image::run(r#"
        type Scale is Raw | Rounded;
        type Reading is Missing | Present(Int);
        type Sample is { padding: Int, number: Int };
        type Meter is { sample: Sample };
        type Device is { meter: Meter, serial: Int };
        implement Sample {
            fn read(&self, scale: Scale) -> Int {
                match scale { Scale.Raw => self.number, Scale.Rounded => 0 }
            }
        }
        implement Meter {
            fn ready(&self) -> Bool { self.sample.read(Scale.Raw) == 23 }
        }
        implement Device {
            fn current(&self) -> Reading {
                if self.meter.ready() { Reading.Present(self.serial) } else { Reading.Missing }
            }
        }
        fn device(n: Int) -> Device {
            Device { meter: Meter { sample: Sample { padding: 5, number: n } }, serial: 73 }
        }
        fn main() -> Int {
            let cold = device(0);
            let hot = device(23);
            if cold.meter.ready() { return 11; }
            if !hot.meter.ready() { return 12; }
            if !(cold.current() is Reading.Missing) { return 13; }
            match hot.current() { Reading.Present(n) => n, Reading.Missing => 14 }
        }
    "#);
}

fn execute(source: &str, first: i64, second: i64, choose: bool) -> (i64, [i64; 5]) {
    execute_with_runtime(source, first, second, choose, &[])
}

fn execute_with_runtime(
    source: &str,
    first: i64,
    second: i64,
    choose: bool,
    runtime: &[&str],
) -> (i64, [i64; 5]) {
    use verum_llvm::targets::{InitializationConfig, Target};
    Target::initialize_native(&InitializationConfig::default()).expect("native target");
    let ast = Parser::new(source).parse_module().expect("parse");
    let mut vbc = VbcCodegen::new().compile_module(&ast).expect("VBC");
    // Match native source execution: concrete calls select their declared
    // specialization before lowering, including the callee's typed cleanup.
    for function in &mut vbc.functions {
        function.is_generic = !function.type_params.is_empty();
        let start = function.bytecode_offset as usize;
        let mut instructions = verum_vbc::bytecode::decode_instructions(
            &vbc.bytecode[start..start + function.bytecode_length as usize],
        ).expect("loaded source body");
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
        function.instructions = Some(instructions);
    }
    let graph = verum_vbc::mono::module_instantiations(&vbc).expect("declared call witnesses");
    let vbc = verum_vbc::mono::monomorphize_minimal(vbc, &graph)
        .expect("specialized source module").module;
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("field_refs")
            .with_default_tier(RefTier::Tier1)
            .with_debug_info(false),
    );
    lower.lower_module(&vbc).expect("LLVM");
    // A reference load can call a runtime helper and use its globals.
    // Use the complete lowering and retain every dependency of probe.
    let executable = lower.into_module();
    for name in runtime {
        executable.get_function(name).expect(name);
    }
    executable.verify().expect("valid source IR");
    let word = context.i64_type();
    let signature = word.fn_type(&[word.into(), context.bool_type().into()], false);
    let engine = verum_codegen::llvm::jit::prepare(executable, &[("probe", signature)])
        .expect("linked probe and runtime");
    let mut fields = [0_i64, 0, 0, first, second];
    // SAFETY: probe takes a native record handle and Bool, returning Int. The
    // storage includes the 24-byte object header and both 8-byte field slots.
    let result = unsafe {
        engine
            .get_function::<unsafe extern "C" fn(u64, bool) -> i64>("probe")
            .expect("probe")
            .call(fields.as_mut_ptr() as u64, choose)
    };
    (result, fields)
}

#[test]
fn mutation_through_forwarded_alias_reaches_original_field() {
    let (result, fields) = execute(
        r#"
        type Cell is { padding: Int, value: Int };
        fn assign_cell_value(p: &mut Int) { *p = 77; }
        fn forward(p: &mut Int) { assign_cell_value(p); }
        fn probe(c: &mut Cell, unused: Bool) -> Int {
            let alias = &mut c.value;
            let copied_alias = alias;
            forward(copied_alias);
            c.value
        }
    "#,
        41,
        17,
        false,
    );
    assert_eq!(result, 77);
    assert_eq!(&fields[3..], &[41, 77]);
}

#[test]
fn conditional_reference_preserves_each_runtime_branch() {
    let source = r#"
        type Cell is { padding: Int, value: Int };
        fn assign_cell_value(p: &mut Int) { *p = 77; }
        fn probe(c: &mut Cell, choose: Bool) -> Int {
            let alias = if choose { &mut c.value } else { &mut c.padding };
            assign_cell_value(alias);
            c.value
        }
    "#;
    assert_eq!(&execute(source, 41, 17, true).1[3..], &[41, 77]);
    assert_eq!(&execute(source, 41, 17, false).1[3..], &[77, 17]);
}

#[test]
fn loop_reference_aliases_do_not_keep_the_previous_iteration_address() {
    let (_, fields) = execute(
        r#"
        type Cell is { padding: Int, value: Int };
        fn assign_cell_value(p: &mut Int, value: Int) { *p = value; }
        fn probe(c: &mut Cell, unused: Bool) -> Int {
            let mut i = 0;
            while i < 2 {
                let alias = if i == 0 { &mut c.padding } else { &mut c.value };
                assign_cell_value(alias, 70 + i);
                i += 1;
            }
            c.value
        }
    "#,
        41,
        17,
        false,
    );
    assert_eq!(&fields[3..], &[70, 71]);
}

#[test]
fn dereferenced_by_value_argument_does_not_receive_the_cell_address() {
    let (result, fields) = execute(
        r#"
        type Cell is { padding: Int, value: Int };
        fn echo(value: Int) -> Int { value + 1 }
        fn probe(c: &Cell, unused: Bool) -> Int {
            let alias = &c.value;
            echo(*alias)
        }
    "#,
        41,
        17,
        false,
    );
    assert_eq!(result, 18);
    assert_eq!(&fields[3..], &[41, 17]);
}

#[test]
fn raw_cast_of_borrowed_field_writes_the_original_cell() {
    let (result, fields) = execute(
        r#"
        type Cell is { padding: Int, value: Int };
        fn probe(c: &mut Cell, unused: Bool) -> Int {
            let alias = &mut c.value;
            let raw = alias as &unsafe Int;
            unsafe { *raw = 77; }
            c.value
        }
    "#,
        41,
        17,
        false,
    );
    assert_eq!(result, 77);
    assert_eq!(&fields[3..], &[41, 77]);
}

#[test]
fn method_reference_argument_preserves_cell_and_record_receiver() {
    let (result, fields) = execute(
        r#"
        type Cell is { padding: Int, value: Int };
        implement Cell {
            fn assign_other(&self, destination: &mut Int) { *destination = self.padding; }
        }
        fn probe(c: &mut Cell, unused: Bool) -> Int {
            c.assign_other(&mut c.value);
            c.value
        }
    "#,
        41,
        17,
        false,
    );
    assert_eq!(result, 41);
    assert_eq!(&fields[3..], &[41, 41]);
}

#[test]
fn replacing_a_reference_register_with_a_value_clears_provenance() {
    let (result, fields) = execute(
        r#"
        type Cell is { padding: Int, value: Int };
        fn inspect(p: &Int) -> Int { *p }
        fn echo(value: Int) -> Int { value }
        fn probe(c: &Cell, unused: Bool) -> Int {
            { let alias = &c.value; let seen = inspect(alias); }
            let value = 123;
            echo(value)
        }
    "#,
        41,
        17,
        false,
    );
    assert_eq!(result, 123);
    assert_eq!(&fields[3..], &[41, 17]);
}

#[cfg(target_os = "macos")]
#[test]
fn forwarded_field_reference_reaches_native_futex_mismatch_precheck() {
    let (result, fields) = execute_with_runtime(
        r#"
        type Cell is { padding: Int, value: Int };
        fn wait_once(addr: &Int) -> Int {
            @intrinsic("futex_wait", addr as &unsafe Byte, 8, 0_u64)
        }
        fn probe(c: &Cell, unused: Bool) -> Int { wait_once(&c.value) }
    "#,
        41,
        7,
        false,
        &["verum_futex_wait", "__ulock_wait"],
    );
    assert_eq!(
        result, -11,
        "mismatched value returns EAGAIN without waiting"
    );
    assert_eq!(&fields[3..], &[41, 7]);
}

#[test]
fn provenance_clear_builder_failure_returns_a_lowering_error() {
    use verum_codegen::llvm::{context::FunctionContext, instruction::lower_instruction};
    use verum_vbc::{Instruction, Reg};
    let context = Context::create();
    let module = context.create_module("write_error");
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    let entry = context.append_basic_block(function, "entry");
    ctx.builder().position_at_end(entry);
    ctx.prepare_field_reference_slots([0]).expect("provenance slot");
    ctx.builder().clear_insertion_position();
    let error = lower_instruction(&mut ctx, &Instruction::LoadI { dst: Reg(0), value: 3 })
        .expect_err("failed provenance clearing must reject lowering");
    assert!(error.to_string().contains("Builder error"), "{error}");
}

#[test]
fn parameter_write_failure_is_checked_before_the_next_instruction() {
    use verum_codegen::llvm::{context::FunctionContext, instruction::lower_instruction};
    use verum_vbc::Instruction;
    let context = Context::create();
    let module = context.create_module("parameter_error");
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    let entry = context.append_basic_block(function, "entry");
    ctx.builder().position_at_end(entry);
    ctx.prepare_field_reference_slots([0]).expect("provenance slot");
    ctx.builder().clear_insertion_position();
    ctx.set_register(0, context.i64_type().const_zero().into());
    // Restoring the builder cannot erase the earlier failed register write.
    ctx.builder().position_at_end(entry);
    assert!(lower_instruction(&mut ctx, &Instruction::RetV).is_err());
    assert!(entry.get_terminator().is_none());
}

#[test]
fn narrow_native_references_keep_signedness_and_width() {
    let output = ir(r#"
        fn probe(s: &Int16, u: &UInt8) -> Int { (*s as Int) + (*u as Int) }
    "#);
    for instruction in ["load i16", "sext i16", "load i8", "zext i8"] {
        assert!(output.contains(instruction), "missing {instruction} in {output}");
    }
}

fn attenuate_reference(dst: u16, src: u16) -> verum_vbc::Instruction {
    use verum_vbc::{Instruction, Reg, instruction::CbgrSubOpcode, value::Capabilities};
    let mut operands = verum_common::List::<u8>::new().into();
    verum_vbc::encoding::encode_reg(Reg(dst), &mut operands);
    verum_vbc::encoding::encode_reg(Reg(src), &mut operands);
    operands.extend_from_slice(&Capabilities::READ_ONLY.0.to_le_bytes());
    Instruction::CbgrExtended { sub_op: CbgrSubOpcode::CapAttenuate as u8, operands }
}

#[test]
fn attenuation_keeps_the_field_place_through_aliases_and_clears_replaced_places() {
    use verum_codegen::llvm::{context::FunctionContext, instruction::lower_instruction};
    use verum_llvm::targets::{InitializationConfig, Target, TargetMachine};
    use verum_vbc::{Instruction, Reg, instruction::CbgrSubOpcode};
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    // Keep the field reference, replace it with an ordinary reference, or
    // replace its copied destination with a scalar.
    for overwrite in [None, Some(Reg(0)), Some(Reg(2))] {
        let context = Context::create();
        let module = context.create_module("attenuated_place");
        module.set_triple(&TargetMachine::get_default_triple());
        let word = context.i64_type();
        let function = module.add_function("probe", word.fn_type(&[word.into(), word.into()], false), None);
        let mut ctx = FunctionContext::new(&context, &module, function, "probe");
        ctx.builder().position_at_end(context.append_basic_block(function, "entry"));
        ctx.prepare_field_reference_slots([0, 1, 2]).unwrap();
        ctx.set_register(0, word.const_int(73, false).into());
        ctx.set_field_reference_address(0, function.get_nth_param(0).unwrap().into_int_value()).unwrap();
        ctx.mark_ref_param_register(0);
        ctx.set_sticky_type_hint(0, "Int".into());
        // Reusing dst must replace this different place and its old type facts.
        ctx.set_register(1, word.const_int(19, false).into());
        ctx.set_field_reference_address(1, function.get_nth_param(1).unwrap().into_int_value()).unwrap();
        ctx.set_sticky_type_hint(1, "Bool".into());
        if overwrite == Some(Reg(0)) {
            // A native reference parameter already contains the cell address;
            // it must not inherit the previous field's separate address slot.
            ctx.set_register(0, function.get_nth_param(1).unwrap());
            ctx.mark_ref_param_register(0);
        }
        lower_instruction(&mut ctx, &attenuate_reference(0, 0)).unwrap();
        lower_instruction(&mut ctx, &attenuate_reference(1, 0)).unwrap();
        assert_eq!(ctx.sticky_type_hint(1), Some("Int"));
        assert!(ctx.is_ref_param_register(1));
        lower_instruction(&mut ctx, &Instruction::Mov { dst: Reg(2), src: Reg(1) }).unwrap();
        let result = if overwrite == Some(Reg(2)) {
            lower_instruction(&mut ctx, &Instruction::LoadI { dst: Reg(2), value: 123 }).unwrap();
            assert!(!ctx.is_ref_param_register(2));
            // Inspect the address sidecar directly. A scalar is not an operand
            // for a reference conversion, and must retain no former cell.
            ctx.field_reference_address(2).unwrap().unwrap().into()
        } else {
            lower_instruction(&mut ctx, &Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::ToRawPtr as u8,
                operands: [3, 2].into(),
            }).unwrap();
            ctx.get_register(3).unwrap()
        };
        ctx.builder().build_return(Some(&result)).unwrap();
        module.verify().unwrap();
        drop(ctx);
        let signature = word.fn_type(&[word.into(); 2], false);
        let engine = verum_codegen::llvm::jit::prepare(module, &[("probe", signature)]).unwrap();
        // SAFETY: the generated function has exactly this two-word input/result ABI.
        let probe = unsafe { engine.get_function::<unsafe extern "C" fn(u64, u64) -> u64>("probe") }.unwrap();
        let original = 73_i64;
        let replaced = 19_i64;
        let original_address = (&original as *const i64) as u64;
        let replaced_address = (&replaced as *const i64) as u64;
        // SAFETY: these live addresses are only forwarded, never dereferenced by the generated function.
        let result = unsafe { probe.call(original_address, replaced_address) };
        let expected = match overwrite {
            Some(Reg(0)) => replaced_address,
            Some(Reg(2)) => 0,
            None => original_address,
            _ => unreachable!(),
        };
        assert_eq!(result, expected);
        assert_eq!((original, replaced), (73, 19));
    }
}

#[test]
fn distinct_attenuation_destinations_receive_field_provenance_slots() {
    use verum_vbc::{Instruction, Reg, instruction::CbgrSubOpcode};
    for wide in [false, true] {
        let ast = Parser::new(r#"
            type Cell is { padding:Int, value:Int };
            fn inspect(value:&Int)->Int { *value }
            fn probe(cell:&Cell, unused:Bool)->Int { inspect(&cell.value) }
        "#).parse_module().unwrap();
        let mut vbc = VbcCodegen::new().compile_module(&ast).unwrap();
        let id = vbc.find_function_by_name("probe").unwrap();
        let function = vbc.functions.iter_mut().find(|function| function.id == id).unwrap();
        let destination = if wide { function.register_count.max(130) } else { function.register_count };
        function.register_count = destination + 1;
        let body = function.instructions.as_mut().unwrap();
        let index = body.iter().position(|instruction| matches!(instruction,
            Instruction::CbgrExtended { sub_op, .. } if *sub_op == CbgrSubOpcode::CapAttenuate as u8
        )).unwrap();
        let Instruction::CbgrExtended { operands, .. } = &body[index] else { unreachable!() };
        let mut offset = 0;
        let original_destination = verum_vbc::encoding::decode_reg(operands, &mut offset).unwrap();
        let source = verum_vbc::encoding::decode_reg(operands, &mut offset).unwrap();
        assert_eq!(original_destination, source);
        // This low-level control gives the attenuation a distinct result register
        // and forwards it back. The original source currently uses self-aliasing.
        body[index] = attenuate_reference(destination, source.0);
        body.insert(index + 1, Instruction::Mov { dst: original_destination, src: Reg(destination) });
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(&context,
            LoweringConfig::debug("distinct_attenuation")
                .with_default_tier(RefTier::Tier1).with_debug_info(false));
        lower.lower_module(&vbc).unwrap();
        let probe = lower.module().get_function("probe").unwrap();
        assert!(probe.verify(true));
        use verum_llvm::values::AnyValue;
        let output = probe.print_to_string().to_string();
        assert!(output.contains(&format!("%r{destination}_field_addr = alloca i64")), "{output}");
        assert!(output.contains("refield_arg_addr"), "{output}");
    }
}

#[test]
fn inferred_scalar_local_and_forwarded_reference_keep_their_own_storage() {
    use verum_vbc::Instruction;

    let source = r#"
        type Cell is { padding: Int, value: Int };
        fn advance(offset: &mut Int, amount: Int) { *offset = *offset + amount; }
        fn forward(offset: &mut Int, amount: Int) { advance(offset, amount); }
        fn walk(initial: &mut Int) -> Int {
            let mut position = *initial + 4;
            while position < 9 {
                forward(&mut position, 2);
            }
            position
        }
        fn probe(cell: &mut Cell, choose: Bool) -> Int {
            let selected = if choose { &mut cell.value } else { &mut cell.padding };
            let result = walk(selected);
            forward(selected, 3);
            result
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (name, expected_slot_borrows) in [("walk", 1), ("forward", 0), ("probe", 0)] {
        let function = &wire.functions[wire.find_function_by_name(name).unwrap().0 as usize];
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let instructions =
            verum_vbc::bytecode::decode_instructions(&wire.bytecode[start..end]).unwrap();
        let slots = instructions.iter()
            .filter(|op| matches!(op, Instruction::RefLocal { .. }))
            .count();
        assert_eq!(slots, expected_slot_borrows, "{name}: {instructions:?}");
    }
    let (result, fields) = execute(source, 1, 2, false);
    assert_eq!(result, 9);
    assert_eq!(&fields[3..], &[4, 2]);
    let (result, fields) = execute(source, 1, 2, true);
    assert_eq!(result, 10);
    assert_eq!(&fields[3..], &[1, 5]);
}

#[test]
fn a_value_slot_borrow_passes_the_stored_record_to_an_object_reader() {
    let source = r#"
        type Holder<T> is { address: &unsafe mut T };
        type Cell is { padding: Int, value: Int };
        implement<T> Holder<T> {
            fn borrow(&self) -> &T { unsafe { &*self.address } }
        }
        fn inspect_cell(cell: &Cell) -> Int { cell.value }
        fn probe(holder: &Holder<Cell>, unused: Bool) -> Int { inspect_cell(holder.borrow()) }
    "#;
    let cell = [0_i64, 0, 0, 11, 73];
    // The first word is the slot's payload. Distinct remaining fields make an
    // unadapted read of the slot as a record produce a defined wrong answer.
    let storage = [cell.as_ptr() as i64, 0, 0, 17, 23];
    let (value, _) = execute(source, storage.as_ptr() as i64, 0, false);
    assert_eq!(value, 73);
}

#[test]
fn a_value_slot_borrow_preserves_the_address_for_scalar_dereference() {
    let source = r#"
        type Holder<T> is { address: &unsafe mut T };
        implement<T> Holder<T> {
            fn borrow(&self) -> &T { unsafe { &*self.address } }
        }
        fn inspect_number(value: &Int) -> Int { *value }
        fn probe(holder: &Holder<Int>, unused: Bool) -> Int { inspect_number(holder.borrow()) }
    "#;
    let scalar = 37_i64;
    let (value, _) = execute(source, &scalar as *const i64 as i64, 0, false);
    assert_eq!(value, 37);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[path = "support/source_image.rs"]
mod source_image;

#[cfg(target_os = "linux")]
#[path = "support/native_library.rs"]
mod native_library;

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn protocol_call_borrows_both_a_named_byte_and_a_packed_slice_element() {
    let source = include_str!("../../verum_vbc/tests/fixtures/bound_borrowed_byte.vr");
    check_linked_probe(source);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn check_linked_probe(source: &str) {
    let wire = source_image::module(source);
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
    #[cfg(target_os = "linux")]
    native_library::with_library(
        &source_image::specialize(wire),
        &[("verum_main", "observe_field_borrow")],
        |library| {
            // SAFETY: the exported source function takes no arguments and returns one Int word.
            let result = unsafe {
                let main = library.get::<unsafe extern "C" fn() -> i64>(b"observe_field_borrow").unwrap();
                main()
            };
            assert_eq!(result, 73);
        },
    );
}

#[cfg(target_os = "macos")]
#[test]
fn indexing_and_comparing_fields_preserve_the_containing_records_argument_convention() {
    source_image::run(r#"
        type Holder<T> is { address: &unsafe mut T };
        implement<T> Holder<T> {
            fn borrow(&self) -> &T { unsafe { &*self.address } }
        }
        type Entry is Message(Text) | Empty;
        type Document is { entries: List<(Int, Entry)> };
        fn inspect_document(record: &Document) -> Int {
            match &record.entries[0].1 {
                Entry.Message(value) => if record.entries[0].0 == 8 && *value == "ok" { 73 } else { 0 },
                _ => 0,
            }
        }
        fn main() -> Int {
            let mut record = Document { entries: [(8, Entry.Message("ok"))] };
            let holder: Holder<Document> = Holder { address: &mut record as &unsafe mut Document };
            inspect_document(holder.borrow())
        }
    "#);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_updates_only_the_selected_field() {
    check_linked_probe(
        r#"
        type Cell is { key: Int, value: Int };
        fn borrow(cell: &mut Cell, left: Bool) -> (Int, &mut Int) {
            let value = if left { &mut cell.key } else { &mut cell.value };
            (11, value)
        }
        fn change(cell: &mut Cell, left: Bool) -> Int {
            let (marker, value) = borrow(cell, left);
            let old = *value;
            *value = old + marker;
            old
        }
        fn main() -> Int {
            let mut cell = Cell { key: 3, value: 51 };
            if change(&mut cell, false) != 51 { return 1; }
            if cell.key != 3 || cell.value != 62 { return 2; }
            if change(&mut cell, true) != 3 { return 3; }
            if cell.key != 14 || cell.value != 62 { return 4; }
            73
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_survives_a_variant_payload() {
    check_linked_probe(
        r#"
        type Entry is { key: Int, value: Int };
        type Pick is Present((Int, &mut Int)) | Absent;
        fn select_entry(item: &mut Entry, take: Bool) -> Pick {
            if !take { return Pick.Absent; }
            Pick.Present((item.key, &mut item.value))
        }
        fn increment(item: &mut Entry, take: Bool) -> Int {
            match select_entry(item, take) {
                Pick.Present((key, value)) => {
                    let prior = *value;
                    *value = prior + key;
                    prior
                },
                Pick.Absent => 0,
            }
        }
        fn main() -> Int {
            let mut item = Entry { key: 13, value: 60 };
            if increment(&mut item, false) != 0 { return 1; }
            if increment(&mut item, true) != 60 { return 2; }
            if item.key != 13 { return 3; }
            item.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_does_not_turn_copied_values_into_addresses() {
    check_linked_probe(
        r#"
        type Cell is { key: Int, value: Int };
        fn snapshot(cell: &Cell) -> (Int, Int) {
            let alias = &cell.value;
            (cell.key, *alias)
        }
        fn main() -> Int {
            let mut cell = Cell { key: 8, value: 65 };
            let (key, value) = snapshot(&cell);
            cell.value = 7;
            if key != 8 || value != 65 { return 1; }
            key + value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_keeps_a_borrowed_record_readable_beside_a_mutable_scalar() {
    // Both tuple operands come from RefField. One consumer projects the
    // borrowed record directly and the other writes through a scalar cell.
    check_linked_probe(
        r#"
        type Reading is { code: Int, delta: Int };
        type Catalog is { reserved: Int, reading: Reading, neighbor: Int };
        type Cell is { key: Int, value: Int };
        type Selection is Present((&Reading, &mut Int)) | Absent;
        fn select_entry(catalog: &Catalog, cell: &mut Cell, take: Bool) -> Selection {
            if !take { return Selection.Absent; }
            Selection.Present((&catalog.reading, &mut cell.value))
        }
        fn update(catalog: &Catalog, cell: &mut Cell, take: Bool) -> Int {
            match select_entry(catalog, cell, take) {
                Selection.Present((reading, value)) => {
                    if reading.code != 3 { return 1; }
                    *value = *value + reading.delta;
                    reading.delta
                },
                Selection.Absent => 0,
            }
        }
        fn main() -> Int {
            let catalog = Catalog {
                reserved: 4, reading: Reading { code: 3, delta: 13 }, neighbor: 29
            };
            let mut cell = Cell { key: 17, value: 60 };
            if update(&catalog, &mut cell, false) != 0 { return 2; }
            if update(&catalog, &mut cell, true) != 13 { return 3; }
            if cell.key != 17 || catalog.reading.delta != 13 { return 4; }
            cell.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_uses_the_payload_argument_of_a_generic_sum() {
    check_linked_probe(
        r#"
        type Reading is { code: Int, delta: Int };
        type Catalog is { padding: Int, reading: Reading };
        type Cell is { key: Int, value: Int };
        type Choice<T> is Absent | Present(T);
        fn query(catalog: &Catalog, cell: &mut Cell, take: Bool) -> Choice<(&mut Int, &Reading)> {
            if !take { return Choice.Absent; }
            Choice.Present((&mut cell.value, &catalog.reading))
        }
        fn update(catalog: &Catalog, cell: &mut Cell, take: Bool) -> Int {
            match query(catalog, cell, take) {
                Choice.Present((value, reading)) => {
                    if reading.code != 5 { return 1; }
                    let old = *value;
                    *value = old + reading.delta;
                    old
                },
                Choice.Absent => 0,
            }
        }
        fn main() -> Int {
            let catalog = Catalog { padding: 7, reading: Reading { code: 5, delta: 12 } };
            let mut cell = Cell { key: 17, value: 61 };
            if update(&catalog, &mut cell, false) != 0 { return 2; }
            if update(&catalog, &mut cell, true) != 61 { return 3; }
            if cell.key != 17 || catalog.reading.code != 5 { return 4; }
            cell.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_survives_projection_into_a_second_sum() {
    check_linked_probe(
        r#"
        type Choice<T> is Absent | Present(T);
        type Bucket<K, V> is { key: K, value: V };

        fn pair<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<(&K, &mut V)> {
            if !take { return Choice.Absent; }
            Choice.Present((&slot.key, &mut slot.value))
        }

        fn step<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<&mut V> {
            match pair(slot, take) {
                Choice.Present((_key, value)) => Choice.Present(value),
                Choice.Absent => Choice.Absent,
            }
        }

        fn update(slot: &mut Bucket<Int, Int>, take: Bool) -> Int {
            match step(slot, take) {
                Choice.Present(value) => {
                    let before = *value;
                    if before != 61 { return 1; }
                    *value = before + 12;
                    before
                },
                Choice.Absent => 0,
            }
        }

        fn main() -> Int {
            let mut slot: Bucket<Int, Int> = Bucket { key: 17, value: 61 };
            if update(&mut slot, false) != 0 { return 2; }
            if update(&mut slot, true) != 61 { return 3; }
            if slot.key != 17 { return 4; }
            slot.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_forward() {
    check_linked_probe(
        r#"
        type Choice<T> is Absent | Present(T);
        type Bucket<K, V> is { key: K, value: V };

        fn pair<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<(&K, &mut V)> {
            if !take { return Choice.Absent; }
            Choice.Present((&slot.key, &mut slot.value))
        }

        fn scan<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<(&K, &mut V)> {
            let mut pos = 0;
            while pos < 1 {
                pos = pos + 1;
                if take {
                    return pair(slot, take);
                }
            }
            Choice.Absent
        }

        fn step<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<&mut V> {
            match scan(slot, take) {
                Choice.Present((_key, value)) => Choice.Present(value),
                Choice.Absent => Choice.Absent,
            }
        }

        fn update(slot: &mut Bucket<Int, Int>, take: Bool) -> Int {
            match step(slot, take) {
                Choice.Present(value) => {
                    let before = *value;
                    if before != 61 { return 1; }
                    *value = before + 12;
                    before
                },
                Choice.Absent => 0,
            }
        }

        fn main() -> Int {
            let mut slot: Bucket<Int, Int> = Bucket { key: 17, value: 61 };
            if update(&mut slot, false) != 0 { return 2; }
            if update(&mut slot, true) != 61 { return 3; }
            if slot.key != 17 { return 4; }
            slot.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_compose() {
    check_linked_probe(
        r#"
        type Choice<T> is Absent | Present(T);
        type Bucket<K, V> is { key: K, value: V };

        fn select_slot<K, V>(slot: &Bucket<K, V>) -> &Bucket<K, V> {
            slot
        }

        fn pair<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<(&K, &mut V)> {
            if !take { return Choice.Absent; }
            Choice.Present((&select_slot(slot).key, &mut slot.value))
        }

        fn step<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<&mut V> {
            match pair(slot, take) {
                Choice.Present((_key, value)) => Choice.Present(value),
                Choice.Absent => Choice.Absent,
            }
        }

        fn update(slot: &mut Bucket<Int, Int>, take: Bool) -> Int {
            match step(slot, take) {
                Choice.Present(value) => {
                    let before = *value;
                    if before != 61 { return 1; }
                    *value = before + 12;
                    before
                },
                Choice.Absent => 0,
            }
        }

        fn main() -> Int {
            let mut slot: Bucket<Int, Int> = Bucket { key: 17, value: 61 };
            if update(&mut slot, false) != 0 { return 2; }
            if update(&mut slot, true) != 61 { return 3; }
            if slot.key != 17 { return 4; }
            slot.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_wrapped() {
    check_linked_probe(
        r#"
        type Choice<T> is Absent | Present(T);
        type Bucket<K, V> is { key: K, value: V };

        fn pair<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<(&K, &mut V)> {
            if !take { return Choice.Absent; }
            Choice.Present((&slot.key, &mut slot.value))
        }

        type Cursor<K, V> is { slot: &mut Bucket<K, V>, pos: Int, limit: Int };
        type Values<K, V> is { cursor: Cursor<K, V> };

        fn scan<K, V>(cursor: &mut Cursor<K, V>) -> Choice<(&K, &mut V)> {
            while cursor.pos < cursor.limit {
                cursor.pos = cursor.pos + 1;
                return pair(cursor.slot, true);
            }
            Choice.Absent
        }

        fn step<K, V>(it: &mut Values<K, V>) -> Choice<&mut V> {
            match scan(&mut it.cursor) {
                Choice.Present((_key, value)) => Choice.Present(value),
                Choice.Absent => Choice.Absent,
            }
        }

        fn update(slot: &mut Bucket<Int, Int>, take: Bool) -> Int {
            let limit = if take { 1 } else { 0 };
            let mut it: Values<Int, Int> = Values { cursor: Cursor { slot: slot, pos: 0, limit: limit } };
            match step(&mut it) {
                Choice.Present(value) => {
                    let before = *value;
                    if before != 61 { return 1; }
                    *value = before + 12;
                    before
                },
                Choice.Absent => 0,
            }
        }

        fn main() -> Int {
            let mut slot: Bucket<Int, Int> = Bucket { key: 17, value: 61 };
            if update(&mut slot, false) != 0 { return 2; }
            if update(&mut slot, true) != 61 { return 3; }
            if slot.key != 17 { return 4; }
            slot.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_consumer() {
    check_linked_probe(
        r#"
        type Choice<T> is Absent | Present(T);
        type Bucket<K, V> is { key: K, value: V };

        fn pair<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<(&K, &mut V)> {
            if !take { return Choice.Absent; }
            Choice.Present((&slot.key, &mut slot.value))
        }

        fn step<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<&mut V> {
            match pair(slot, take) {
                Choice.Present((_key, value)) => Choice.Present(value),
                Choice.Absent => Choice.Absent,
            }
        }

        fn update(slot: &mut Bucket<Int, Int>, take: Bool) -> Int {
            let mut go = take;
            let mut total = 0;
            loop {
                match step(slot, go) {
                    Choice.Present(value) => {
                        let before = *value;
                        if before != 61 { return 1; }
                        *value = before + 12;
                        total = total + before;
                        go = false;
                    },
                    Choice.Absent => break,
                }
            }
            total
        }

        fn main() -> Int {
            let mut slot: Bucket<Int, Int> = Bucket { key: 17, value: 61 };
            if update(&mut slot, false) != 0 { return 2; }
            if update(&mut slot, true) != 61 { return 3; }
            if slot.key != 17 { return 4; }
            slot.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn packed_field_reference_survives_a_record_factory_that_reads_its_borrow() {
    check_linked_probe(
        r#"
        type Choice<T> is Absent | Present(T);
        type Bucket<K, V> is { key: K, value: V, limit: Int };

        fn pair<K, V>(slot: &mut Bucket<K, V>, take: Bool) -> Choice<(&K, &mut V)> {
            if !take { return Choice.Absent; }
            Choice.Present((&slot.key, &mut slot.value))
        }

        type Cursor<K, V> is { slot: &mut Bucket<K, V>, pos: Int, limit: Int };
        type Values<K, V> is { cursor: Cursor<K, V> };

        fn scan<K, V>(cursor: &mut Cursor<K, V>) -> Choice<(&K, &mut V)> {
            while cursor.pos < cursor.limit {
                cursor.pos = cursor.pos + 1;
                return pair(cursor.slot, true);
            }
            Choice.Absent
        }

        fn step<K, V>(it: &mut Values<K, V>) -> Choice<&mut V> {
            match scan(&mut it.cursor) {
                Choice.Present((_key, value)) => Choice.Present(value),
                Choice.Absent => Choice.Absent,
            }
        }

        fn build_cursor<K, V>(slot: &mut Bucket<K, V>) -> Cursor<K, V> {
            let limit = slot.limit;
            Cursor { slot: slot, pos: 0, limit: limit }
        }

        fn build_values<K, V>(slot: &mut Bucket<K, V>) -> Values<K, V> {
            Values { cursor: build_cursor(slot) }
        }

        fn update(slot: &mut Bucket<Int, Int>) -> Int {
            let mut it: Values<Int, Int> = build_values(slot);
            match step(&mut it) {
                Choice.Present(value) => {
                    let before = *value;
                    if before != 61 { return 1; }
                    *value = before + 12;
                    before
                },
                Choice.Absent => 0,
            }
        }

        fn main() -> Int {
            let mut slot: Bucket<Int, Int> = Bucket { key: 17, value: 61, limit: 0 };
            if update(&mut slot) != 0 { return 2; }
            slot.limit = 1;
            if update(&mut slot) != 61 { return 3; }
            if slot.key != 17 { return 4; }
            slot.value
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn recursive_object_input_reads_each_new_local() {
    check_linked_probe(
        r#"
        type Pair is { first: Int, second: Int };
        fn visit(pair: &mut Pair, depth: Int) -> Int {
            if depth == 0 { return pair.second; }
            let mut next: Pair = Pair { first: pair.first + 1, second: pair.second };
            pair.first + visit(&mut next, depth - 1)
        }
        fn main() -> Int {
            let mut pair: Pair = Pair { first: 17, second: 38 };
            visit(&mut pair, 2)
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn recursive_place_input_preserves_replacement_and_reads_after_it() {
    check_linked_probe(
        r#"
        type Pair is { first: Int, second: Int };
        fn replace(pair: &mut Pair, first: Int, second: Int) {
            *pair = Pair { first: first, second: second };
        }
        fn visit(pair: &mut Pair, depth: Int) -> Int {
            if depth == 0 { return pair.second; }
            let first = pair.first;
            let second = pair.second;
            replace(pair, first + 1, second);
            let mut next: Pair = Pair { first: pair.first, second: pair.second };
            pair.first + visit(&mut next, depth - 1)
        }
        fn main() -> Int {
            let mut pair: Pair = Pair { first: 16, second: 38 };
            let result = visit(&mut pair, 2);
            if pair.first != 17 || pair.second != 38 { return 1; }
            result
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn scalar_method_reads_the_returned_field_instead_of_a_second_cell() {
    check_linked_probe(
        r#"
        type Pair is { left: Int, right: Int };
        implement Pair {
            fn left_ref(&self) -> &Int { &self.left }
            fn right_ref(&self) -> &Int { &self.right }
        }
        implement Int {
            fn read_cell(&self) -> Int { *self }
        }
        fn main() -> Int {
            let pair = Pair { left: 17, right: 56 };
            let plain = 31;
            if plain.read_cell() != 31 { return 1; }
            if pair.left_ref().read_cell() != 17 { return 2; }
            if pair.right_ref().read_cell() != 56 { return 3; }
            pair.left_ref().read_cell() + pair.right_ref().read_cell()
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn callable_entry_forwards_the_selected_mutable_receiver_to_an_object_reader() {
    check_linked_probe(
        r#"
        type Batch is { first: Int, length: Int };
        implement Batch {
            fn count(&self) -> Int { self.length }
            fn inspect(&mut self, compare: fn(Int, Int) -> Int) -> Int {
                measure(self.count(), compare)
            }
        }
        fn measure(n: Int, compare: fn(Int, Int) -> Int) -> Int {
            compare(n, 17)
        }
        fn main() -> Int {
            let mut batch = Batch { first: 9, length: 90 };
            let result = batch.inspect(|a, b| a - b);
            if batch.first != 9 || batch.length != 90 { return 1; }
            result
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn closure_method_spills_only_the_dereferenced_value() {
    check_linked_probe(
        r#"
        implement Int {
            fn difference(&self, other: &Int) -> Int { *self - *other }
        }
        fn apply(left: &Int, right: &Int, f: fn(&Int, &Int) -> Int) -> Int {
            f(left, right)
        }
        fn main() -> Int {
            let low = 17;
            let high = 90;
            apply(&low, &high, |a, b| (*b).difference(a))
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn captured_closure_maps_borrows_after_captures_and_preserves_plain_values() {
    check_linked_probe(
        r#"
        implement Int {
            fn difference(&self, other: &Int) -> Int { *self - *other }
        }
        fn apply(left: &Int, right: Int, f: fn(&Int, Int) -> Int) -> Int {
            f(left, right)
        }
        fn main() -> Int {
            let bias = 2;
            let low = 17;
            apply(&low, 88, |a, b| b.difference(a) + bias)
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn t5300_readonly_returned_field_loads_object_handle_while_mut_preserves_slot() {
    check_linked_probe(
        r#"
        type Payload is { first: Int, second: Int };
        type Holder is { item: Payload };
        type Guard is { holder: &Holder };
        implement Holder {
            fn read_item(&self) -> &Payload { &self.item }
            fn edit_item(&mut self) -> &mut Payload { &mut self.item }
        }
        implement Guard {
            fn data(&self) -> &Payload { &self.holder.item }
            fn deref_data(&self) -> &Payload { self.data() }
        }
        fn read_sum(p: &Payload) -> Int { p.first + p.second }
        fn main() -> Int {
            let mut h = Holder { item: Payload { first: 11, second: 22 } };
            // Positive: read-only returned slot address loads the Payload handle.
            let before = read_sum(h.read_item());
            if before != 33 { return 1; }
            // Negative control: mutable returned slot address must still allow
            // replacing the field in place through the returned `&mut Payload`.
            *h.edit_item() = Payload { first: 30, second: 43 };
            // Wrapper forwarding read-only field slot (`MutexGuard.deref` shape)
            // followed by field projection (`&inner.second`).
            let g = Guard { holder: &h };
            let second_ref = &g.deref_data().second;
            if *second_ref != 43 { return 2; }
            read_sum(h.read_item())
        }
    "#,
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn specialized_word_comparison_borrows_both_original_field_cells() {
    // The standard library supplies the underlying numeric implementations.
    // Equal values occupy distinct cells, so comparing addresses would fail.
    check_linked_probe(
        r#"
        type PartialEq is protocol { fn eq(&self, other: &Self) -> Bool; };
        implement PartialEq for UInt64 {
            fn eq(&self, other: &UInt64) -> Bool { *self == *other }
        }
        implement PartialEq for Int {
            fn eq(&self, other: &Int) -> Bool { *self == *other }
        }
        type Entry is { count: USize, offset: ISize };
        fn same<T: PartialEq>(left: &T, right: &T) -> Bool { left.eq(right) }
        fn main() -> Int {
            let a = Entry { count: 31 as USize, offset: (-4) as ISize };
            let b = Entry { count: 31 as USize, offset: (-4) as ISize };
            let c = Entry { count: 30 as USize, offset: 4 as ISize };
            if !same<USize>(&a.count, &b.count) { return 1; }
            if same<USize>(&a.count, &c.count) { return 2; }
            if !same<ISize>(&a.offset, &b.offset) { return 3; }
            if same<ISize>(&a.offset, &c.offset) { return 4; }
            73
        }
    "#,
    );
}
