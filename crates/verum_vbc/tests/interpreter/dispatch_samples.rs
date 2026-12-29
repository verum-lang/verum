//! Real wire and ordinary dispatch, with no instruction tracing or debug hook.
use super::*;
use crate::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef,
    bytecode::encode_instructions_with_fixup,
    instruction::BinaryFloatOp,
    interpreter::{
        InterpreterConfig, InterpreterError, InterpreterImage, dispatch_loop_table,
        dispatch_table::validate_frame_parameter_convention,
    },
    serialize::serialize_module,
};
use std::sync::atomic::AtomicBool;

fn image(ops: &[I]) -> VbcModule {
    let mut module = VbcModule::new("physical".into());
    let mut function = FunctionDescriptor::new(module.intern_string("test"));
    function.id = FunctionId(0);
    function.register_count = 4;
    function.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
    module.add_function(function);
    module.header.function_table_count = 1;
    module
}

fn push(state: &mut InterpreterState) {
    state
        .call_stack
        .push_frame(FunctionId(0), 4, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(4);
    validate_frame_parameter_convention(state).unwrap();
}

fn frame(ops: &[I]) -> InterpreterState {
    let mut state = InterpreterState::new(Arc::new(image(ops)));
    push(&mut state);
    state
}

fn accounted(report: &Report) {
    assert_eq!(report.clock_errors, 0);
    assert_eq!(report.overflow.samples, 0);
    assert_eq!(
        report.rows.iter().map(|(_, t)| t.samples).sum::<u64>(),
        report.selected
    );
    assert!(report.rows.iter().all(|(_, t)| t.zero_ns <= t.samples));
}

#[test]
fn dispatch_samples_preserve_float_regions_register_reuse_and_fallback() {
    let add = I::BinaryF {
        op: BinaryFloatOp::Add,
        dst: Reg(0),
        a: Reg(0),
        b: Reg(1),
    };
    let mut module = image(&[
        I::LoadF {
            dst: Reg(0),
            value: 1.0,
        },
        I::LoadF {
            dst: Reg(1),
            value: 2.0,
        },
        add.clone(),
        add.clone(),
        add.clone(),
        add,
        I::Ret { value: Reg(0) },
    ]);
    module.functions[0].return_type = TypeRef::Concrete(TypeId::FLOAT);
    let bytes = serialize_module(&module).unwrap();
    for counted in [false, true] {
        let prepare = || {
            let mut vm = InterpreterImage::decode(&bytes)
                .unwrap()
                .instantiate(InterpreterConfig {
                    count_instructions: counted,
                    ..InterpreterConfig::default()
                })
                .unwrap();
            push(&mut vm.state);
            vm
        };
        let mut baseline = prepare();
        let expected = dispatch_loop_table(&mut baseline.state).unwrap();
        let mut vm = prepare();
        let (actual, report) = observe(1, 7, || dispatch_loop_table(&mut vm.state)).unwrap();
        assert_eq!(actual.unwrap().to_bits(), expected.to_bits());
        assert_eq!(expected.as_f64(), 9.);
        assert_eq!(
            vm.state.global_instruction_count,
            baseline.state.global_instruction_count
        );
        assert_eq!(vm.state.global_instruction_count, 7);
        assert_eq!(report.physical_steps, if counted { 7 } else { 4 });
        assert_eq!(report.selected, report.physical_steps);
        assert_eq!(
            report
                .rows
                .iter()
                .map(|(_, row)| row.logical_steps)
                .sum::<u64>(),
            7
        );
        accounted(&report);
        let float = report
            .rows
            .iter()
            .find(|(site, _)| site.region == Some("float"));
        if counted {
            assert!(float.is_none());
            assert!(
                report
                    .rows
                    .iter()
                    .any(|(site, _)| site.route == "table_after_scalar")
            );
        } else {
            let (site, totals) = float.expect("selected the ordinary prepared float region");
            assert_eq!(site.route, "scalar");
            assert_eq!(totals.logical_steps, 4);
            assert_eq!(site.resume.unwrap().pc - site.start.pc, 16);
        }
    }
}

#[test]
fn dispatch_samples_keep_errors_distinct_from_interrupts_before_the_step() {
    let mut state = frame(&[I::Nop, I::RetV]);
    Arc::make_mut(&mut state.module).bytecode[1] = 0x82; // retired wire byte
    let (result, report) = observe(1, 0, || dispatch_loop_table(&mut state)).unwrap();
    assert!(matches!(
        result,
        Err(InterpreterError::InvalidOpcode {
            pc: 1,
            opcode: 0x82
        })
    ));
    accounted(&report);
    let (site, totals) = report
        .rows
        .iter()
        .find(|(site, _)| site.exit == "error")
        .unwrap();
    assert_eq!(site.start.pc, 1);
    assert_eq!(site.start.opcode, Some(0x82));
    assert!(site.resume.is_none());
    assert_eq!(totals.unknown_steps, 1);
    assert_eq!(report.last_fault, Some(("handler", Some(site.start))));

    for reason in ["fuel", "cancel", "deadline"] {
        let mut state = frame(&[I::RetV]);
        state.global_instruction_count = 255;
        match reason {
            "fuel" => state.config.max_instructions = 255,
            "cancel" => state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true))),
            _ => state.dispatch_deadline = Some(std::time::Instant::now()),
        }
        let (result, report) = observe(1, 0, || dispatch_loop_table(&mut state)).unwrap();
        assert!(matches!(
            result,
            Err(InterpreterError::InstructionLimitExceeded { count: 256, .. })
        ));
        assert_eq!(report.physical_steps, 0);
        assert_eq!(report.selected, 0);
        let (kind, point) = report.last_fault.unwrap();
        assert_eq!(kind, reason);
        assert_eq!(point.unwrap().pc, 0);
    }
}

#[test]
fn dispatch_samples_suspend_parent_even_at_zero_entry_depth() {
    let mut parent = frame(&[I::Nop]);
    let mut child = frame(&[I::RetV]);
    let (_, report) = observe(1, 6, || {
        // Simulate the body of a table handler entering a second task.
        let mut dispatch = Dispatch::enter(&parent);
        parent.global_instruction_count = 1;
        let mut ticket = dispatch.begin(&parent);
        region("parent");
        dispatch_loop_table(&mut child).unwrap();
        ticket.complete(&parent, "table", "continue");
    })
    .unwrap();
    accounted(&report);
    assert_eq!(report.images, 2);
    assert_eq!(report.physical_steps, 2);
    let (outer, totals) = report.rows.iter().find(|(s, _)| s.called_dispatch).unwrap();
    assert_eq!(outer.region, Some("parent"));
    assert_eq!(outer.start.image, 0);
    assert!(!outer.nested);
    assert_eq!(totals.unknown_steps, 1);
    let (inner, totals) = report.rows.iter().find(|(s, _)| s.nested).unwrap();
    assert_eq!(inner.start.image, 1);
    assert!(inner.region.is_none());
    assert_eq!(totals.logical_steps, 1);
}

#[test]
fn dispatch_samples_jitter_blocks_reject_reentry_and_bound_image_ids() {
    assert!(observe(0, 7, || panic!("invalid period")).is_err());
    let run = |seed| {
        let mut ops = List::from_elem(I::Nop, 63);
        ops.push(I::RetV);
        let mut state = frame(&ops);
        let (_, report) = observe(8, seed, || {
            assert!(observe(1, 0, || ()).is_err());
            dispatch_loop_table(&mut state).unwrap();
        })
        .unwrap();
        accounted(&report);
        assert_eq!(report.physical_steps, 64);
        assert_eq!(report.selected, 8);
        let pcs: List<_> = report.rows.iter().map(|(s, _)| s.start.pc).collect();
        for (index, pc) in pcs.iter().enumerate() {
            assert_eq!(*pc as usize / 8, index);
        }
        pcs
    };
    assert_eq!(run(1), run(1));
    assert_ne!(run(1), run(2));

    let (_, report) = observe(1, 3, || {
        for _ in 0..MAX_IMAGES + 1 {
            dispatch_loop_table(&mut frame(&[I::RetV])).unwrap();
        }
    })
    .unwrap();
    assert_eq!(report.images, MAX_IMAGES);
    assert_eq!(report.rows.len(), MAX_IMAGES);
    assert_eq!(report.overflow.samples, 1);
}
