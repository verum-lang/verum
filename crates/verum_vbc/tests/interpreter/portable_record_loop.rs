//! Exercise projected reads from verified bytecode, including a register that
//! denotes two different field owners in the same straight-line block.
use super::super::execute::run;
use super::Plan;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryFloatOp, CompareOp, Instruction as I, Reg, UnaryIntOp},
    interpreter::{
        InterpreterError, InterpreterState,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, alloc_list_from_values},
    },
    jit::verify::{VerifiedOsrLoop, verify_osr_loop_regions},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
    value::Value,
};
use std::sync::Arc;
use verum_common::List;

const ROW: TypeId = TypeId(TypeId::FIRST_USER);
const ROOT: Reg = Reg(0);
const INDEX: Reg = Reg(1);
const END: Reg = Reg(2);
const SUM: Reg = Reg(3);
const FIELD: Reg = Reg(4);
const ITEM: Reg = Reg(5);
const SLOTS: [Reg; 6] = [ROOT, INDEX, END, SUM, FIELD, ITEM];

fn body(end: i64) -> [I; 15] {
    let project = |field_idx| I::GetF {
        obj: ROOT,
        dst: FIELD,
        field_idx,
    };
    let read = || I::GetE {
        dst: ITEM,
        arr: FIELD,
        idx: INDEX,
    };
    let add = || I::BinaryF {
        op: BinaryFloatOp::Add,
        dst: SUM,
        a: SUM,
        b: ITEM,
    };
    [
        I::LoadI {
            dst: INDEX,
            value: 0,
        },
        I::LoadI {
            dst: END,
            value: end,
        },
        I::LoadF {
            dst: SUM,
            value: 0.0,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: END,
            offset: 11,
        },
        I::Nop,
        project(0),
        read(),
        add(),
        I::Nop,
        project(1),
        read(),
        add(),
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: INDEX,
            src: INDEX,
        },
        I::Jmp { offset: -10 },
        I::Ret { value: SUM },
    ]
}

fn verify(code: &[I]) -> (Arc<VbcModule>, List<VerifiedOsrLoop>) {
    verify_as(code, TypeId::FLOAT)
}

fn verify_as(code: &[I], result: TypeId) -> (Arc<VbcModule>, List<VerifiedOsrLoop>) {
    let mut m = VbcModule::new("samples".into());
    let mut row = TypeDescriptor {
        id: ROW,
        name: m.intern_string("Pair"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    for name in ["low", "high"] {
        let ty = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
            length: 2,
        };
        row.fields.push(FieldDescriptor {
            name: m.intern_string(name),
            type_ref: ty.clone(),
            declaration_type: Some(ty),
            ..Default::default()
        });
    }
    m.add_type(row);
    let mut f = FunctionDescriptor::new(m.intern_string("total"));
    f.id = FunctionId(0);
    f.register_count = SLOTS.len() as u16;
    let arg = TypeRef::reference(
        TypeRef::Concrete(ROW),
        Mutability::Immutable,
        CbgrTier::Tier0,
    );
    f.params.push(ParamDescriptor {
        name: m.intern_string("sample"),
        type_ref: arg.clone(),
        ..Default::default()
    });
    f.semantic_params = Some(List::from_iter([Some(arg)]));
    f.return_type = TypeRef::Concrete(result);
    f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    (Arc::new(m), loops)
}

pub(in super::super) fn record_region(end: i64) -> (Arc<VbcModule>, VerifiedOsrLoop) {
    let (m, mut regions) = verify(&body(end));
    assert_eq!(regions.len(), 1);
    (m, regions.pop().unwrap())
}

fn enter(end: i64) -> (InterpreterState, Plan, [Value; 2]) {
    let (m, region) = record_region(end);
    frame(m, &region, end)
}

fn frame(
    m: Arc<VbcModule>,
    region: &VerifiedOsrLoop,
    end: i64,
) -> (InterpreterState, Plan, [Value; 2]) {
    seeded_frame(m, region, end, &[])
}

fn seeded_frame(
    m: Arc<VbcModule>,
    region: &VerifiedOsrLoop,
    end: i64,
    seeds: &[(u16, u32)],
) -> (InterpreterState, Plan, [Value; 2]) {
    let plan = Plan::lower(&m, region.clone()).expect("verified record loop");
    let mut state = InterpreterState::new(m);
    state.config.cbgr_enabled = true;
    for &(slot, generation) in seeds {
        state.registers.seed_observer_generation(slot, generation);
    }
    let fields = [[1.25, 2.0], [8.0, -0.5]]
        .map(|values| alloc_list_from_values(&mut state, values.map(Value::from_f64)).unwrap());
    let row = state
        .heap
        .alloc_with_init(ROW, size_of::<[Value; 2]>(), |data| {
            for (slot, field) in data.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                slot.copy_from_slice(&field.to_bits().to_ne_bytes());
            }
        })
        .unwrap();
    // Keep the issuing slot in a live caller at a different register base.
    for _ in 0..2 {
        state
            .call_stack
            .push_frame(plan.function, plan.registers, 0, ROOT)
            .unwrap();
        state.registers.push_frame(plan.registers);
        state
            .call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
    }
    state.registers.prepare_entry();
    state.registers.set(0, ROOT, Value::from_ptr(row.as_ptr()));
    let generation = state.registers.get_generation(0);
    state.set_reg(ROOT, Value::cbgr_regref(0, generation, false));
    state.set_reg(INDEX, Value::from_i64(0));
    state.set_reg(END, Value::from_i64(end));
    state.set_reg(SUM, Value::from_f64(0.0));
    state.set_pc(plan.entry_pc);
    (state, plan, fields)
}

fn wire_step(state: &mut InterpreterState) {
    let pc = state.pc();
    let opcode = state.module.bytecode[pc as usize];
    state.set_pc(pc + 1);
    assert!(matches!(
        DISPATCH_TABLE[opcode as usize](state).unwrap(),
        DispatchResult::Continue
    ));
}

#[test]
fn projected_block_matches_each_wire_prefix_including_both_field_handles() {
    let (state, plan, fields) = enter(2);
    assert_projected_prefixes(state, plan, fields, 10.75);
}

#[test]
fn repeated_field_and_index_keep_all_wire_prefixes() {
    let mut code = body(2);
    code[9] = code[5].clone();
    let (module, regions) = verify(&code);
    let (state, plan, fields) = frame(module, &regions[0], 2);
    // One projection and read, two additions and the induction step.
    assert_eq!(plan.blocks.at(1).unwrap().actions.len(), 5);
    assert_projected_prefixes(state, plan, [fields[0]; 2], 6.5);
}

#[test]
fn changing_only_the_index_preserves_the_second_fault() {
    let mut code = body(2);
    code[9] = code[5].clone();
    code[8] = I::LoadI {
        dst: INDEX,
        value: 2,
    };
    let (module, regions) = verify(&code);
    let (mut state, plan, fields) = frame(module, &regions[0], 2);
    let p = run(&mut state, &plan, 100).unwrap();
    assert_eq!((p.steps, p.next_pc), (7, plan.resume[7]));
    assert_eq!(state.get_reg(FIELD).to_bits(), fields[0].to_bits());
    assert_eq!(state.get_reg(INDEX).try_as_i64(), Some(2));
    for reg in [ITEM, SUM] {
        assert_eq!(state.get_reg(reg).to_bits(), 1.25_f64.to_bits());
    }
}

fn assert_projected_prefixes(
    mut state: InterpreterState,
    plan: Plan,
    fields: [Value; 2],
    expected: f64,
) {
    // Guard, one block covering both projections, backedge, synthetic exit.
    let lap = plan.steps.len() - 1;
    assert_eq!(plan.blocks.at(1).unwrap().len, lap - 2);
    let exit = plan.resume[lap];
    let initial = SLOTS.map(|r| state.get_reg(r));
    let generations = |s: &InterpreterState| {
        SLOTS.map(|r| {
            s.registers
                .get_generation_epoch(s.reg_base() + u32::from(r.0))
        })
    };
    let before = generations(&state);
    // Reuse the heap so published handles can be compared bit for bit.
    let reset = |s: &mut InterpreterState| {
        s.set_pc(plan.entry_pc);
        for (r, word) in SLOTS.into_iter().zip(initial) {
            s.set_reg(r, word);
        }
    };
    let full = 2 * lap + 1;
    for budget in 0..=full + 1 {
        reset(&mut state);
        let actual = run(&mut state, &plan, budget).map(|p| (p.steps, p.next_pc));
        let words = SLOTS.map(|r| state.get_reg(r).to_bits());
        assert_eq!(state.pc(), plan.entry_pc);
        assert_eq!(generations(&state), before);
        reset(&mut state);
        let mut n = 0;
        while n < budget && state.pc() != exit {
            wire_step(&mut state);
            n += 1;
        }
        assert_eq!(n, budget.min(full));
        assert_eq!(
            actual,
            (n != 0).then_some((n, state.pc())),
            "budget {budget}"
        );
        assert_eq!(
            words,
            SLOTS.map(|r| state.get_reg(r).to_bits()),
            "budget {budget}"
        );
        if budget == 3 || budget == 7 {
            let field = if budget == 3 { fields[0] } else { fields[1] };
            assert_eq!(words[FIELD.0 as usize], field.to_bits());
        }
    }
    assert_eq!(state.get_reg(SUM).to_bits(), expected.to_bits());
}

fn sqrt_loop() -> [I; 15] {
    let mut code = body(2);
    code[4] = I::Mov {
        dst: ITEM,
        src: SUM,
    };
    let mut operands = Default::default();
    crate::encoding::encode_reg(SUM, &mut operands);
    crate::encoding::encode_reg(ITEM, &mut operands);
    code[5] = I::MathExtended {
        sub_op: crate::instruction::MathSubOpcode::SqrtF64 as u8,
        operands,
    };
    code[6] = I::DropTyped {
        src: ITEM,
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    code[7] = I::Nop;
    code
}

#[test]
fn sqrt_requires_the_exact_envelope_and_float_source() {
    use crate::instruction::MathSubOpcode;
    let code = sqrt_loop();
    let (m, mut regions) = verify(&code);
    assert_eq!(regions.len(), 1);
    assert!(Plan::lower(&m, regions.pop().unwrap()).is_some());
    let dst = SUM.0 as u8;
    let src = ITEM.0 as u8;
    let sqrt = MathSubOpcode::SqrtF64 as u8;
    for (sub_op, payload) in [
        (MathSubOpcode::AbsF64 as u8, vec![dst, src]),
        (MathSubOpcode::SqrtF32 as u8, vec![dst, src]),
        (0xff, vec![dst, src]),
        (sqrt, vec![dst]),
        (sqrt, vec![dst, 0x80]),
        (sqrt, vec![dst, src, 0]),
        (sqrt, vec![dst, 0x80, src]),
        (sqrt, vec![0x81, dst, src]),
        (sqrt, vec![dst, SLOTS.len() as u8]),
        (sqrt, vec![dst, INDEX.0 as u8]),
        (sqrt, vec![ROOT.0 as u8, src]),
    ] {
        let mut variant = code.clone();
        variant[5] = I::MathExtended {
            sub_op,
            operands: payload,
        };
        let (image, candidates) = verify(&variant);
        assert!(
            candidates
                .into_iter()
                .all(|v| Plan::lower(&image, v).is_none()),
            "{:?}",
            variant[5]
        );
    }
}

#[test]
fn sqrt_matches_the_wire_on_both_sides_of_a_fuel_stop_and_retirement() {
    let (module, regions) = verify(&sqrt_loop());
    for x in [-0.0, 0.0, 2.0, f64::INFINITY] {
        for budget in 1..=5 {
            let (mut fast, plan, _) = frame(module.clone(), &regions[0], 2);
            let (mut wire, _, _) = frame(module.clone(), &regions[0], 2);
            fast.set_reg(SUM, Value::from_f64(x));
            wire.set_reg(SUM, Value::from_f64(x));
            let progress = run(&mut fast, &plan, budget).unwrap();
            for _ in 0..budget {
                wire_step(&mut wire);
            }
            assert_eq!((progress.steps, progress.next_pc), (budget, wire.pc()));
            for reg in [SUM, INDEX, END, ITEM] {
                let read = |state: &InterpreterState| {
                    (
                        state.get_reg(reg).to_bits(),
                        state
                            .registers
                            .get_generation_epoch(state.reg_base() + u32::from(reg.0)),
                    )
                };
                assert_eq!(
                    read(&fast),
                    read(&wire),
                    "input {x}, fuel {budget}, {reg:?}"
                );
            }
            if x == 0.0 {
                assert_eq!(fast.get_reg(SUM).to_bits(), x.to_bits());
            }
        }
    }
}

#[test]
fn invalid_sqrt_stops_before_the_coercion_and_resumes_at_the_math_opcode() {
    let (module, regions) = verify(&sqrt_loop());
    // A signalling NaN is a raw floating word. A boxed quiet NaN and
    // non-floating values must decline at entry before touching any slot.
    for input in [
        Value::from_f64(-1.0),
        Value::from_f64(f64::from_bits(0x7ff0_0000_0000_0001)),
    ] {
        let (mut state, plan, _) = frame(module.clone(), &regions[0], 2);
        state.set_reg(SUM, input);
        let progress = run(&mut state, &plan, 100).unwrap();
        assert_eq!((progress.steps, progress.next_pc), (2, plan.resume[2]));
        assert_eq!(state.get_reg(ITEM).to_bits(), input.to_bits());
        assert_eq!(state.get_reg(SUM).to_bits(), input.to_bits());
        state.set_pc(progress.next_pc);
        wire_step(&mut state);
        assert!(state.get_reg(SUM).try_as_f64().unwrap().is_nan());
        assert_eq!(state.pc(), plan.resume[3]);
    }
    for input in [
        Value::from_f64(f64::from_bits(0x7ff8_0000_0000_0001)),
        Value::from_bool(false),
    ] {
        let (mut state, plan, _) = frame(module.clone(), &regions[0], 2);
        state.set_reg(SUM, input);
        let before = SLOTS.map(|r| state.get_reg(r).to_bits());
        assert!(run(&mut state, &plan, 100).is_none());
        assert_eq!(SLOTS.map(|r| state.get_reg(r).to_bits()), before);
    }
}

#[test]
fn a_short_numeric_path_does_not_hide_a_projected_sqrt_on_the_other_arm() {
    use crate::interpreter::dispatch_table::handlers::scalar_run;
    let mut code = body(2);
    code[3] = I::CmpI {
        op: CompareOp::Lt,
        dst: FIELD,
        a: INDEX,
        b: END,
    };
    code[4] = I::JmpNot {
        cond: FIELD,
        offset: 10,
    };
    code[5] = I::LoadI {
        dst: ITEM,
        value: 1,
    };
    code[6] = I::CmpI {
        op: CompareOp::Lt,
        dst: FIELD,
        a: INDEX,
        b: ITEM,
    };
    code[7] = I::JmpIf {
        cond: FIELD,
        offset: 5,
    };
    code[8] = I::GetF {
        obj: ROOT,
        dst: FIELD,
        field_idx: 0,
    };
    code[9] = I::GetE {
        dst: ITEM,
        arr: FIELD,
        idx: INDEX,
    };
    code[10] = I::MathExtended {
        sub_op: crate::instruction::MathSubOpcode::SqrtF64 as u8,
        operands: vec![ITEM.0 as u8, ITEM.0 as u8],
    };
    let (module, regions) = verify(&code);
    assert_eq!(regions.len(), 1);
    let (mut state, plan, _) = frame(module.clone(), &regions[0], 2);
    state.transient.admit(&module, 1);
    assert!(!state.transient.enter(0, &module));
    state.config.count_instructions = false;
    // The closing jump is already charged. The numeric plan executes just
    // the first iteration, then the full graph must handle the other arm.
    let jump = plan.resume[plan.steps.len() - 2];
    state.set_pc(jump);
    state.global_instruction_count = 1;
    assert!(scalar_run::run(&mut state, &module.bytecode, jump as usize));
    assert_eq!(
        (state.pc(), state.global_instruction_count),
        (plan.entry_pc, 8)
    );
    assert_eq!(state.get_reg(INDEX).try_as_i64(), Some(1));
    assert!(
        state
            .transient
            .portable
            .plans
            .contains_key(&(plan.function, plan.entry_pc))
    );
    state.global_instruction_count += 1;
    assert!(super::super::run(
        &mut state,
        plan.function,
        &module.bytecode,
        plan.entry_pc
    ));
    assert_eq!(
        (state.pc(), state.global_instruction_count),
        (regions[0].exit_pcs[0], 21)
    );
    assert_eq!(state.get_reg(SUM).to_bits(), 2.0_f64.sqrt().to_bits());
    state.transient.leave(false);
}

#[test]
fn failed_projected_index_keeps_the_new_handle_and_previous_scalar() {
    let (mut state, plan, fields) = enter(3);
    let progress = run(&mut state, &plan, 100).unwrap();
    let lap = plan.steps.len() - 1;
    assert_eq!(
        (progress.steps, progress.next_pc),
        (2 * lap + 3, plan.resume[3])
    );
    assert_eq!(state.get_reg(INDEX).try_as_i64(), Some(2));
    assert_eq!(state.get_reg(FIELD).to_bits(), fields[0].to_bits());
    assert_eq!(state.get_reg(ITEM).to_bits(), (-0.5_f64).to_bits());
    assert_eq!(state.get_reg(SUM).to_bits(), 10.75_f64.to_bits());
    state.set_pc(progress.next_pc);
    let opcode = state.module.bytecode[state.pc() as usize];
    state.set_pc(state.pc() + 1);
    assert!(matches!(
        DISPATCH_TABLE[opcode as usize](&mut state),
        Err(InterpreterError::IndexOutOfBounds {
            index: 2,
            length: 2
        })
    ));
}

#[test]
fn sqrt_poll_stops_on_the_first_unpaid_opcode_on_either_side_of_the_root() {
    use crate::interpreter::dispatch_table::{BudgetStop, POLL_MASK, charge_step};
    use std::sync::atomic::AtomicBool;

    let (module, regions) = verify(&sqrt_loop());
    for done in [2usize, 3] {
        let (mut state, plan, _) = frame(module.clone(), &regions[0], 2);
        state.transient.admit(&module, 1);
        assert!(!state.transient.enter(0, &module));
        state.config.count_instructions = false;
        state.config.max_instructions = 0;
        state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
        state.set_reg(SUM, Value::from_f64(9.0));
        super::super::discover(&mut state, plan.function);
        // The header has been paid. Put the next poll on SqrtF64 or on
        // its successor, the typed retirement of its original input.
        state.global_instruction_count = POLL_MASK + 1 - done as u64;
        assert!(super::super::run(
            &mut state,
            plan.function,
            &module.bytecode,
            plan.entry_pc
        ));
        assert_eq!(
            (state.pc(), state.global_instruction_count),
            (plan.resume[done], POLL_MASK)
        );
        assert!(matches!(
            charge_step(&mut state, 0, None),
            Some(BudgetStop::Cancel)
        ));
        assert_eq!(state.pc(), plan.resume[done]);
        assert_eq!(
            state.get_reg(SUM).to_bits(),
            if done == 2 { 9.0_f64 } else { 3.0_f64 }.to_bits()
        );
        assert_eq!(state.get_reg(ITEM).to_bits(), 9.0_f64.to_bits());
        state.transient.leave(false);
    }
}

#[test]
fn stale_receiver_declines_before_publication() {
    let (mut state, plan, _) = enter(2);
    let before = SLOTS.map(|r| state.get_reg(r).to_bits());
    state.registers.bump_generation(0);
    assert!(run(&mut state, &plan, 100).is_none());
    assert_eq!(SLOTS.map(|r| state.get_reg(r).to_bits()), before);
}

#[test]
fn sqrt_preserves_the_charged_backedge_and_does_not_count_a_rejected_root() {
    let (module, regions) = verify(&sqrt_loop());
    let (mut state, plan, _) = frame(module.clone(), &regions[0], 2);
    let id = plan.function;
    let header = plan.entry_pc;
    let bytes = module.bytecode.as_slice();
    let lap = (plan.steps.len() - 1) as u64;
    state.transient.admit(&module, 1);
    assert!(!state.transient.enter(0, &module));
    state.config.count_instructions = false;
    state.config.max_instructions = lap;
    state.global_instruction_count = 1;
    state.set_reg(SUM, Value::from_f64(9.0));
    super::super::discover(&mut state, id);
    let enter = |s: &mut InterpreterState, body: &[u8]| super::super::run(s, id, body, header);

    #[cfg(feature = "heap_census")]
    let counts = |s: &InterpreterState| {
        let report = s.heap.census();
        assert_eq!(report.iteration_losses, 0);
        [
            "portable_visits",
            "portable_steps",
            "portable_branch",
            "portable_arithmetic",
            "portable_drop",
        ]
        .map(|reason| {
            report
                .iteration_probes
                .iter()
                .filter(|(p, _)| {
                    p.caller == id && p.header == header && p.target == id && p.reason == reason
                })
                .map(|(_, n)| *n)
                .sum::<u64>()
        })
    };

    let before = SLOTS.map(|r| state.get_reg(r).to_bits());
    assert!(!enter(&mut state, &bytes.to_owned()));
    state.config.trace_enabled = true;
    assert!(!enter(&mut state, bytes));
    state.config.trace_enabled = false;
    state.grad_recording = true;
    assert!(!enter(&mut state, bytes));
    state.grad_recording = false;
    assert_eq!(SLOTS.map(|r| state.get_reg(r).to_bits()), before);
    assert_eq!((state.pc(), state.global_instruction_count), (header, 1));
    #[cfg(feature = "heap_census")]
    assert_eq!(counts(&state), [0; 5]);

    // Pay through the closing Jump, leaving the next guard uncharged.
    assert!(enter(&mut state, bytes));
    assert_eq!((state.pc(), state.global_instruction_count), (header, lap));
    assert_eq!(state.get_reg(INDEX).try_as_i64(), Some(1));
    assert_eq!(state.get_reg(SUM).to_bits(), 11.0_f64.to_bits());
    #[cfg(feature = "heap_census")]
    assert_eq!(counts(&state), [1, lap, 2, 3, 1]); // sqrt, add, increment

    // Next guard and move commit. The root and the retirement stay pending.
    state.config.max_instructions = 0;
    state.global_instruction_count += 1;
    state.set_reg(SUM, Value::from_f64(-1.0));
    assert!(enter(&mut state, bytes));
    assert_eq!(
        (state.pc(), state.global_instruction_count),
        (plan.resume[2], lap + 2)
    );
    assert_eq!(state.get_reg(ITEM).to_bits(), (-1.0_f64).to_bits());
    #[cfg(feature = "heap_census")]
    assert_eq!(counts(&state), [2, lap + 2, 3, 3, 1]);
    state.transient.leave(false);
}

#[test]
fn a_branch_cannot_supply_a_stale_or_different_field() {
    let (m, good) = record_region(2);
    assert!(Plan::lower(&m, good).is_some());
    for from in [4, 8] {
        // Bypass either projection. The same register can hold the result
        // from the preceding lap or from the other field on this lap.
        let mut code = body(2);
        code[from] = I::JmpCmp {
            op: CompareOp::Eq,
            a: INDEX,
            b: INDEX,
            offset: 2,
        };
        let (m, regions) = verify(&code);
        assert!(regions.into_iter().all(|r| Plan::lower(&m, r).is_none()));
    }
}

#[test]
fn committed_indexed_jump_discovers_the_portable_loop_even_after_a_failed_read() {
    use crate::interpreter::dispatch_table::handlers::scalar_run;

    // Advance the index before the projections. The remainder is a mixed
    // indexed region ending in an unconditional jump to the guard.
    let mut code = body(1);
    code.swap(4, 12);
    for i in [8, 12] {
        code[i] = I::Mov { dst: SUM, src: SUM };
    }
    let (module, regions) = verify(&code);
    assert_eq!(regions.len(), 1);
    let (mut state, plan, _) = frame(module.clone(), &regions[0], 1);
    state.transient.admit(&module, 1);
    assert!(!state.transient.enter(0, &module));
    state.config.count_instructions = false;
    state.global_instruction_count = 1;
    let site = plan.resume[2];
    state.set_pc(site);
    state.set_reg(INDEX, Value::from_i64(2));
    assert!(!scalar_run::run(
        &mut state,
        &module.bytecode,
        site as usize
    ));
    assert!(
        !state
            .transient
            .portable
            .may_enter(plan.function, plan.entry_pc)
    );
    assert_eq!((state.pc(), state.global_instruction_count), (site, 1));

    state.set_reg(INDEX, Value::from_i64(1));
    assert!(scalar_run::run(&mut state, &module.bytecode, site as usize));
    assert_eq!(
        (state.pc(), state.global_instruction_count),
        (plan.entry_pc, 9)
    );
    assert_eq!(state.get_reg(SUM).to_bits(), 1.5_f64.to_bits());
    assert!(
        state
            .transient
            .portable
            .may_enter(plan.function, plan.entry_pc)
    );
    // A filter hit alone is not evidence of a usable cached plan.
    state.global_instruction_count += 1;
    assert!(super::super::run(
        &mut state,
        plan.function,
        &module.bytecode,
        plan.entry_pc
    ));
    assert_eq!(
        (state.pc(), state.global_instruction_count),
        (regions[0].exit_pcs[0], 10)
    );
    state.transient.leave(false);
}

// The gap after the interior Ret is present in the image. Neither it nor
// the ordinary dispatcher return is an executable portable operation.
fn side_loop(op: CompareOp) -> [I; 19] {
    let drop_float = |src| I::DropTyped {
        src,
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    let [a, b, c, ..] = body(1);
    [
        a,
        b,
        c,
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: END,
            offset: 14,
        },
        I::UnaryF {
            op: crate::instruction::UnaryFloatOp::Abs,
            dst: ITEM,
            src: SUM,
        },
        I::LoadF {
            dst: FIELD,
            value: -0.0,
        },
        I::CmpF {
            op,
            dst: SUM,
            a: ITEM,
            b: FIELD,
        },
        drop_float(ITEM),
        drop_float(FIELD),
        I::JmpNot {
            cond: SUM,
            offset: 5,
        },
        I::LoadFalse { dst: SUM },
        I::Ret { value: SUM },
        I::LoadUnit { dst: FIELD },
        I::Jmp { offset: 1 },
        I::LoadF {
            dst: SUM,
            value: 0.0,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: INDEX,
            src: INDEX,
        },
        I::Jmp { offset: -13 },
        I::LoadTrue { dst: SUM },
        I::Ret { value: SUM },
    ]
}

fn side_graph(code: &[I]) -> (Arc<VbcModule>, List<VerifiedOsrLoop>) {
    let (module, native) = verify_as(code, TypeId::BOOL);
    // Native OSR can now reach the early return through a cold side exit.
    // Only the dispatcher may execute the return and pop the frame.
    for region in &native {
        for op in &region.region.instructions {
            if matches!(op.instr, I::Ret { .. } | I::RetV) {
                assert!(op.deopt_to_tier0, "native return at {}", op.pc);
            }
        }
    }
    let loops = crate::jit::verify::verify_portable_loop_regions(
        &module,
        FunctionId(0),
        &module.typed_facts,
    );
    (module, loops)
}

#[test]
fn interior_returns_and_both_retirements_match_each_wire_prefix() {
    use CompareOp::*;
    for op in [Eq, Ne, Lt, Le, Gt, Ge] {
        let (module, regions) = side_graph(&side_loop(op));
        assert_eq!(regions.len(), 1);
        let region = &regions[0];
        assert_eq!(region.region.instructions.len(), 13); // 14 minus the gap plus one exit
        let early = region.region.instructions[8].pc;
        let exit = region.exit_pcs[0];
        for x in [-0.0, f64::NEG_INFINITY] {
            let (mut wire, _, _) = frame(module.clone(), region, 1);
            wire.set_reg(SUM, Value::from_f64(x));
            let mut done = 0;
            for budget in 0..=12 {
                if wire.pc() != early && wire.pc() != exit && done < budget {
                    wire_step(&mut wire);
                    done += 1;
                }
                let (mut fast, plan, _) = frame(module.clone(), region, 1);
                assert_eq!(plan.blocks.at(1).unwrap().len, 5);
                fast.set_reg(SUM, Value::from_f64(x));
                let actual = run(&mut fast, &plan, budget).map(|p| (p.steps, p.next_pc));
                assert_eq!(
                    actual,
                    (done > 0).then_some((done, wire.pc())),
                    "{op:?} {x} {budget}"
                );
                for reg in [INDEX, END, SUM, FIELD, ITEM] {
                    let read = |s: &InterpreterState| {
                        (
                            s.get_reg(reg).to_bits(),
                            s.registers
                                .get_generation_epoch(s.reg_base() + u32::from(reg.0)),
                        )
                    };
                    assert_eq!(read(&fast), read(&wire), "{op:?} {x} {budget} {reg:?}");
                }
                if budget == 2 {
                    assert_eq!(fast.get_reg(ITEM).to_bits(), x.abs().to_bits());
                }
            }
            assert!(matches!(done, 8 | 11));
            assert_eq!(wire.pc(), if done == 8 { early } else { exit });
        }
    }
}

#[test]
fn raw_nan_faults_at_abs_or_comparison_before_either_retirement() {
    for failed in [1usize, 3] {
        let mut code = side_loop(CompareOp::Gt);
        if failed == 3 {
            code[4] = I::Mov {
                dst: ITEM,
                src: SUM,
            };
        }
        let (module, regions) = side_graph(&code);
        let (mut fast, plan, _) = frame(module.clone(), &regions[0], 1);
        let input = Value::from_f64(f64::from_bits(0xfff0_0000_0000_0042));
        fast.set_reg(SUM, input);
        let epoch = |s: &InterpreterState| {
            [ITEM, FIELD].map(|r| {
                s.registers
                    .get_generation_epoch(s.reg_base() + u32::from(r.0))
            })
        };
        let before = epoch(&fast);
        let p = run(&mut fast, &plan, 100).unwrap();
        assert_eq!((p.steps, p.next_pc), (failed, plan.resume[failed]));
        assert_eq!(fast.get_reg(SUM).to_bits(), input.to_bits());
        assert_eq!(epoch(&fast), before);
        if failed == 3 {
            assert_eq!(fast.get_reg(ITEM).to_bits(), input.to_bits());
        }
        for bad in [Value::from_i64(0), Value::from_f64(f64::NAN)] {
            let (mut state, _, _) = frame(module.clone(), &regions[0], 1);
            state.set_reg(SUM, bad);
            let initial = SLOTS.map(|r| state.get_reg(r).to_bits());
            assert!(run(&mut state, &plan, 100).is_none());
            assert_eq!(SLOTS.map(|r| state.get_reg(r).to_bits()), initial);
        }
    }
}

#[test]
fn interior_return_requires_an_exact_scalar_wire_exit_and_closed_flow() {
    let code = side_loop(CompareOp::Gt);
    for (i, op) in [
        (
            4,
            I::UnaryF {
                op: crate::instruction::UnaryFloatOp::Abs,
                dst: ITEM,
                src: INDEX,
            },
        ),
        (
            6,
            I::CmpF {
                op: CompareOp::Gt,
                dst: SUM,
                a: INDEX,
                b: FIELD,
            },
        ),
        (10, I::LoadI { dst: SUM, value: 0 }),
        (11, I::Ret { value: FIELD }),
        (11, I::RetV),
        (
            12,
            I::RefLocal {
                dst: FIELD,
                src: SUM,
            },
        ),
        // This explicit edge from outside the loop enters the apparent gap.
        (2, I::Jmp { offset: 10 }),
    ] {
        let mut raw = code.clone();
        raw[i] = op;
        let (m, regions) = side_graph(&raw);
        assert!(
            regions.into_iter().all(|r| Plan::lower(&m, r).is_none()),
            "{:?}",
            raw[i]
        );
    }

    let (m, regions) = side_graph(&code);
    let r = &regions[0];
    assert!(Plan::lower(&m, r.clone()).is_some());
    for variant in 0..5 {
        let mut forged = r.clone();
        let exit = &mut forged.region.instructions[8];
        match variant {
            0 => exit.next_pc += 1,
            1 => exit.deopt_to_tier0 = false,
            2 => exit.instr = I::Nop,
            3 => exit.branch_target = Some((0, r.entry_pc, true)),
            _ => {
                exit.instr = I::Ret { value: ITEM };
                exit.in_slot_kinds[usize::from(ITEM.0)] = crate::jit::verify::ScalarSlotKind::Bool;
            }
        }
        assert!(Plan::lower(&m, forged).is_none());
    }
}

#[test]
fn portable_takes_over_only_after_both_native_routes_decline() {
    use super::super::{discover, run as enter_portable};
    use crate::jit::JitCache;

    // An unused borrowed text argument excludes whole-function JIT. Its
    // slot is overwritten by the index initializer before loop entry.
    // The unreachable jump after the terminal Ret targets the interior
    // UnaryF. Native OSR rejects a second entry. The portable verifier
    // can prove the gap unreachable and discard it first.
    let mut code = List::from_iter(side_loop(CompareOp::Gt));
    code.push(I::Jmp { offset: -15 });
    let module = || {
        let mut m = Arc::into_inner(verify_as(&code, TypeId::BOOL).0).unwrap();
        let ty = TypeRef::reference(
            TypeRef::Concrete(TypeId::TEXT),
            Mutability::Immutable,
            CbgrTier::Tier0,
        );
        let name = m.intern_string("label");
        let f = &mut m.functions[0];
        f.params.push(ParamDescriptor {
            name,
            type_ref: ty.clone(),
            ..Default::default()
        });
        f.semantic_params.as_mut().unwrap().push(Some(ty));
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        Arc::new(m)
    };
    let m = module();
    assert!(verify_osr_loop_regions(&m, FunctionId(0), &m.typed_facts).is_empty());
    let regions = crate::jit::verify::verify_portable_loop_regions(
        &m,
        FunctionId(0),
        &m.typed_facts,
    );
    assert_eq!(regions.len(), 1);
    let (mut s, p, _) = frame(m.clone(), &regions[0], 1);
    s.set_reg(SUM, Value::from_f64(-1.0));
    s.transient.admit(&m, 1);
    assert!(!s.transient.enter(0, &m));
    s.config.count_instructions = false;
    s.config.max_instructions = 7;
    s.global_instruction_count = 1;

    let id = p.function;
    let pc = p.entry_pc;
    let mut cache = JitCache::new(&m, 1);
    assert!(!cache.declined_function(&m, id));
    assert!(cache.get_or_compile(&m, id).is_none());
    assert!(!cache.declined_function(&m, id));
    assert!(cache.may_have_osr_at(&m, id, pc));
    assert!(cache.get_or_compile_osr_loop(&m, id, pc).is_none());
    assert!(cache.declined_function(&m, id));
    assert!(!cache.declined_function(&m, FunctionId(1)));
    let other = module();
    assert!(!cache.declined_function(&other, id));

    s.config.jit_policy = crate::jit::JitPolicy::AllowNative;
    s.baseline_jit = Some(Box::new(cache));
    discover(&mut s, id);
    let declined = s.baseline_jit.replace(Box::new(JitCache::new(&m, 1)));
    assert!(!enter_portable(&mut s, id, &m.bytecode, pc));
    assert_eq!((s.pc(), s.global_instruction_count), (pc, 1));
    // Same function, PC and bytes, both routes rejected, different Arc.
    // Check the actual warmed entry, not only the cache predicate.
    let mut foreign = JitCache::new(&other, 1);
    assert!(foreign.get_or_compile(&other, id).is_none());
    assert!(foreign.get_or_compile_osr_loop(&other, id, pc).is_none());
    assert!(foreign.declined_function(&other, id));
    s.baseline_jit = Some(Box::new(foreign));
    assert!(!enter_portable(&mut s, id, &m.bytecode, pc));
    assert_eq!((s.pc(), s.global_instruction_count), (pc, 1));
    s.baseline_jit = declined;
    assert!(enter_portable(&mut s, id, &m.bytecode, pc));
    assert_eq!((s.pc(), s.global_instruction_count), (p.resume[7], 7));
    s.transient.leave(false);
}

#[test]
fn dispatcher_charges_the_return_only_after_the_branch_and_final_load() {
    use crate::interpreter::dispatch_table::{BudgetStop, charge_step};
    let (m, regions) = side_graph(&side_loop(CompareOp::Gt));
    for max in [7u64, 8, 9] {
        let (mut s, p, _) = frame(m.clone(), &regions[0], 1);
        s.set_reg(SUM, Value::from_f64(-1.0));
        s.transient.admit(&m, 1);
        assert!(!s.transient.enter(0, &m));
        s.config.count_instructions = false;
        s.config.max_instructions = max;
        s.global_instruction_count = 1;
        super::super::discover(&mut s, p.function);
        assert!(super::super::run(
            &mut s,
            p.function,
            &m.bytecode,
            p.entry_pc
        ));
        let paid = max.min(8);
        assert_eq!(
            (s.pc(), s.global_instruction_count),
            (p.resume[paid as usize], paid)
        );
        assert_eq!(
            s.get_reg(SUM).to_bits(),
            Value::from_bool(max == 7).to_bits()
        );
        assert_eq!(
            matches!(charge_step(&mut s, max, None), Some(BudgetStop::Fuel)),
            max <= 8
        );
        assert_eq!(s.pc(), p.resume[paid as usize]);
        s.transient.leave(false);
    }
}

#[test]
fn independent_projected_arms_resume_at_their_own_return_or_loop_exit() {
    for (limits, steps, stop) in [
        ([1.0, 10.0], 10, 0),
        ([2.0, 7.0], 18, 1),
        ([2.0, 9.0], 20, 2),
    ] {
        let template = side_loop(CompareOp::Gt);
        let mut code: List<I> = template[..3].iter().cloned().collect();
        code.push(I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: END,
            offset: 27,
        });
        for (field, threshold) in limits.into_iter().enumerate() {
            code.push(I::GetF {
                dst: FIELD,
                obj: ROOT,
                field_idx: field as u32,
            });
            code.push(I::GetE {
                dst: SUM,
                arr: FIELD,
                idx: INDEX,
            });
            code.push(template[4].clone());
            code.push(I::LoadF {
                dst: FIELD,
                value: threshold,
            });
            code.extend(template[6..14].iter().cloned());
        }
        code.push(template[15].clone());
        code.push(I::Jmp { offset: -26 });
        code.extend(template[17..].iter().cloned());
        let (m, regions) = side_graph(&code);
        let region = &regions[0];
        let mut stops: List<u32> = region
            .region
            .instructions
            .iter()
            .filter(|i| matches!(i.instr, I::Ret { .. }))
            .map(|i| i.pc)
            .collect();
        assert_eq!(stops.len(), 2);
        stops.push(region.exit_pcs[0]);
        let (mut fast, plan, _) = frame(m.clone(), region, 1);
        let (mut wire, _, _) = frame(m.clone(), region, 1);
        for _ in 0..steps {
            wire_step(&mut wire);
        }
        assert_eq!(wire.pc(), stops[stop]);
        let progress = run(&mut fast, &plan, 100).unwrap();
        assert_eq!((progress.steps, progress.next_pc), (steps, wire.pc()));
        for reg in [INDEX, SUM, ITEM, FIELD] {
            let read = |s: &InterpreterState| {
                (
                    s.get_reg(reg).to_bits(),
                    s.registers
                        .get_generation_epoch(s.reg_base() + u32::from(reg.0)),
                )
            };
            assert_eq!(read(&fast), read(&wire));
        }
    }
}

// A hidden edge may land between the return and the ordinary join. Also
// refuse a dead return arm skipped by an unconditional jump.
#[test]
fn return_gaps_require_explicit_control_and_reachable_exits() {
    for (i, replacement) in [
        (2, I::TryBegin { handler_offset: 10 }),
        (
            2,
            I::Switch {
                value: INDEX,
                default_offset: 1,
                cases: vec![(0, 10)],
            },
        ),
        (9, I::Jmp { offset: 5 }),
        (12, I::Throw { error: SUM }),
    ] {
        let mut code = side_loop(CompareOp::Gt);
        code[i] = replacement;
        assert!(side_graph(&code).1.is_empty(), "{:?}", code[i]);
    }
    let mut code = side_loop(CompareOp::Gt);
    // The ordinary branch now reaches LoadUnit and Jump in the former
    // gap. Both instructions must survive with their actual PC and cost.
    code[9] = I::JmpNot {
        cond: SUM,
        offset: 3,
    };
    let (m, loops) = side_graph(&code);
    let r = &loops[0];
    assert_eq!(r.region.instructions.len(), 15);
    for limit in [7, 8, 9, 14] {
        let (mut s, p, _) = frame(m.clone(), r, 1);
        let (mut wire, _, _) = frame(m.clone(), r, 1);
        let n = limit.min(13);
        for _ in 0..n {
            wire_step(&mut wire);
        }
        let done = run(&mut s, &p, limit).unwrap();
        assert_eq!((done.steps, done.next_pc), (n, wire.pc()));
        assert_eq!(s.get_reg(FIELD).to_bits(), wire.get_reg(FIELD).to_bits());
    }
}

#[test]
fn portable_return_gap_checks_dead_edges_before_renumbering_live_ones() {
    let mut code = side_loop(CompareOp::Gt);
    let (module, loops) = side_graph(&code);
    assert_eq!(loops.len(), 1);
    let mut cursor = 0;
    let pcs = code.each_ref().map(|_| {
        let pc = cursor as u32;
        crate::bytecode::decode_instruction(&module.bytecode, &mut cursor).unwrap();
        pc
    });
    // The Ret at 11 drops slots 12 and 13. Both the branch across
    // this gap and the backedge after it keep their original wire PCs.
    let ops = &loops[0].region.instructions;
    assert_eq!(ops[6].branch_target, Some((9, pcs[14], false)));
    assert_eq!(ops[11].branch_target, Some((0, pcs[3], true)));
    assert_eq!(ops[0].branch_target, Some((12, pcs[17], false)));

    // The end sentinel is a relocation boundary but has no instruction.
    // Even a discarded jump must be checked before trimming the graph.
    code[13] = I::Jmp { offset: 6 };
    assert!(side_graph(&code).1.is_empty());
}

#[test]
fn exits_cannot_smuggle_other_operations_or_inconsistent_metadata() {
    let (m, regions) = side_graph(&side_loop(CompareOp::Gt));
    let region = &regions[0];
    let last = region.region.instructions.len() - 1;
    for at in [8, last] {
        let mut bad = region.clone();
        bad.region.instructions[at].const_bits = Some(1);
        assert!(Plan::lower(&m, bad).is_none());
        let mut bad = region.clone();
        let pc = bad.region.instructions[at].pc;
        bad.region.pc_to_index.remove(&pc);
        assert!(Plan::lower(&m, bad).is_none());
    }
    let mut bad = region.clone();
    bad.region.instructions[last].instr = I::LoadTrue { dst: SUM };
    assert!(Plan::lower(&m, bad).is_none());
}

#[test]
fn cached_side_exit_never_consumes_a_pending_exception_or_the_next_poll() {
    use crate::interpreter::{
        dispatch_table::{BudgetStop, POLL_MASK, charge_step},
        state::PendingException,
    };
    use std::sync::atomic::AtomicBool;
    let (m, regions) = side_graph(&side_loop(CompareOp::Gt));
    for cancel in [false, true] {
        for done in [4usize, 5, 7, 8] {
            let (mut s, p, _) = frame(m.clone(), &regions[0], 1);
            s.set_reg(SUM, Value::from_f64(-1.0));
            s.transient.admit(&m, 1);
            assert!(!s.transient.enter(0, &m));
            s.config.count_instructions = false;
            s.config.max_instructions = 0;
            super::super::discover(&mut s, p.function);
            let end = if cancel {
                s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
                POLL_MASK
            } else {
                u64::MAX
            };
            let start = end - (done as u64 - 1);
            s.global_instruction_count = start;
            let enter = |s: &mut InterpreterState| {
                super::super::run(s, p.function, &m.bytecode, p.entry_pc)
            };
            let before = SLOTS.map(|r| s.get_reg(r).to_bits());
            s.current_exception = Some(PendingException::Thrown(Value::unit()));
            assert!(!enter(&mut s));
            assert!(
                matches!(s.current_exception.take(),Some(PendingException::Thrown(v)) if v.is_unit())
            );
            assert_eq!((s.pc(), s.global_instruction_count), (p.entry_pc, start));
            assert_eq!(before, SLOTS.map(|r| s.get_reg(r).to_bits()));
            assert!(enter(&mut s));
            assert_eq!((s.pc(), s.global_instruction_count), (p.resume[done], end));
            assert!(matches!(
                (cancel, charge_step(&mut s, 0, None)),
                (true, Some(BudgetStop::Cancel)) | (false, Some(BudgetStop::Fuel))
            ));
            assert_eq!(s.pc(), p.resume[done]);
            s.transient.leave(false);
        }
    }
}

#[test]
fn root_on_the_other_arm_is_not_executed_or_charged() {
    let mut code: List<I> = side_loop(CompareOp::Gt).into_iter().collect();
    code[3] = I::JmpCmp {
        op: CompareOp::Ge,
        a: INDEX,
        b: END,
        offset: 15,
    };
    code[14] = I::LoadF {
        dst: SUM,
        value: 9.0,
    };
    code.insert(
        15,
        I::MathExtended {
            sub_op: crate::instruction::MathSubOpcode::SqrtF64 as u8,
            operands: vec![SUM.0 as u8, SUM.0 as u8],
        },
    );
    code[17] = I::Jmp { offset: -14 };
    let (m, regions) = side_graph(&code);
    for (x, budget, paid, pc, want) in [
        (-1.0, 100, 8, 8, Value::from_bool(false)),
        (-0.0, 8, 8, 10, Value::from_f64(9.0)),
        (-0.0, 9, 9, 11, Value::from_f64(3.0)),
    ] {
        let (mut s, p, _) = frame(m.clone(), &regions[0], 1);
        s.set_reg(SUM, Value::from_f64(x));
        let progress = run(&mut s, &p, budget).unwrap();
        assert_eq!((progress.steps, progress.next_pc), (paid, p.resume[pc]));
        assert_eq!(s.get_reg(SUM).to_bits(), want.to_bits());
        #[cfg(feature = "heap_census")]
        {
            progress.record(&mut s.heap, p.function, p.entry_pc);
            let total: u64 = s
                .heap
                .census()
                .iteration_probes
                .iter()
                .filter(|(p, _)| p.reason == "portable_arithmetic")
                .map(|(_, n)| *n)
                .sum();
            assert_eq!(total, if paid == 9 { 2 } else { 1 });
        }
    }
}

#[test]
fn quiet_unboxed_nan_in_the_second_operand_stops_before_comparison() {
    let mut code = side_loop(CompareOp::Ne);
    let bits = 0xfffb_0000_0000_0012;
    let x = Value::try_from_f64_bits(bits).unwrap();
    assert!(x.is_float() && x.as_f64().is_nan());
    code[5] = I::LoadF {
        dst: FIELD,
        value: f64::from_bits(bits),
    };
    let (m, regions) = side_graph(&code);
    let (mut s, p, _) = frame(m, &regions[0], 1);
    s.set_reg(SUM, Value::from_f64(-0.0));
    let progress = run(&mut s, &p, 100).unwrap();
    assert_eq!((progress.steps, progress.next_pc), (3, p.resume[3]));
    assert_eq!(s.get_reg(FIELD).to_bits(), bits);
    assert_eq!(s.get_reg(SUM).to_bits(), (-0.0_f64).to_bits());
    assert_eq!(s.get_reg(ITEM).to_bits(), 0.0_f64.to_bits());
    s.set_pc(progress.next_pc);
    wire_step(&mut s);
    assert_eq!(s.get_reg(SUM).to_bits(), Value::from_bool(true).to_bits());
}

#[test]
fn a_failed_retirement_restores_the_exact_prefix_including_generations() {
    use crate::interpreter::registers::{GEN_MAX, GEN_NO_CHECK};
    let (m, regions) = side_graph(&side_loop(CompareOp::Gt));
    let first = SLOTS.len() as u16;
    for (work, reg, generation, paid) in [
        (0, ITEM, 8, 4usize),
        (1, ITEM, GEN_MAX, 4),
        (1, FIELD, GEN_MAX, 5),
        (1, ITEM, GEN_NO_CHECK - 1, 8),
        (
            1,
            ITEM,
            (1 << crate::value::CBGR_REGREF_GEN_BITS) + GEN_NO_CHECK - 1,
            8,
        ),
    ] {
        let prepare = || {
            let (mut s, p, _) = seeded_frame(
                m.clone(),
                &regions[0],
                1,
                &[(first + reg.0, generation - 1)],
            );
            assert_eq!(
                s.registers.get_generation(u32::from(first + reg.0)),
                generation
            );
            s.config.typed_copy_limits.max_work = work;
            s.set_reg(SUM, Value::from_f64(-1.0));
            (s, p)
        };
        let (mut fast, plan) = prepare();
        let (mut wire, _) = prepare();
        let p = run(&mut fast, &plan, 100).unwrap();
        for _ in 0..paid {
            wire_step(&mut wire);
        }
        assert_eq!((p.steps, p.next_pc), (paid, wire.pc()));
        for r in [SUM, FIELD, ITEM] {
            let read = |s: &InterpreterState| {
                (
                    s.get_reg(r).to_bits(),
                    s.registers
                        .get_generation_epoch(s.reg_base() + u32::from(r.0)),
                )
            };
            assert_eq!(read(&fast), read(&wire));
        }
        assert_eq!(fast.registers.global_epoch(), wire.registers.global_epoch());
        if paid == 8 {
            assert_eq!(
                fast.registers.get_generation(u32::from(first + reg.0)),
                generation + 2
            );
        }
    }
}

#[test]
fn projected_side_exit_rechecks_full_cbgr_identity_before_starting() {
    use crate::interpreter::registers::GEN_MAX;
    let mut code: List<I> = side_loop(CompareOp::Gt).into_iter().collect();
    code[3] = I::JmpCmp {
        op: CompareOp::Ge,
        a: INDEX,
        b: END,
        offset: 16,
    };
    code.insert(
        4,
        I::GetF {
            dst: FIELD,
            obj: ROOT,
            field_idx: 0,
        },
    );
    code.insert(
        5,
        I::GetE {
            dst: SUM,
            arr: FIELD,
            idx: INDEX,
        },
    );
    code[18] = I::Jmp { offset: -15 };
    let (m, regions) = side_graph(&code);
    let entry = &regions[0];
    let (mut good, plan, _) = frame(m.clone(), entry, 1);
    let p = run(&mut good, &plan, 100).unwrap();
    assert_eq!((p.steps, p.next_pc), (10, plan.resume[10]));
    for seed in [1, (1 << crate::value::CBGR_REGREF_GEN_BITS) + 1, GEN_MAX] {
        let (mut state, _, _) = seeded_frame(m.clone(), entry, 1, &[(0, seed)]);
        if seed == 1 {
            state.registers.bump_generation(0);
        }
        let before = SLOTS.map(|r| state.get_reg(r).to_bits());
        assert!(run(&mut state, &plan, 100).is_none());
        assert_eq!(SLOTS.map(|r| state.get_reg(r).to_bits()), before);
        assert_eq!(state.pc(), plan.entry_pc);
    }
}

// Compare one immutable graph under linked execution, one-step replay and
// the ordinary handlers. Aliasing the result with its left operand exercises
// read-before-write. The projected handle and index share slots with later scalars.
#[test]
fn linked_and_scalar_actions_match_the_wire_at_each_exit() {
    use crate::instruction::BinaryIntOp;
    use crate::interpreter::registers::GEN_MAX;
    for (rhs, end, near_wrap, cap) in [
        (0.5, 1, None, 15),
        (-0.5, 1, None, 18),
        (0.5, 2, None, 5),
        (f64::from_bits(0x7ff0_0000_0000_0001), 1, None, 7),
        (0.5, 1, Some(ITEM), 11),
        (0.5, 1, Some(FIELD), 12),
    ] {
        let template = side_loop(CompareOp::Gt);
        let mut code: List<I> = template[..3].iter().cloned().collect();
        code[1] = I::LoadI {
            dst: END,
            value: end,
        };
        code.extend([
            I::JmpCmp {
                op: CompareOp::Ge,
                a: INDEX,
                b: END,
                offset: 21,
            },
            I::Mov {
                dst: ITEM,
                src: END,
            },
            I::BinaryI {
                op: BinaryIntOp::Sub,
                dst: FIELD,
                a: ITEM,
                b: INDEX,
            },
            I::CmpI {
                op: CompareOp::Gt,
                dst: SUM,
                a: FIELD,
                b: INDEX,
            },
            I::GetF {
                dst: ITEM,
                obj: ROOT,
                field_idx: 1,
            },
            I::GetE {
                dst: SUM,
                arr: ITEM,
                idx: FIELD,
            },
            I::LoadF {
                dst: FIELD,
                value: rhs,
            },
            I::BinaryF {
                op: BinaryFloatOp::Sub,
                dst: SUM,
                a: SUM,
                b: FIELD,
            },
        ]);
        code.extend(template[4..].iter().cloned());
        code[23] = I::Jmp { offset: -20 };
        let (module, regions) = side_graph(&code);
        let seed = near_wrap.map(|slot| (SLOTS.len() as u16 + slot.0, GEN_MAX - 1));
        let prepare = || seeded_frame(module.clone(), &regions[0], end, seed.as_slice());
        let (mut wire, _, wire_fields) = prepare();
        let snapshot = |state: &InterpreterState, fields: [Value; 2]| {
            SLOTS.map(|slot| {
                let word = state.get_reg(slot).to_bits();
                // Handles are meaningful only in their own allocation domain.
                let field = fields.iter().position(|v| v.to_bits() == word);
                let stamp = state
                    .registers
                    .get_generation_epoch(state.reg_base() + u32::from(slot.0));
                (field, if field.is_none() { word } else { 0 }, stamp)
            })
        };
        // Include a full piece even when its first guard will fail.
        for limit in 0..=19 {
            if limit > 0 && limit <= cap {
                wire_step(&mut wire);
            }
            let n = limit.min(cap);
            let expected = snapshot(&wire, wire_fields);
            for linked in [true, false] {
                let (mut s, mut p, fields) = prepare();
                assert_eq!(p.blocks.at(1).unwrap().len, 12);
                if !linked {
                    p.blocks = Default::default();
                }
                let progress = run(&mut s, &p, limit).map(|r| (r.steps, r.next_pc));
                assert_eq!(
                    progress,
                    (n != 0).then_some((n, wire.pc())),
                    "limit {limit} cap {cap} linked {linked}"
                );
                assert_eq!(
                    snapshot(&s, fields),
                    expected,
                    "limit {limit} cap {cap} linked {linked}"
                );
            }
        }
    }
}
