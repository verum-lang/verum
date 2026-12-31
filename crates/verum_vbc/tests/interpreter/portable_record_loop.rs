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
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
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
    let plan = Plan::lower(&m, region).expect("verified record loop");
    let mut state = InterpreterState::new(m);
    state.config.cbgr_enabled = true;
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
fn stale_receiver_declines_before_publication() {
    let (mut state, plan, _) = enter(2);
    let before = SLOTS.map(|r| state.get_reg(r).to_bits());
    state.registers.bump_generation(0);
    assert!(run(&mut state, &plan, 100).is_none());
    assert_eq!(SLOTS.map(|r| state.get_reg(r).to_bits()), before);
}

#[test]
fn a_branch_cannot_supply_a_stale_or_different_field() {
    let (m, good) = record_region(2);
    assert!(Plan::lower(&m, &good).is_some());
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
        assert!(regions.iter().all(|r| Plan::lower(&m, r).is_none()));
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
