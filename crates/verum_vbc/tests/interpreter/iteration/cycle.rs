//! A real bound method, committed return, two indexed reads and a floating
//! backedge. Force side exits before and after the producer's store.
use super::*;
use crate::{
    instruction::{BinaryFloatOp, RegRange},
    interpreter::dispatch_table::{dispatch_loop_table, handlers::extended},
    module::ParamDescriptor,
    types::{
        FieldDescriptor, ProtocolId, ProtocolImpl, TypeDescriptor, TypeKind, VariantDescriptor,
    },
};
use std::sync::atomic::AtomicBool;
use verum_common::List;

#[path = "direct_calls.rs"]
mod direct_calls;
#[path = "graph.rs"]
mod graph;
#[path = "method_projection.rs"]
mod method_projection;
#[path = "stores.rs"]
mod stores;
#[path = "terminal.rs"]
pub(in super::super) mod terminal;

const CELL: TypeId = TypeId(TypeId::FIRST_USER + 1);
const STEP: TypeId = TypeId(TypeId::FIRST_USER + 2);
pub(in super::super) const ROUND: u64 = 28;

#[derive(Clone, Copy, Debug)]
pub(in super::super) enum Loop {
    Stable,
    ShortList,
    Rebind,
    Borrowed,
    BorrowedShort,
    BorrowedRebind,
    BorrowedAlias,
}

fn configure(m: &mut VbcModule, mode: Loop, tailor: impl FnOnce(&mut [I])) {
    let varying_index = matches!(mode, Loop::ShortList | Loop::BorrowedShort);
    let ty = TypeRef::Concrete(CELL);
    let mut cell = TypeDescriptor {
        id: CELL,
        name: m.intern_string("Cell"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    for name in ["at", "stop"] {
        cell.fields.push(FieldDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::INT),
            declaration_type: Some(TypeRef::Concrete(TypeId::INT)),
            ..Default::default()
        });
    }
    let alias = matches!(mode, Loop::BorrowedAlias);
    if alias {
        cell.fields.push(FieldDescriptor {
            name: m.intern_string("weight"),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
            declaration_type: Some(TypeRef::Concrete(TypeId::FLOAT)),
            ..Default::default()
        });
    }
    cell.protocols.push(ProtocolImpl {
        protocol: ProtocolId(STEP.0),
        methods: vec![ID.0],
        source_implementation: None,
        application: None,
        associated_types: Default::default(),
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    });
    m.types.push(cell);
    let mut protocol = TypeDescriptor {
        id: STEP,
        name: m.intern_string("Step"),
        kind: TypeKind::Protocol,
        ..Default::default()
    };
    protocol.variants.push(VariantDescriptor {
        name: m.intern_string("advance"),
        ..Default::default()
    });
    m.types.push(protocol);
    m.header.type_table_count = 3;
    let name = m.intern_string("self");
    let receiver = if matches!(
        mode,
        Loop::Borrowed | Loop::BorrowedShort | Loop::BorrowedRebind | Loop::BorrowedAlias
    ) {
        use crate::types::{CbgrTier, Mutability};
        TypeRef::reference(ty.clone(), Mutability::Mutable, CbgrTier::Tier0)
    } else {
        ty.clone()
    };
    let method = m.intern_string("Cell.advance");
    let producer = &mut m.functions[ID.0 as usize];
    producer.name = method;
    producer.has_source_body = true;
    producer.parent_type = Some(CELL);
    producer.params.push(ParamDescriptor {
        name,
        type_ref: receiver.clone(),
        ..Default::default()
    });
    producer.semantic_params = Some([Some(receiver)].into_iter().collect());
    producer.semantic_return = Some(producer.return_type.clone());
    let op = |dst, a, b| I::BinaryF {
        op: BinaryFloatOp::Add,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    };
    let mut ops = [
        I::BindMethodReceiver { type_ref: ty },
        I::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: m.intern_string("dyn:returning.Step.advance").0,
            args: RegRange::default(),
        },
        I::IsVar {
            dst: Reg(2),
            value: Reg(1),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(2),
            offset: 12,
        },
        I::GetVariantData {
            dst: Reg(2),
            variant: Reg(1),
            field: 0,
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(2),
        },
        I::LoadI {
            dst: Reg(4),
            value: if alias { 2 } else { 1 },
        },
        I::BinaryI {
            op: if varying_index {
                BinaryIntOp::Mul
            } else {
                BinaryIntOp::Sub
            },
            dst: Reg(3),
            a: Reg(1),
            b: if varying_index { Reg(4) } else { Reg(1) },
        },
        I::GetE {
            dst: Reg(2),
            arr: Reg(5),
            idx: Reg(3),
        },
        I::GetE {
            dst: Reg(4),
            arr: Reg(5),
            idx: Reg(4),
        },
        // With shared storage keep r2 (the indexed counter read) live.
        op(3, if alias { 4 } else { 2 }, 4),
        if alias { op(3, 3, 4) } else { op(2, 3, 2) },
        op(4, if alias { 3 } else { 2 }, 4),
        op(
            if matches!(mode, Loop::Rebind | Loop::BorrowedRebind) {
                0
            } else {
                3
            },
            3,
            4,
        ),
        I::Jmp { offset: -14 },
        I::GetF {
            dst: Reg(2),
            obj: Reg(0),
            field_idx: 0,
        },
        I::Ret { value: Reg(2) },
    ];
    tailor(&mut ops);
    let caller = &mut m.functions[CALLER.0 as usize];
    m.bytecode.truncate(caller.bytecode_offset as usize);
    encode_instructions_with_fixup(&ops, &mut m.bytecode);
    caller.bytecode_length = m.bytecode.len() as u32 - caller.bytecode_offset;
}

fn allocate(s: &mut InterpreterState, ty: TypeId, values: &[Value]) -> Value {
    let object = s
        .heap
        .alloc_with_init(ty, size_of_val(values), |bytes| {
            for (dest, src) in bytes.chunks_exact_mut(size_of::<Value>()).zip(values) {
                dest.copy_from_slice(&src.bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(object.as_ptr())
}

pub(in super::super) fn fixture(end: i64, mode: Loop) -> Interpreter {
    fixture_with(end, mode, |_| {})
}

fn fixture_with(end: i64, mode: Loop, amend: impl FnOnce(&mut VbcModule)) -> Interpreter {
    let mut vm = configured_return(Reg(4), Some(&[]), |m| {
        configure(m, mode, |_| {});
        amend(m);
    });
    let s = &mut vm.state;
    if matches!(mode, Loop::BorrowedAlias) {
        // Both objects below have three fields. Keep the two-word page
        // normally supplied by the fixture's separate List backing: a
        // transient Element requires an existing vacancy of that class.
        let _seed = allocate(s, TypeId(42_317), &[Value::unit(), Value::unit()]);
        // One managed allocation, visible both as a record and as the
        // backing of a List. Each GetE(0) must see this turn's SetF.
        let cursor = allocate(
            s,
            CELL,
            &[
                Value::from_i64(0),
                Value::from_i64(end),
                Value::from_f64(2.0),
            ],
        );
        let three = Value::from_i64(3);
        let list = allocate(s, TypeId::LIST, &[three, three, cursor]);
        s.set_reg(Reg(0), cursor);
        s.set_reg(Reg(5), list);
        return vm;
    }
    let cursor = allocate(s, CELL, &[Value::from_i64(0), Value::from_i64(end)]);
    let data = allocate(
        s,
        TypeId(42_317),
        &[Value::from_f64(1.0), Value::from_f64(2.0)],
    );
    let two = Value::from_i64(2);
    let list = allocate(s, TypeId::LIST, &[two, two, data]);
    s.set_reg(Reg(0), cursor);
    s.set_reg(Reg(5), list);
    vm
}

/// Same bound method, projection, backedge and instruction count. The
/// product feeds the first read. Only the last read depends on the payload.
pub(in super::super) fn invariant_fixture(factor: i64) -> Interpreter {
    let mut vm = configured_return(Reg(4), Some(&[]), |m| {
        configure(m, Loop::Borrowed, |ops| {
            ops[6] = I::LoadI {
                dst: Reg(4),
                value: 2,
            };
            ops[7] = I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(4),
                a: Reg(3),
                b: Reg(4),
            };
            ops[8] = I::GetE {
                dst: Reg(2),
                arr: Reg(5),
                idx: Reg(4),
            };
            ops[9] = I::GetE {
                dst: Reg(4),
                arr: Reg(5),
                idx: Reg(1),
            };
            // Keep r3 invariant. Each step reads the last versions of
            // r2 and r4. After four sums r4 is 3 * first + 5 * last.
            for (i, op) in ops[10..14].iter_mut().enumerate() {
                *op = I::BinaryF {
                    op: BinaryFloatOp::Add,
                    dst: Reg(if i % 2 == 0 { 2 } else { 4 }),
                    a: Reg(2),
                    b: Reg(4),
                };
            }
        });
    });
    let s = &mut vm.state;
    let cursor = allocate(s, CELL, &[Value::from_i64(0), Value::from_i64(98)]);
    let data = allocate(
        s,
        TypeId(42_317),
        &[1., 2., 3., 4., 5., 6.].map(Value::from_f64),
    );
    let six = Value::from_i64(6);
    let list = allocate(s, TypeId::LIST, &[six, six, data]);
    s.set_reg(Reg(0), cursor);
    s.set_reg(Reg(3), Value::from_i64(factor));
    s.set_reg(Reg(5), list);
    vm
}

/// r3 carries the accumulator across the backedge. The prefix and the
/// continuation write only r4 and r3, disjoint from the transfer (r1, r2),
/// the receiver (r0) and the list (r5).
pub(in super::super) fn accumulator_fixture() -> Interpreter {
    let mut vm = configured_return(Reg(4), Some(&[]), |m| {
        configure(m, Loop::Borrowed, |ops| {
            // LoadI 1, AddI, GetE(2), GetE(payload). A failing second read
            // must not expose the partially evaluated first read in r4.
            ops[7] = I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(4),
                a: Reg(4),
                b: Reg(4),
            };
            for (op, idx) in ops[8..10].iter_mut().zip([4, 1]) {
                *op = I::GetE {
                    dst: Reg(4),
                    arr: Reg(5),
                    idx: Reg(idx),
                };
            }
            // Starting with a = r3, x = r4, retain 2a+x and 5a+3x.
            let sums = [(4, 3, 4), (3, 4, 3), (4, 4, 3), (4, 4, 3)];
            for (op, (dst, a, b)) in ops[10..14].iter_mut().zip(sums) {
                *op = I::BinaryF {
                    op: BinaryFloatOp::Add,
                    dst: Reg(dst),
                    a: Reg(a),
                    b: Reg(b),
                };
            }
        });
    });
    let s = &mut vm.state;
    let cursor = allocate(s, CELL, &[Value::from_i64(0), Value::from_i64(98)]);
    let data = allocate(
        s,
        TypeId(42_317),
        &[1., 2., 3., 4., 5., 6.].map(Value::from_f64),
    );
    let six = Value::from_i64(6);
    let list = allocate(s, TypeId::LIST, &[six, six, data]);
    s.set_reg(Reg(0), cursor);
    s.set_reg(Reg(3), Value::from_f64(0.5));
    s.set_reg(Reg(5), list);
    vm
}

pub(in super::super) fn enter_cycle(s: &mut InterpreterState) {
    let depth = s.call_stack.depth();
    s.global_instruction_count += 1;
    s.set_pc(1);
    assert!(matches!(
        extended::handle_extended(s),
        Ok(DispatchResult::Continue)
    ));
    assert_eq!(s.call_stack.depth(), depth + 1);
    s.global_instruction_count += 1;
    validate_frame_parameter_convention(s).unwrap();
    assert!(matches!(
        run(s, ID),
        Some((_, _, Ok(DispatchResult::Continue)))
    ));
}

#[cfg(feature = "heap_census")]
#[test]
fn backedge_probes_separate_a_fresh_frame_from_a_displaced_consumer() {
    // Two genuine callers of the same mutable producer. The second caller
    // has the same binding PC as the first, but an independent frame.
    const OTHER: FunctionId = FunctionId(2);
    let mut vm = fixture_with(98, Loop::Borrowed, |m| {
        let mut other = m.functions[CALLER.0 as usize].clone();
        let start = other.bytecode_offset as usize;
        other.id = OTHER;
        other.name = m.intern_string("other_consumer");
        other.bytecode_offset = m.bytecode.len() as u32;
        m.bytecode.extend_from_within(start..);
        assert_eq!(m.add_function(other), OTHER);
        m.header.function_table_count = 3;
    });
    let s = &mut vm.state;
    let cursor = s.get_reg(Reg(0));
    let list = s.get_reg(Reg(5));
    let run = |s: &mut InterpreterState| {
        s.config.max_instructions = s.global_instruction_count + 2 * ROUND;
        enter_cycle(s);
        assert_eq!(s.global_instruction_count, s.config.max_instructions);
        assert_eq!(s.pc(), 0);
    };
    for _ in 0..2 {
        run(s);
        let base = s.call_stack.push_frame(OTHER, SLOTS, 0, Reg(0)).unwrap();
        assert_eq!(s.registers.push_frame(SLOTS), base);
        validate_frame_parameter_convention(s).unwrap();
        s.set_reg(Reg(0), cursor);
        s.set_reg(Reg(5), list);
        run(s);
        s.call_stack.pop_frame().unwrap();
        s.registers.pop_frame(base);
    }
    // The first visit to each caller was a prefix miss. On the second
    // visit the original caller still has its mark and the new frame does not.
    let report = s.heap.census();
    assert!(report.complete);
    assert_eq!(report.iteration_batches, 4);
    let mut lookups = 0u64;
    for (key, n) in &report.iteration_probes {
        if key.reason.starts_with("lookup_") {
            assert_eq!((key.target, key.header, *n), (ID, 0, 1));
            match key.caller {
                CALLER => assert_eq!(key.reason, "lookup_conflict_marked"),
                OTHER => assert_eq!(key.reason, "lookup_conflict_unmarked"),
                _ => panic!("unexpected caller"),
            }
            lookups += *n;
        }
    }
    assert_eq!(lookups, 2);
    assert_eq!(s.global_instruction_count, 8 * ROUND);
    let record = super::super::memory_collections::direct_record(s, cursor).unwrap();
    assert_eq!(record.field(0).unwrap().try_as_i64(), Some(16));
}

#[test]
fn one_entry_commits_three_complete_turns_and_stops_before_poll() {
    let mut vm = fixture(98, Loop::Stable);
    let s = &mut vm.state;
    s.global_instruction_count = 255 - ROUND * 3;
    enter_cycle(s);
    assert_eq!(s.global_instruction_count, 255);
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.pc(), 0);
    assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(9.0).bits());
    let cursor = s.get_reg(Reg(0));
    assert_eq!(
        super::super::memory_collections::direct_record(s, cursor)
            .unwrap()
            .field(0)
            .unwrap()
            .try_as_i64(),
        Some(6)
    );
}

#[test]
fn receiver_rebound_on_backedge_enters_once_leaving_first_getf_pending() {
    let mut vm = fixture(98, Loop::Rebind);
    let s = &mut vm.state;
    let cursor = s.get_reg(Reg(0));
    enter_cycle(s);
    assert_eq!(s.call_stack.depth(), 2);
    assert_eq!(s.call_stack.current().unwrap().function, ID);
    assert_eq!(s.pc(), 0);
    assert_eq!(s.get_reg(Reg(0)).bits(), Value::from_f64(9.0).bits());
    assert_eq!(s.global_instruction_count, ROUND + 1);
    assert_eq!(
        super::super::memory_collections::direct_record(s, cursor)
            .unwrap()
            .field(0)
            .unwrap()
            .try_as_i64(),
        Some(2)
    );
    s.transient.leave(false);
    s.config.max_instructions = ROUND + 1;
    assert!(dispatch_loop_table(s).is_err());
    assert_eq!(s.global_instruction_count, ROUND + 2);
    assert_eq!(s.pc(), 0);
}

fn compare(end: i64, mode: Loop, limit: u64, offset: u64) {
    compare_from(end, mode, limit, offset, false)
}

fn compare_from(end: i64, mode: Loop, limit: u64, offset: u64, warm: bool) {
    let poll = if warm { 512 } else { 256 };
    let execute = |count| {
        let mut vm = fixture(end, mode);
        let s = &mut vm.state;
        if warm {
            // Give both executions the same populated image and slot history.
            // Enable the physical reference mode only after the first series.
            s.config.max_instructions = 4 * ROUND;
            enter_cycle(s);
            assert_eq!(s.global_instruction_count, 4 * ROUND);
            assert_eq!((s.call_stack.depth(), s.pc()), (1, 0));
        }
        s.transient.leave(false);
        s.config.count_instructions = count;
        s.config.max_instructions = limit;
        if offset != 0 {
            s.global_instruction_count = poll - offset;
            s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
        }
        let cursor = s.get_reg(Reg(0));
        let result = dispatch_loop_table(s)
            .map(|v| v.try_as_i64())
            .map_err(|e| format!("{e:?}"));
        let at = super::super::memory_collections::direct_record(s, cursor)
            .unwrap()
            .field(0)
            .unwrap()
            .try_as_i64();
        let stack = s
            .call_stack
            .iter()
            .map(|f| (f.function, f.pc))
            .collect::<List<_>>();
        (
            result,
            at,
            stack,
            s.global_instruction_count,
            s.heap.next_generation(),
            s.heap.stats().total_allocs,
            s.heap.stats().total_frees,
        )
    };
    let expected = execute(true);
    if offset != 0 {
        assert!(expected.0.is_err());
        assert_eq!(expected.3, poll);
    }
    if limit == 0 && offset == 0 {
        if matches!(mode, Loop::ShortList | Loop::BorrowedShort) {
            assert!(expected.0.is_err());
            assert_eq!(expected.1, Some(4));
        } else {
            assert_eq!(expected.0, Ok(Some(end)));
        }
    }
    assert_eq!(
        execute(false),
        expected,
        "end={end} mode={mode:?} limit={limit} offset={offset} warm={warm}"
    );
}

#[test]
fn warm_bind_stops_at_each_cancellation_offset_with_exact_resume_state() {
    for offset in 1..=256 {
        compare_from(98, Loop::Borrowed, 0, offset, true);
    }
}

#[test]
fn borrowed_cycle_preserves_fuel_polls_and_faults_after_store() {
    for end in [0, 2, 14, 98] {
        compare(end, Loop::Borrowed, 0, 0);
    }
    compare(98, Loop::BorrowedShort, 0, 0);
    for offset in 1..=256 {
        compare(98, Loop::Borrowed, 0, offset);
        compare(98, Loop::Borrowed, offset, 0);
        // Past the first poll the same caller can enter a warmed cycle.
        compare(98, Loop::Borrowed, 256 + offset, 0);
    }
}

#[test]
fn committed_cursor_and_exact_resume_across_fuel_cancel_empty_and_late_read_fault() {
    for end in [0, 2, 14, 98] {
        compare(end, Loop::Stable, 0, 0);
    }
    compare(98, Loop::ShortList, 0, 0);
    for offset in 1..=256 {
        compare(98, Loop::Stable, 0, offset);
        compare(14, Loop::Stable, offset, 0);
    }
}

#[test]
fn physical_backedge_rechecks_its_prefix_before_an_independently_guarded_suffix() {
    use std::time::Instant;
    // The second Bind and producer fit before the poll. Its indexed
    // arithmetic and jump are guarded by their own publication checks.
    for mode in [
        "open", "short", "cancel", "gc", "unarmed", "expired", "prefix",
    ] {
        let mut vm = fixture(98, Loop::Stable);
        let s = &mut vm.state;
        let left = if mode == "prefix" {
            1 + super::super::EXTRA
        } else {
            ROUND - 6
        };
        let start = 255 - ROUND - left;
        s.global_instruction_count = start;
        s.config.timeout_ms = 0;
        s.config.max_instructions = start + 2 * ROUND;
        match mode {
            "short" => s.config.max_instructions -= 1,
            "cancel" => s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false))),
            "gc" => s.set_safepoint_gc_threshold(usize::MAX),
            "unarmed" => s.config.timeout_ms = 30_000,
            "expired" => s.dispatch_deadline = Some(Instant::now()),
            _ => {}
        }
        enter_cycle(s);
        let turns = if mode == "open" { 2 } else { 1 };
        assert_eq!(s.global_instruction_count, start + turns * ROUND, "{mode}");
        assert_eq!((s.pc(), s.call_stack.depth()), (0, 1), "{mode}");
        let counter = s.get_reg(Reg(0));
        let record = super::super::memory_collections::direct_record(s, counter).unwrap();
        assert_eq!(
            record.field(0).unwrap().try_as_i64(),
            Some((turns * 2) as i64),
            "{mode}"
        );
        assert_eq!(
            s.get_reg(Reg(3)).bits(),
            Value::from_f64(9.0).bits(),
            "{mode}"
        );
    }
}
