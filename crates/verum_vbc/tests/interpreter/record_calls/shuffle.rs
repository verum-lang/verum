//! Two independent producers. The receiver is copied directly into the
//! first parameter. A shared reference to the other record is staged once.
use super::*;

const OTHER: Reg = Reg(6);
const STAGED: Reg = Reg(9);
const FIRST: Reg = Reg(11);
const SECOND: Reg = Reg(12);

fn operands() -> [I; 16] {
    let [produce, bind, ..] = caller();
    let drop = |src| I::DropTyped {
        src,
        type_ref: TypeRef::Concrete(OWNER),
    };
    [
        produce,
        bind,
        I::Call {
            dst: Reg(5),
            func_id: PRODUCER.0,
            args: RegRange::default(),
        },
        I::Mov {
            src: Reg(5),
            dst: OTHER,
        },
        I::Nop,
        I::Ref {
            src: OTHER,
            dst: Reg(7),
        },
        I::Mov {
            src: Reg(0),
            dst: Reg(8),
        },
        I::Mov {
            src: Reg(7),
            dst: STAGED,
        },
        I::Mov {
            src: Reg(8),
            dst: Reg(10),
        },
        I::Mov {
            src: BINDING,
            dst: FIRST,
        },
        I::Mov {
            src: STAGED,
            dst: SECOND,
        },
        I::Mov {
            src: Reg(10),
            dst: Reg(13),
        },
        I::Call {
            dst: RESULT,
            func_id: READER.0,
            args: RegRange::new(FIRST, 3),
        },
        drop(OTHER),
        drop(BINDING),
        I::Ret { value: RESULT },
    ]
}

fn image(ops: &[I], returned: Reg) -> VbcModule {
    let mut m = fixture(ops, shared(), Reg(3));
    m.functions[0].register_count = 14;
    let right = m.intern_string("right");
    let flag = m.intern_string("condition");
    let f = &mut m.functions[READER.0 as usize];
    f.params.push(ParamDescriptor {
        name: right,
        type_ref: shared(),
        ..Default::default()
    });
    f.params.push(ParamDescriptor {
        name: flag,
        type_ref: TypeRef::Concrete(TypeId::BOOL),
        ..Default::default()
    });
    f.register_count = 7;
    m.bytecode.truncate(f.bytecode_offset as usize);
    f.bytecode_length = encode_instructions_with_fixup(
        &[
            I::LoadI {
                dst: Reg(3),
                value: 0,
            },
            I::GetF {
                obj: Reg(0),
                field_idx: 0,
                dst: Reg(4),
            },
            I::GetE {
                arr: Reg(4),
                idx: Reg(3),
                dst: Reg(5),
            },
            I::GetF {
                obj: Reg(1),
                field_idx: 0,
                dst: Reg(4),
            },
            I::GetE {
                arr: Reg(4),
                idx: Reg(3),
                dst: Reg(6),
            },
            I::BinaryF {
                op: BinaryFloatOp::Add,
                a: Reg(5),
                b: Reg(6),
                dst: Reg(6),
            },
            I::Ret { value: returned },
        ],
        &mut m.bytecode,
    ) as u32;
    m.finalize_header();
    m
}

fn other_plan(m: &VbcModule) -> Maybe<RecordPlan> {
    let mut resume = 0;
    for _ in 0..3 {
        decode_instruction(&m.bytecode, &mut resume).unwrap();
    }
    RecordPlan::prove(m, PRODUCER, CALLER, resume as u32, Reg(5), OWNER)
}

#[test]
fn independent_record_loans_retire_only_after_the_shared_call() {
    let mut vm = machine(image(&operands(), Reg(6)));
    assert_eq!(prove(&vm.state.module).unwrap().binding, BINDING);
    assert_eq!(other_plan(&vm.state.module).unwrap().binding, OTHER);
    let baseline = (vm.state.heap.object_count(), vm.state.heap.allocated());
    for flag in [false, true, false] {
        let before = vm.state.heap.stats().clone();
        let value = vm
            .execute_function_with_args(CALLER, &[Value::from_bool(flag)])
            .unwrap();
        assert_eq!(value.as_f64().to_bits(), (-4.5_f64).to_bits());
        let heap = &vm.state.heap;
        assert_eq!((heap.object_count(), heap.allocated()), baseline);
        assert_eq!(heap.stats().elided_allocs - before.elided_allocs, 4);
        assert_eq!(heap.stats().total_frees - before.total_frees, 12);
    }
}

#[test]
fn every_alias_must_be_confined_to_its_own_parameter() {
    for (slot, direct, staged) in [(Reg(0), false, true), (Reg(1), true, false)] {
        let m = image(&operands(), slot);
        assert_eq!(prove(&m).is_some(), direct);
        assert_eq!(other_plan(&m).is_some(), staged);
    }
    for (index, op) in [
        (
            4,
            I::JmpIf {
                cond: Reg(0),
                offset: 6,
            },
        ),
        (
            4,
            I::RefLocal {
                src: STAGED,
                dst: Reg(8),
            },
        ),
        (
            11,
            I::Mov {
                src: STAGED,
                dst: Reg(13),
            },
        ),
        (
            11,
            I::Mov {
                src: SECOND,
                dst: Reg(13),
            },
        ),
        (15, I::Ret { value: STAGED }),
        (15, I::Ret { value: SECOND }),
    ] {
        let mut ops = operands();
        ops[index] = op;
        assert!(
            other_plan(&image(&ops, Reg(6))).is_none(),
            "{:?}",
            ops[index]
        );
    }
    for (index, op) in [
        (
            4,
            I::JmpIf {
                cond: Reg(0),
                offset: 6,
            },
        ),
        (
            10,
            I::Mov {
                src: FIRST,
                dst: SECOND,
            },
        ),
        (
            10,
            I::Mov {
                src: STAGED,
                dst: FIRST,
            },
        ),
        (
            11,
            I::Mov {
                src: Reg(10),
                dst: Reg(8),
            },
        ),
        (15, I::Ret { value: FIRST }),
    ] {
        let mut ops = operands();
        ops[index] = op;
        assert!(prove(&image(&ops, Reg(6))).is_none(), "{:?}", ops[index]);
    }
}

#[test]
fn earlier_output_cleanup_must_really_be_inactive() {
    for active in [false, true] {
        let original = caller();
        let mut ops = List::from(vec![
            I::LoadUnit { dst: OUTPUT },
            I::TryBegin { handler_offset: 10 },
            if active { I::Nop } else { I::TryEnd },
            original[0].clone(),
            original[1].clone(),
            I::Nop,
            original[4].clone(),
            original[5].clone(),
            original[7].clone(),
            if active { I::TryEnd } else { I::Nop },
            original[8].clone(),
            I::DropTyped {
                src: OUTPUT,
                type_ref: TypeRef::Concrete(OWNER),
            },
            I::RethrowException,
        ]);
        let output_plan = |m: &VbcModule| {
            let mut resume = 0;
            for _ in 0..4 {
                decode_instruction(&m.bytecode, &mut resume).unwrap();
            }
            RecordPlan::prove(m, PRODUCER, CALLER, resume as u32, OUTPUT, OWNER)
        };
        let mut vm = machine(fixture(&ops, shared(), Reg(3)));
        assert!(
            output_plan(&vm.state.module)
                .unwrap()
                .absent_handler
                .is_some()
        );
        let before = vm.state.heap.object_count();
        let result = vm
            .execute_function_with_args(CALLER, &[Value::from_bool(false)])
            .unwrap();
        assert_eq!(result.as_f64().to_bits(), 2.25_f64.to_bits());
        assert_eq!(
            vm.state.heap.object_count() - before,
            if active { 2 } else { 0 }
        );
        // A branch or a fresh registration still visits that same target.
        for edge in [
            I::JmpIf {
                cond: Reg(0),
                offset: 6,
            },
            I::TryBegin { handler_offset: 6 },
        ] {
            ops[5] = edge;
            assert!(output_plan(&fixture(&ops, shared(), Reg(3))).is_none());
        }
    }
}
