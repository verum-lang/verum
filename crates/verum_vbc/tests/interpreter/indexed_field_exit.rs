//! A projected descriptor is live through a join and untouched by later
//! iterations. A conflicting path must still deny the whole-lifetime plan.
use super::*;
use crate::{
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{CompareOp, Instruction as I},
};

#[derive(Clone, Copy)]
enum OtherArm {
    Keep,
    Retire,
    Rebind,
    Version,
    WrongType,
    Ambient,
}

fn fixture(other: OtherArm) -> (Interpreter, super::super::super::ProjectionEdge, Value, u32) {
    let mut m = VbcModule::new("field_exit".into());
    let mut f = FunctionDescriptor::new(m.intern_string("choose"));
    f.id = FunctionId(0);
    f.register_count = WIDTH;
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
    let dst = match other {
        OtherArm::Keep | OtherArm::Version | OtherArm::WrongType | OtherArm::Ambient => Reg(10),
        OtherArm::Retire => Reg(8),
        OtherArm::Rebind => Reg(5),
    };
    let mut ops = List::from_iter([
        I::Nop,
        I::Mov {
            dst: INCOMING[3],
            src: INCOMING[2],
        },
        I::LoadI {
            dst: Reg(7),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(7),
            a: INCOMING[3],
            b: Reg(7),
        },
        I::JmpNot {
            cond: Reg(7),
            offset: 9 - 4,
        },
        I::GetF {
            dst: Reg(8),
            obj: Reg(5),
            field_idx: 0,
        },
        I::GetE {
            dst: Reg(9),
            arr: Reg(8),
            idx: INCOMING[3],
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(9),
        },
        I::Jmp { offset: 11 - 8 },
        I::LoadI { dst, value: 5 },
        match other {
            OtherArm::Retire => I::DropTyped {
                src: dst,
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            _ => I::Mov {
                dst: Reg(11),
                src: dst,
            },
        },
        I::Jmp { offset: -11 },
        I::Ret { value: Reg(6) },
    ]);
    let mut close = 11;
    if matches!(
        other,
        OtherArm::Version | OtherArm::WrongType | OtherArm::Ambient
    ) {
        if matches!(other, OtherArm::Ambient) {
            ops[9] = I::LoadI {
                dst: Reg(14),
                value: 5,
            };
        }
        let ty = if matches!(other, OtherArm::WrongType) {
            TypeId::FLOAT
        } else {
            TypeId::INT
        };
        ops[10] = I::DropTyped {
            src: dst,
            type_ref: TypeRef::Concrete(ty),
        };
        ops.insert(
            11,
            I::Mov {
                dst,
                src: INCOMING[3],
            },
        );
        ops[12] = I::Jmp { offset: -12 };
        close = 12;
    }
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    let mut pc = 0;
    let pcs = List::from_iter(ops.iter().map(|_| {
        let here = pc;
        decode_instruction(&m.bytecode, &mut pc).unwrap();
        here
    }));
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack
        .push_frame(FunctionId(0), WIDTH, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(WIDTH);
    validate_frame_parameter_convention(s).unwrap();
    s.config.count_instructions = false;
    let data = words(s, TypeId::UNIT, &[Value::from_f64(8.5)]);
    let one = Value::from_i64(1);
    let list = words(s, TypeId::LIST, &[one, one, data]);
    let record = words(s, TypeId::TUPLE, &[list]);
    s.set_reg(Reg(5), record);
    let cycle = transient::Cycle {
        receiver: OWNER,
        header: 0,
        close: pcs[close],
        leaders: List::from_iter([pcs[5], pcs[9], pcs[11]]),
        exits: Default::default(),
    };
    let edge = s
        .transient
        .indexed_reads
        .link_projection(
            &s.module,
            FunctionId(0),
            pcs[1] as u32,
            INCOMING[2],
            [INCOMING[0], INCOMING[1]],
            Some(cycle),
        )
        .unwrap();
    assert!(edge.graph.is_some());
    (vm, edge, list, pcs[1] as u32)
}

const INPUTS: [Reg; 3] = [INCOMING[0], INCOMING[1], INCOMING[2]];

#[test]
fn projected_descriptor_survives_a_skipped_arm_unchanged() {
    for other in [OtherArm::Keep, OtherArm::Version] {
        compare(other);
    }
}

fn compare(other: OtherArm) {
    let (mut vm, edge, list, start) = fixture(other);
    let s = &mut vm.state;
    let mut copy = copy_frame(s);
    let items = [0, 1, 2].map(Value::from_i64);
    let body = edge.closed_body(s, 0, OWNER, INPUTS, &items, 0).unwrap();
    let steps = 9
        + 7
        + 7
        + if matches!(other, OtherArm::Version) {
            3
        } else {
            0
        };
    assert_eq!(body.steps(), steps);
    replay(&body, &mut copy).unwrap();
    assert!(s.get_reg(Reg(8)).is_unit());
    assert_eq!(copy.get(0, Reg(8)).bits(), list.bits());
    if matches!(other, OtherArm::Version) {
        assert_eq!(copy.get(0, Reg(10)).try_as_i64(), Some(2));
        assert_eq!(copy.get_generation(10), s.registers.get_generation(10) + 2);
    }
    for item in items {
        s.set_reg(INPUTS[1], Value::from_bool(false));
        s.set_reg(INPUTS[2], item);
        s.set_pc(start);
        for _ in 0..10 {
            let pc = s.pc();
            let op = s.module.bytecode[pc as usize];
            s.set_pc(pc + 1);
            s.global_instruction_count += 1;
            assert!(matches!(
                DISPATCH_TABLE[op as usize](s).unwrap(),
                DispatchResult::Continue
            ));
            if s.pc() == 0 {
                break;
            }
        }
        assert_eq!(s.pc(), 0);
    }
    assert_eq!(s.global_instruction_count, steps);
    for r in 0..WIDTH {
        assert_eq!(s.get_reg(Reg(r)).bits(), copy.get(0, Reg(r)).bits(), "R{r}");
        assert_eq!(
            s.registers.get_generation_epoch(u32::from(r)),
            copy.get_generation_epoch(u32::from(r))
        );
    }
}

#[test]
fn untaken_retirement_or_rebinding_disallows_the_whole_projection() {
    for arm in [OtherArm::Retire, OtherArm::Rebind] {
        let (mut vm, edge, _, _) = fixture(arm);
        let s = &mut vm.state;
        let before = digest(s);
        assert!(
            edge.closed_body(s, 0, OWNER, INPUTS, &[Value::from_i64(0)], 0)
                .is_none()
        );
        assert_eq!(before, digest(s));
        assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
    }
}

#[test]
fn a_new_version_after_drop_cannot_hide_invalid_prior_values() {
    for other in [OtherArm::WrongType, OtherArm::Ambient] {
        let (mut vm, edge, _, _) = fixture(other);
        let s = &mut vm.state;
        s.set_reg(Reg(10), Value::from_i64(5));
        let before = digest(s);
        assert!(
            edge.closed_body(s, 0, OWNER, INPUTS, &[Value::from_i64(1)], 0)
                .is_none()
        );
        assert_eq!(before, digest(s));
        assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
    }
}

#[test]
fn closed_owner_access_covers_the_untaken_arm_and_read_only_root() {
    let (vm, edge, _, _) = fixture(OtherArm::Keep);
    let body = edge
        .closed_body(&vm.state, 0, OWNER, INPUTS, &[Value::from_i64(0)], 0)
        .unwrap();
    // With Keep, zero reads R5 and skips the only assignment to R10.
    assert_eq!(body.written() & ((1 << 5) | (1 << 10)), 0);
    for r in [Reg(5), Reg(10), OWNER, INPUTS[0], INPUTS[1], INPUTS[2]] {
        assert_ne!(body.accessed() & (1 << r.0), 0, "{r:?}");
    }
    assert_eq!(body.accessed() & (1 << 25), 0);
}
