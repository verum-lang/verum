//! A reference is read at the arithmetic instruction, after prior writes
//! have committed. Exercise serialized images and the normal dispatch loop.
use crate::{
    FunctionDescriptor, Instruction as I, VbcModule,
    bytecode::encode_instruction,
    instruction::{BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, Opcode, Reg},
    interpreter::{
        CbgrTarget, CbgrViolationKind, Interpreter, InterpreterConfig, InterpreterError,
        InterpreterImage,
    },
    module::FunctionId,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    value::Value,
};

const ENTRY: FunctionId = FunctionId(0);
const OWNER: Reg = Reg(10);
const BORROW: Reg = Reg(17);
const SLOTS: u16 = 18;

fn image(prefix: &[I], operation: I, result: TypeId) -> (Interpreter, u32) {
    let mut module = VbcModule::new("operands".into());
    let mut function = FunctionDescriptor::new(module.intern_string("evaluate"));
    function.id = ENTRY;
    function.register_count = SLOTS;
    function.return_type = TypeRef::Concrete(result);
    for op in prefix {
        encode_instruction(op, &mut module.bytecode);
    }
    let pc = module.bytecode.len() as u32;
    encode_instruction(&operation, &mut module.bytecode);
    encode_instruction(&I::Ret { value: BORROW }, &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32;
    module.add_function(function);
    module.header.function_table_count = 1;
    let vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    (vm, pc)
}

fn add() -> I {
    I::BinaryF {
        op: BinaryFloatOp::Add,
        dst: BORROW,
        a: OWNER,
        b: BORROW,
    }
}

fn checked() -> I {
    I::Ref {
        dst: BORROW,
        src: OWNER,
    }
}

fn reused(ty: TypeId, borrow: I, operation: I, result: TypeId) -> (Interpreter, u32) {
    let load = |value| {
        if ty == TypeId::FLOAT {
            I::LoadF {
                dst: OWNER,
                value: value as f64,
            }
        } else {
            I::LoadI { dst: OWNER, value }
        }
    };
    image(
        &[
            load(2),
            borrow,
            I::DropTyped {
                src: OWNER,
                type_ref: TypeRef::Concrete(ty),
            },
            load(7),
        ],
        operation,
        result,
    )
}

#[test]
fn live_borrow_observes_a_write_in_the_same_lifetime() {
    let (mut vm, _) = image(
        &[
            I::LoadF {
                dst: OWNER,
                value: 2.,
            },
            checked(),
            I::LoadF {
                dst: OWNER,
                value: 7.,
            },
        ],
        add(),
        TypeId::FLOAT,
    );
    assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_f64(), Some(14.));
}

#[test]
fn field_projection_obeys_the_owner_instead_of_the_register_lifetime() {
    let (mut vm, _) = image(
        &[
            I::CbgrExtended {
                sub_op: crate::instruction::CbgrSubOpcode::RefField as u8,
                operands: vec![BORROW.0 as u8, 0, 0],
            },
            I::LoadF {
                dst: OWNER,
                value: 3.,
            },
        ],
        add(),
        TypeId::FLOAT,
    );
    let data = Value::from_f64(4.25).bits().to_ne_bytes();
    let record = vm
        .state
        .heap
        .alloc_with_init(TypeId(40_001), data.len(), |bytes| {
            bytes.copy_from_slice(&data)
        })
        .unwrap();
    let value = vm
        .execute_function_with_args(ENTRY, &[Value::from_ptr(record.as_ptr())])
        .unwrap();
    assert_eq!(value.try_as_f64(), Some(7.25));
}

#[test]
fn reused_register_rejects_stale_operands_before_overwriting_the_reference() {
    for (ty, operation, result, opcode) in [
        (TypeId::FLOAT, add(), TypeId::FLOAT, Opcode::AddF),
        (
            TypeId::FLOAT,
            I::CmpF {
                op: CompareOp::Lt,
                dst: BORROW,
                a: BORROW,
                b: OWNER,
            },
            TypeId::BOOL,
            Opcode::LtF,
        ),
        (
            TypeId::INT,
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: BORROW,
                a: BORROW,
                b: OWNER,
            },
            TypeId::INT,
            Opcode::MulI,
        ),
        (
            TypeId::INT,
            I::CmpI {
                op: CompareOp::Ge,
                dst: BORROW,
                a: OWNER,
                b: BORROW,
            },
            TypeId::BOOL,
            Opcode::GeI,
        ),
        (
            TypeId::INT,
            I::Bitwise {
                op: BitwiseOp::Xor,
                dst: BORROW,
                a: OWNER,
                b: BORROW,
            },
            TypeId::INT,
            Opcode::Bxor,
        ),
    ] {
        for borrow in [
            checked(),
            I::RefLocal {
                dst: BORROW,
                src: OWNER,
            },
        ] {
            let (mut vm, pc) = reused(ty, borrow, operation.clone(), result);
            vm.state.config.cbgr_enabled = true;
            vm.state.enable_cbgr_diagnostics(1).unwrap();
            let error = vm.execute_function(ENTRY).unwrap_err();
            let InterpreterError::CbgrPanic { failure, .. } = error else {
                panic!("unexpected error at {opcode:?}: {error:?}")
            };
            let reference = vm.state.get_reg(BORROW);
            assert!(reference.is_cbgr_regref());
            let generation = reference.cbgr_regref_generation();
            assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
            assert_eq!(failure.target, CbgrTarget::Register(u32::from(OWNER.0)));
            assert_eq!(failure.expected, Some(u64::from(generation)));
            assert_eq!(failure.actual, Some(u64::from(generation + 1)));
            let report = vm.state.cbgr_report().unwrap();
            assert_eq!(report.events.len(), 1);
            let event = &report.events[0];
            assert_eq!(event.kind, failure.kind);
            assert_eq!(
                (event.function_id, event.pc, event.opcode),
                (Some(0), pc, opcode as u8)
            );
        }
    }
}

#[test]
fn generation_exemptions_apply_only_to_live_slots() {
    for (borrow, enabled) in [
        (checked(), false),
        (
            I::RefChecked {
                dst: BORROW,
                src: OWNER,
                mutable: false,
            },
            true,
        ),
        (
            I::RefUnsafe {
                dst: BORROW,
                src: OWNER,
                mutable: true,
            },
            true,
        ),
    ] {
        let (mut vm, _) = reused(TypeId::FLOAT, borrow, add(), TypeId::FLOAT);
        vm.state.config.cbgr_enabled = enabled;
        assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_f64(), Some(14.));
    }

    for enabled in [false, true] {
        let (mut vm, _) = image(
            &[
                I::LoadF {
                    dst: OWNER,
                    value: 3.,
                },
                I::Mov {
                    dst: BORROW,
                    src: Reg(0),
                },
            ],
            add(),
            TypeId::FLOAT,
        );
        vm.state.config.cbgr_enabled = enabled;
        let outside = Value::cbgr_regref(u32::from(SLOTS), 1, false);
        let error = vm
            .execute_function_with_args(ENTRY, &[outside])
            .unwrap_err();
        assert!(matches!(error, InterpreterError::InvalidOperand { message }
            if message == "reference is outside its register scope"));
        assert_eq!(vm.state.get_reg(BORROW).bits(), outside.bits());
    }
}
