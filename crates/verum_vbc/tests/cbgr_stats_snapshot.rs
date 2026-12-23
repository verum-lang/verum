//! CBGR_GET_STATS is a guest-readable, per-interpreter tuple. Exercise its
//! actual wire encoding and field reads, independently of host profiling.
use verum_common::Shared;
use verum_vbc::{
    FunctionId, Instruction as I, VbcModule,
    bytecode::encode_instruction,
    format::CBGR_STATS_VERSION,
    instruction::{CbgrSubOpcode, Reg},
    interpreter::{Interpreter, InterpreterError},
    module::FunctionDescriptor,
    types::{TypeId, TypeRef},
    validate::validate_module,
};

const SNAPSHOT: u8 = CbgrSubOpcode::GetStats as u8;

#[test]
fn wrapper_issues_the_same_typed_snapshot_as_a_direct_call() {
    use verum_vbc::intrinsics::{expand::expand_intrinsic_wrapper, lookup_intrinsic};
    let op = lookup_intrinsic("CBGR_GET_STATS").unwrap().intrinsic;
    let wrapper = expand_intrinsic_wrapper(op).unwrap();
    let first = &wrapper.instructions[0];
    assert!(
        matches!(first, I::CbgrExtended { sub_op: SNAPSHOT, operands } if operands.as_slice() == [0])
    );
    assert_eq!(
        first.intrinsic_result_type(),
        Some((
            Reg(0),
            TypeRef::Tuple(vec![TypeRef::Concrete(TypeId::U64); 3])
        ))
    );
}

fn stats(op: u8, bytes: &[u8]) -> I {
    I::CbgrExtended {
        sub_op: op,
        operands: bytes.into(),
    }
}

fn function(module: &mut VbcModule, name: &str, ty: TypeRef, body: &[I]) -> FunctionId {
    let mut f = FunctionDescriptor::new(module.intern_string(name));
    f.id = FunctionId(module.functions.len() as u32);
    f.return_type = ty;
    f.register_count = 130;
    f.bytecode_offset = module.bytecode.len() as u32;
    for instruction in body {
        encode_instruction(instruction, &mut module.bytecode);
    }
    f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
    module.header.function_table_count = f.id.0 + 1;
    module.add_function(f)
}

fn interpreter(work: &[I]) -> Interpreter {
    let mut module = VbcModule::new("reference_counters".into());
    function(&mut module, "work", TypeRef::Concrete(TypeId::UNIT), work);
    for (field_idx, name) in ["managed", "checked", "manual"].into_iter().enumerate() {
        function(
            &mut module,
            name,
            TypeRef::Concrete(TypeId::U64),
            &[
                stats(SNAPSHOT, &[0x80, 129]),
                I::GetF {
                    dst: Reg(0),
                    obj: Reg(129),
                    field_idx: field_idx as u32,
                },
                I::Ret { value: Reg(0) },
            ],
        );
    }
    Interpreter::try_new_validated(Shared::new(module).into_arc()).unwrap()
}

fn read(vm: &mut Interpreter) -> [u64; 3] {
    [1, 2, 3].map(|id| {
        vm.execute_function(FunctionId(id))
            .unwrap()
            .try_as_i64()
            .unwrap() as u64
    })
}

#[test]
fn counts_executed_borrows_across_calls_with_and_without_profiling() {
    let work = [
        I::LoadSmallI {
            dst: Reg(0),
            value: 7,
        },
        I::Ref {
            dst: Reg(1),
            src: Reg(0),
        },
        I::RefMut {
            dst: Reg(2),
            src: Reg(0),
        },
        // This second mutable borrow passes through the existing reference.
        I::RefMut {
            dst: Reg(3),
            src: Reg(2),
        },
        I::RefLocal {
            dst: Reg(4),
            src: Reg(0),
        },
        stats(SNAPSHOT, &[5]),
        I::RefObj {
            dst: Reg(6),
            src: Reg(5),
        },
        I::RefChecked {
            dst: Reg(7),
            src: Reg(0),
            mutable: false,
        },
        I::RefChecked {
            dst: Reg(8),
            src: Reg(0),
            mutable: true,
        },
        I::RefUnsafe {
            dst: Reg(9),
            src: Reg(0),
            mutable: false,
        },
        I::RefUnsafe {
            dst: Reg(10),
            src: Reg(0),
            mutable: true,
        },
        I::RefUnsafe {
            dst: Reg(11),
            src: Reg(0),
            mutable: false,
        },
        I::RetV,
    ];
    let mut vm = interpreter(&work);
    assert!(!vm.state.config.count_instructions);
    assert_eq!(read(&mut vm), [0; 3]);
    vm.execute_function(FunctionId(0)).unwrap();
    assert_eq!(read(&mut vm), [5, 2, 3]);
    assert_eq!(vm.state.stats.instructions, 0);
    let mut other = Interpreter::new(vm.state.module.clone());
    assert_eq!(read(&mut other), [0; 3]);
    vm.state.config.count_instructions = true;
    vm.execute_function(FunctionId(0)).unwrap();
    assert_eq!(read(&mut vm), [10, 4, 6]);
    assert!(vm.state.stats.instructions > 0);
    vm.reset();
    assert_eq!(read(&mut vm), [0; 3]);
}

#[test]
fn reborrowing_a_dereferenced_location_counts_before_the_pointer_fast_path() {
    for (operation, mutable) in [
        (
            I::Ref {
                dst: Reg(1),
                src: Reg(0),
            },
            false,
        ),
        (
            I::RefMut {
                dst: Reg(1),
                src: Reg(0),
            },
            true,
        ),
    ] {
        let mut cell = verum_vbc::value::Value::from_i64(11);
        let address = std::ptr::from_mut(&mut cell) as usize;
        let mut vm = interpreter(&[operation, I::RetV]);
        // Seed the provenance that Deref leaves on the input register.
        vm.state.cbgr_deref_source = Some((0, address));
        vm.execute_function_with_args(FunctionId(0), &[cell])
            .unwrap();
        assert!(vm.state.cbgr_ref_creation_epoch.contains_key(&address));
        assert_eq!(vm.state.cbgr_mutable_ptrs.contains(&address), mutable);
        assert_eq!(read(&mut vm), [1, 0, 0]);
    }
}

#[test]
fn snapshots_preserve_unsigned_bits_and_totals_wider_than_a_word() {
    let mut vm = interpreter(&[I::RetV]);
    let counts = [u64::MAX, (1_u64 << 63) + 17, (1_u64 << 49) + 73];
    let s = &mut vm.state.stats.cbgr_stats;
    [s.tier0_refs, s.tier1_refs, s.tier2_refs] = counts;
    let total = counts.into_iter().map(u128::from).sum::<u128>() as f64;
    assert_eq!(s.promotion_rate(), counts[1] as f64 / total);
    let (first, second, third) = s.tier_distribution();
    assert!((first + second + third - 100.0).abs() < 1e-12);
    assert_eq!(read(&mut vm), counts);
}

#[test]
fn legacy_version_and_malformed_destinations_fail_in_validation_and_dispatch() {
    assert_eq!(SNAPSHOT, 0x5a);
    for (op, minor, operand) in [
        (0x55, CBGR_STATS_VERSION, &[0][..]),
        (SNAPSHOT, CBGR_STATS_VERSION - 1, &[0]),
        (SNAPSHOT, CBGR_STATS_VERSION, &[]),
        (SNAPSHOT, CBGR_STATS_VERSION, &[0x80]),
        (SNAPSHOT, CBGR_STATS_VERSION, &[0, 1]),
        (SNAPSHOT, CBGR_STATS_VERSION, &[0x80, 1]),
        (SNAPSHOT, CBGR_STATS_VERSION, &[0x80, 130]),
    ] {
        let mut module = VbcModule::new("invalid_snapshot".into());
        let probe = function(
            &mut module,
            "probe",
            TypeRef::Tuple(vec![TypeRef::Concrete(TypeId::U64); 3]),
            &[stats(op, operand), I::Ret { value: Reg(0) }],
        );
        module.header.version_minor = minor;
        assert!(
            validate_module(&module).is_err(),
            "{op:#x} {minor} {operand:?}"
        );
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        assert!(
            matches!(
                vm.execute_function(probe),
                Err(InterpreterError::InvalidBytecode { .. }
                    | InterpreterError::InvalidOperand { .. })
            ),
            "{op:#x} {minor} {operand:?}"
        );
    }
}
