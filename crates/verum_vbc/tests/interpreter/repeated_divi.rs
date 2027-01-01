//! Repeat one real DivI on the same Tier-0 VM with a fixed boxed input.
use super::InterpreterState;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, Instruction as I, Reg},
    interpreter::{InterpreterError, execute_table_with_args},
    jit::JitPolicy,
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    types::{TypeId, TypeRef},
    value::{BoxedIntegerCapacityGuard, Value, ValueTableUsage},
};

#[test]
fn repeated_wide_divi_reuses_only_admitted_results() {
    let mut m = VbcModule::new("wide_div".into());
    let mut f = FunctionDescriptor::new(m.intern_string("divide"));
    f.id = FunctionId(0);
    f.register_count = 3;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    for name in ["input", "divisor"] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    f.bytecode_length = encode_instructions_with_fixup(
        &[
            I::LoadI {
                dst: Reg(2),
                value: 777,
            },
            I::BinaryI {
                op: BinaryIntOp::Div,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            I::Ret { value: Reg(2) },
        ],
        &mut m.bytecode,
    ) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut state = InterpreterState::new(m.into());
    state.config.jit_policy = JitPolicy::Disabled;
    let input = Value::from_i64(i64::MAX);
    let divide = |s: &mut InterpreterState, divisor| {
        execute_table_with_args(s, FunctionId(0), &[input, Value::from_i64(divisor)])
    };
    let first = divide(&mut state, -1).unwrap();
    assert_eq!(first.try_as_i64(), Some(-i64::MAX));
    let full = ValueTableUsage::current_thread();
    {
        let _limit = BoxedIntegerCapacityGuard::with_max_entries(0, 0);
        for _ in 0..4 {
            assert_eq!(divide(&mut state, -1).unwrap().bits(), first.bits());
        }
        assert!(matches!(
            divide(&mut state, 2),
            Err(InterpreterError::OutOfMemory {
                requested: 8,
                available: 0
            })
        ));
        assert_eq!(state.get_reg(Reg(2)).try_as_i64(), Some(777));
        assert!(!state.word_results.contains_key(&(i64::MAX / 2)));
        assert!(matches!(
            divide(&mut state, 0),
            Err(InterpreterError::DivisionByZero)
        ));
        assert_eq!(state.get_reg(Reg(2)).try_as_i64(), Some(777));
        assert_eq!(divide(&mut state, -1).unwrap().bits(), first.bits());
        assert_eq!(ValueTableUsage::current_thread(), full);
    }
    assert_eq!(
        divide(&mut state, 2).unwrap().try_as_i64(),
        Some(i64::MAX / 2)
    );
    assert_eq!(input.try_as_i64(), Some(i64::MAX));
    assert_eq!(first.try_as_i64(), Some(-i64::MAX));
}
