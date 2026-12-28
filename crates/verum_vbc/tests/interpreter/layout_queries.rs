//! Replay the real Extended handler after changing just one source of layout
//! evidence. The bounded instruction must also be checked after a cache hit.
use super::{DispatchResult, InterpreterError, InterpreterState, Reg, Value, handle_extended};
use crate::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instruction,
    instruction::{Instruction, LayoutProperty},
    target::TargetCapabilities,
    target_layout::TargetLayout,
    types::{TypeId, TypeParamDescriptor, TypeParamId, TypeRef},
};
use std::sync::Arc;

const ARG: TypeRef = TypeRef::Generic(TypeParamId(7));
const BYTE: TypeRef = TypeRef::Concrete(TypeId::U8);
const WORD: TypeRef = TypeRef::Concrete(TypeId::U32);
const DST: Reg = Reg(1);

fn fixture(ty: TypeRef, property: LayoutProperty) -> InterpreterState {
    let mut m = VbcModule::new("layout".into());
    encode_instruction(
        &Instruction::TypeLayout {
            dst: DST,
            type_ref: ty,
            property,
        },
        &mut m.bytecode,
    );
    // Same operand bytes and arguments. The second declaration binds the
    // same parameter ID to a different position in its caller's table.
    for (name, order) in [("first", [7, 8]), ("second", [8, 7])] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.bytecode_length = m.bytecode.len() as u32;
        f.register_count = 2;
        f.is_generic = true;
        for id in order {
            f.type_params.push(TypeParamDescriptor {
                id: TypeParamId(id),
                ..Default::default()
            });
        }
        m.add_function(f);
    }
    let mut state = InterpreterState::new(Arc::new(m));
    state.registers.push_frame(2);
    state
        .call_stack
        .push_frame(FunctionId(0), 2, 0, Reg(0))
        .unwrap();
    state
}

fn bind<const N: usize>(state: &mut InterpreterState, args: [TypeRef; N]) {
    state.call_stack.clear_current_generic_witnesses();
    state.call_stack.set_generic_witnesses(Box::new(args));
}

fn run(state: &mut InterpreterState) -> Value {
    state.set_reg(DST, Value::unit());
    state.set_pc(1);
    assert!(matches!(
        handle_extended(state).unwrap(),
        DispatchResult::Continue
    ));
    assert_eq!(state.pc() as usize, state.module.bytecode.len());
    state.get_reg(DST)
}

#[test]
fn exact_witnesses_and_binder_order_are_required_even_for_the_same_operand() {
    let mut state = fixture(
        TypeRef::Array {
            element: Box::new(ARG),
            length: 3,
        },
        LayoutProperty::Stride,
    );
    bind(&mut state, [BYTE, WORD]);
    assert_eq!(run(&mut state).try_as_i64(), Some(3));
    assert_eq!(run(&mut state).try_as_i64(), Some(3));
    assert_eq!(state.bound_cache.layout_hits, 1);
    state.call_stack.current_mut().unwrap().function = FunctionId(1);
    assert_eq!(run(&mut state).try_as_i64(), Some(12));
    bind(&mut state, [WORD, BYTE]);
    assert_eq!(run(&mut state).try_as_i64(), Some(3));
    assert_eq!(state.bound_cache.layout_hits, 1);
    state.call_stack.clear_current_generic_witnesses();
    state.set_pc(1);
    assert!(matches!(handle_extended(&mut state),
        Err(InterpreterError::Panic { message }) if message.contains("unresolved declared type layout")));
    assert_eq!(state.pc() as usize, state.module.bytecode.len());
    assert_eq!(state.bound_cache.layout_hits, 1);
}

#[test]
fn narrower_operand_envelope_cannot_use_a_successful_decode() {
    let mut state = fixture(ARG, LayoutProperty::Stride);
    bind(&mut state, [WORD]);
    assert_eq!(run(&mut state).try_as_i64(), Some(4));
    assert_eq!(run(&mut state).try_as_i64(), Some(4));
    let truncated = state.pc() - 1;
    state.call_stack.current_mut().unwrap().operand_end = truncated;
    state.set_pc(1);
    state.set_reg(DST, Value::unit());
    assert!(matches!(
        handle_extended(&mut state),
        Err(InterpreterError::InvalidBytecode { pc: 4, .. })
    ));
    assert_eq!(state.pc(), 4);
    assert!(state.get_reg(DST).is_unit());
    assert_eq!(state.bound_cache.layout_hits, 1);
}

#[test]
fn image_replacement_and_copy_on_write_change_the_answer_and_preserve_boolean_values() {
    let mut state = fixture(BYTE, LayoutProperty::IsSigned);
    assert_eq!(run(&mut state).try_as_bool(), Some(false));
    let first = Arc::clone(&state.module);
    let other = fixture(TypeRef::Concrete(TypeId::I32), LayoutProperty::IsSigned);
    Arc::make_mut(&mut state.module).bytecode = other.module.bytecode.clone();
    assert_eq!(run(&mut state).try_as_bool(), Some(true));
    assert_eq!(run(&mut state).try_as_bool(), Some(true));
    state.module = first;
    assert_eq!(run(&mut state).try_as_bool(), Some(false));
    assert_eq!(state.bound_cache.layout_hits, 1);
}

#[test]
fn machine_evidence_includes_more_than_the_target_name_or_pointer_size() {
    let mut state = fixture(WORD, LayoutProperty::Alignment);
    for (index, alignment) in [2, 4, 2].into_iter().enumerate() {
        let layout = TargetLayout::new((4, 4), (4, 4), [1, 2, alignment, 4, 4], [4, 4], 1).unwrap();
        state.config.target_capabilities = Some(
            TargetCapabilities {
                triple: "fixture".into(),
                layout,
                max_atomic_bits: 0,
                features: Default::default(),
            }
            .into(),
        );
        for _ in 0..2 {
            assert_eq!(run(&mut state).try_as_i64(), Some(i64::from(alignment)));
        }
        assert_eq!(state.bound_cache.layout_hits, index + 1);
    }
}

#[test]
fn structured_or_wide_witnesses_are_resolved_each_time_without_narrowing() {
    let mut state = fixture(TypeRef::Generic(TypeParamId(0)), LayoutProperty::Size);
    // Surplus witnesses use the runtime's positional convention.
    bind(&mut state, [WORD, BYTE, BYTE]);
    assert_eq!(run(&mut state).try_as_i64(), Some(4));
    assert_eq!(run(&mut state).try_as_i64(), Some(4));
    assert_eq!(state.bound_cache.layout_hits, 0);
    let mut state = fixture(ARG, LayoutProperty::Size);
    for length in [3, 3, 7] {
        bind(
            &mut state,
            [TypeRef::Array {
                element: Box::new(BYTE),
                length,
            }],
        );
        assert_eq!(run(&mut state).try_as_i64(), Some(length as i64));
    }
    assert_eq!(state.bound_cache.layout_hits, 0);
}

#[test]
fn colliding_sites_redecode_their_own_extent_and_resume_at_their_own_end() {
    // More distinct operands than the direct table can hold. Adjacent array
    // lengths cross a varint boundary so instruction lengths can also differ.
    const COUNT: usize = 33;
    let mut state = fixture(BYTE, LayoutProperty::Size);
    let module = Arc::make_mut(&mut state.module);
    module.bytecode.clear();
    let mut pcs = [0; COUNT + 1];
    for (index, pc) in pcs[..COUNT].iter_mut().enumerate() {
        *pc = module.bytecode.len() as u32;
        encode_instruction(
            &Instruction::TypeLayout {
                dst: DST,
                type_ref: TypeRef::Array {
                    element: Box::new(BYTE),
                    length: 111 + index as u64,
                },
                property: LayoutProperty::Size,
            },
            &mut module.bytecode,
        );
    }
    pcs[COUNT] = module.bytecode.len() as u32;
    module.functions[0].bytecode_length = pcs[COUNT];
    for index in (0..COUNT).chain((0..COUNT).rev()) {
        state.set_pc(pcs[index] + 1);
        assert!(matches!(
            handle_extended(&mut state).unwrap(),
            DispatchResult::Continue
        ));
        assert_eq!(state.pc(), pcs[index + 1]);
        assert_eq!(state.get_reg(DST).try_as_i64(), Some(111 + index as i64));
    }
    assert!((1..COUNT).contains(&state.bound_cache.layout_hits));
}
