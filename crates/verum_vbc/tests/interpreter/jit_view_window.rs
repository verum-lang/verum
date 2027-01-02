//! Each call drops the first view. Only the outer caller writes, before
//! its call, so even a fuel exit in the leaf must preserve that write.
use super::call_view_window;
use crate::{
    Value,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, RegRange, UnaryIntOp},
    jit::{
        JitArrayView, JitCache, NativeExit, X86CallingConv, aarch64, host_supports_native_jit,
        verify::{
            ArrayElemKind, CalleeResolution, MAX_JIT_VIEWS, ScalarSlotKind, VerifiedArrayViewParam,
            VerifiedNativeCall, VerifiedScalarRegion, ViewKind, verify_scalar_region_with_callees,
        },
        x86_64,
    },
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};
use std::sync::Arc;
use verum_common::List;

const OUTER: FunctionId = FunctionId(2);

#[rustfmt::skip]
fn image([first, second]: [u16; 2]) -> VbcModule {
    let mut m = VbcModule::new("view_window".into());
    let leaf = [
        I::Len { dst: Reg(1), arr: Reg(0), type_hint: 1 },
        I::LoadI { dst: Reg(2), value: 0 },
        I::LoadI { dst: Reg(3), value: 0 },
        I::JmpCmp { op: CompareOp::Ge, a: Reg(2), b: Reg(1), offset: 5 },
        I::GetE { arr: Reg(0), idx: Reg(2), dst: Reg(4) },
        I::BinaryI { op: BinaryIntOp::Add, a: Reg(3), b: Reg(4), dst: Reg(3) },
        I::UnaryI { op: UnaryIntOp::Inc, src: Reg(2), dst: Reg(2) },
        I::Jmp { offset: -4 },
        I::Ret { value: Reg(3) },
    ];
    let middle = [
        I::Call { dst: Reg(2), func_id: 0, args: RegRange::new(Reg(1), 1) },
        I::Ret { value: Reg(2) },
    ];
    let outer = [
        I::LoadI { dst: Reg(3), value: 0 },
        I::GetE { arr: Reg(0), idx: Reg(3), dst: Reg(4) },
        I::UnaryI { op: UnaryIntOp::Inc, src: Reg(4), dst: Reg(4) },
        I::SetE { arr: Reg(0), idx: Reg(3), value: Reg(4) },
        I::Mov { dst: Reg(6), src: Reg(first) },
        I::Mov { dst: Reg(7), src: Reg(second) },
        I::Call { dst: Reg(5), func_id: 1, args: RegRange::new(Reg(6), 2) },
        I::Ret { value: Reg(5) },
    ];
    for (name, params, regs, code) in [
        ("sum", 1, 5, leaf.as_slice()),
        ("reader", 2, 3, middle.as_slice()),
        ("outer", 3, 8, outer.as_slice()),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(params - 1);
        f.register_count = regs;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        let mut semantic = List::new();
        for i in 0..params {
            let ty = TypeRef::Instantiated { base: TypeId::LIST, args: [TypeRef::Concrete(TypeId::INT)].into() };
            let access = if f.id == OUTER && i == 0 { Mutability::Mutable } else { Mutability::Immutable };
            semantic.push(Some(TypeRef::reference(ty.clone(), access, CbgrTier::Tier0)));
            f.params.push(ParamDescriptor { type_ref: ty, ..Default::default() });
        }
        f.semantic_params = Some(semantic);
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

// Static lowering only. Executed entries below use the image cache.
fn outer(m: &VbcModule) -> VerifiedScalarRegion {
    let mut params = [None; MAX_JIT_VIEWS];
    for (i, slot) in params.iter_mut().take(2).enumerate() {
        *slot = Some(VerifiedArrayViewParam {
            param_idx: i as u16,
            view_idx: i as u8,
            kind: ViewKind::List {
                elem: ArrayElemKind::Int,
            },
            writable: false,
        });
    }
    verify_scalar_region_with_callees(m, OUTER, &m.typed_facts, false, &mut |id| {
        CalleeResolution::Native(VerifiedNativeCall {
            entry_ptr: 0x1000,
            fast_entry_ptr: None,
            callee_func_id: id,
            callee_is_bridged_tagged: false,
            callee_is_bridged_ref_owner: false,
            callee_reg_count: 3,
            callee_return_kind: ScalarSlotKind::Int,
            callee_has_backedge: true,
            callee_max_segment_steps: 11,
            callee_view_params: params,
            callee_view_count: 2,
        })
    })
    .unwrap()
}

#[test]
fn only_a_contiguous_read_only_mapping_elides_the_descriptor_copy_on_every_abi() {
    let sizes = |r: &VerifiedScalarRegion| {
        [
            aarch64::emit_aarch64(r).unwrap().code.len(),
            x86_64::emit_region_for_abi(r, false, X86CallingConv::SysV)
                .code
                .len(),
            x86_64::emit_region_for_abi(r, false, X86CallingConv::Win64)
                .code
                .len(),
        ]
    };
    let r = outer(&image([1, 2]));
    assert_eq!(call_view_window(&r, &r.instructions[6]), Some(1));
    let small = sizes(&r);
    for mapping in [[2, 1], [1, 1], [0, 1]] {
        let r = outer(&image(mapping));
        assert_eq!(call_view_window(&r, &r.instructions[6]), None);
        assert!(small.iter().zip(sizes(&r)).all(|(&a, b)| a < b));
    }
}

#[test]
fn a_nested_view_window_tracks_the_current_length_and_recovers_the_outer_call() {
    if !host_supports_native_jit() {
        return;
    }
    let m = Arc::new(image([1, 2]));
    let pc = outer(&m).instructions[6].pc;
    let mut cache = JitCache::new(&m, 3);
    let entry = cache.get_or_compile(&m, OUTER).unwrap();
    assert_eq!(entry.nested_frames, 2);
    let mut written = Value::from_i64(0).bits();
    let mut other = Value::from_i64(90).bits();
    let mut data = [2, 3, 7].map(|n| Value::from_i64(n).bits());
    for (i, (len, fuel, sum)) in [
        (3, 8, Some(12)),
        (3, 1, None),
        (0, 8, Some(0)),
        (2, 8, Some(5)),
    ]
    .into_iter()
    .enumerate()
    {
        let views = [
            JitArrayView {
                data: &mut written,
                len: 1,
            },
            JitArrayView {
                data: &mut other,
                len: 1,
            },
            JitArrayView {
                data: data.as_mut_ptr(),
                len,
            },
        ];
        let exit = entry.execute_with_views(&[0; 3], &views, fuel).unwrap();
        if let Some(value) = sum {
            assert_eq!(
                exit,
                NativeExit::Returned {
                    value,
                    remaining_fuel: fuel - len
                }
            );
        } else {
            assert!(
                matches!(exit, NativeExit::DeoptToTier0 { vbc_pc, remaining_fuel: 0, .. } if vbc_pc == pc),
                "{exit:?}"
            );
        }
        assert_eq!(written, Value::from_i64(i as i64 + 1).bits());
        assert_eq!(other, Value::from_i64(90).bits());
        assert_eq!(data, [2, 3, 7].map(|n| Value::from_i64(n).bits()));
    }
}

#[test]
fn remapped_calls_keep_the_other_reader_after_a_reorder_or_duplicate() {
    if !host_supports_native_jit() {
        return;
    }
    for mapping in [[2, 1], [1, 1], [0, 1]] {
        let m = Arc::new(image(mapping));
        let mut cache = JitCache::new(&m, 3);
        let entry = cache.get_or_compile(&m, OUTER).unwrap();
        let mut data = [0, 90, 11].map(|n| Value::from_i64(n).bits());
        let views = data.each_mut().map(|data| JitArrayView { data, len: 1 });
        assert_eq!(
            entry.execute_with_views(&[0; 3], &views, 3).unwrap(),
            NativeExit::Returned {
                value: 90,
                remaining_fuel: 2
            }
        );
        assert_eq!(data, [1, 90, 11].map(|n| Value::from_i64(n).bits()));
    }
}
