use super::summarize;

#[test]
fn all_six_instruction_layouts_match_inclusive_intervals_and_live_ins() {
    const N: usize = 6;
    // Every instruction can be straight-line, target any slot, or exit.
    // Include forward targets marked as backedges to exercise the old clamp.
    let live: [u64; N * 2] = core::array::from_fn(|i| 1u64 << ((i * 11 + 63) & 63));
    for layout in 0..(N + 2).pow(N as u32) {
        let mut bits = layout;
        let edges: [_; N] = core::array::from_fn(|_| {
            let target = bits % (N + 2);
            bits /= N + 2;
            (target <= N).then_some(target)
        });
        let mut expected = [1u32; N];
        let mut union = [0u64; 2];
        for (pc, &target) in edges.iter().enumerate() {
            if let Some(t) = target.filter(|&t| t < N) {
                for score in &mut expected[t.min(pc)..=pc] {
                    *score = (*score * 8).min(4096);
                }
                for r in 0..128 {
                    let mask = 1u64 << (r & 63);
                    if live[t * 2 + r / 64] & mask != 0 {
                        union[r / 64] |= mask;
                    }
                }
            }
        }
        let mut scores = [0; N];
        let mut headers = [0; 2];
        let found = summarize(&mut scores, |i| edges[i], 2, &live, &mut headers);
        assert_eq!(found, expected != [1; N], "{edges:?}");
        assert_eq!(scores, expected, "{edges:?}");
        assert_eq!(headers, union, "{edges:?}");
    }
}

#[test]
fn shared_header_counts_every_branch_and_retains_unknown_registers() {
    let mut weights = [0; 8];
    let mut headers = [0; 2];
    let live = [1, 0x8000_0000_0000_0001, 2, 4, 8, 16, 32, 64];
    assert!(summarize(
        &mut weights,
        |i| (2..7).contains(&i).then_some(1),
        1,
        &live,
        &mut headers,
    ));
    assert_eq!(weights, [1, 4096, 4096, 4096, 512, 64, 8, 1]);
    assert_eq!(headers, [live[1], u64::MAX]);
}

#[test]
fn deep_nest_unwinds_from_saturation_in_one_visit_per_instruction() {
    const N: usize = 8192;
    let mut weights = [0; N];
    let mut visits = 0;
    assert!(summarize(
        &mut weights,
        |i| {
            visits += 1;
            (i >= N / 2).then_some(N - 1 - i)
        },
        0,
        &[],
        &mut [],
    ));
    assert_eq!(visits, N);
    assert_eq!(&weights[..4], &[8, 64, 512, 4096]);
    assert!(weights[3..N - 3].iter().all(|&w| w == 4096));
    assert_eq!(&weights[N - 4..], &[4096, 512, 64, 8]);
}

#[test]
fn empty_program_never_queries_a_branch() {
    assert!(!summarize(&mut [], |_| unreachable!(), 0, &[], &mut []));
}

#[test]
fn literal_lengths_and_index_bounds_have_different_costs() {
    use super::{ViewScore, extent};
    use crate::jit::verify::{ArrayElemKind, ViewKind};
    let elem = ArrayElemKind::Float;
    for len in [None, Some(0), Some(4095), Some(4096), Some(i64::MAX as u64), Some(u64::MAX)] {
        let layout = ViewKind::RecordFieldArray {
            owner_view_idx: 0, field_idx: 3, elem, fixed_len: len,
        };
        assert_eq!(extent(&layout), len);
        let mut scores = ViewScore::new(&layout);
        scores.length(8);
        let literal = len.is_some_and(|n| n <= i64::MAX as u64);
        let expected = if literal { 0 } else { 8 };
        assert_eq!((scores.data, scores.len), (0, expected));
        scores.indexed(64, false);
        let cost = if len.is_some_and(|n| n < 4096) { 0 } else { 64 };
        assert_eq!((scores.data, scores.len), (64, expected + cost));
        scores.indexed(8, true);
        assert_eq!((scores.data, scores.len), (72, expected + cost));
        scores.indexed(u32::MAX, false);
        assert_eq!(scores.data, u32::MAX);
        assert_eq!(scores.len, if cost == 0 { 0 } else { u32::MAX });
    }
}

#[test]
fn fixed_len_literal_leaves_the_dynamic_float_view_eligible() {
    use crate::{
        bytecode::encode_instructions_with_fixup,
        instruction::{CompareOp, Instruction as I, Reg, UnaryIntOp},
        jit::{
            backend::{LoopGprAlloc, NativePlan, NativeTarget, view_fixed_len},
            verify::verify_scalar_region,
        },
        module::{FunctionDescriptor, ParamDescriptor, VbcModule},
        typed_facts::TypedExecutionFacts,
        types::{CbgrTier, Mutability, TypeId, TypeRef},
    };
    use verum_common::{Heap, List};
    let mut m = VbcModule::new("view_weights".into());
    let mut f = FunctionDescriptor::new(m.intern_string("sum"));
    let float = TypeRef::Concrete(TypeId::FLOAT);
    let mut semantic = List::new();
    let fixed = TypeRef::Array { element: Heap::new(float.clone()), length: 4096 };
    let list = TypeRef::Instantiated { base: TypeId::LIST, args: vec![float.clone()] };
    for (name, ty) in [("bounds", fixed), ("data", list)] {
        semantic.push(Some(TypeRef::reference(
            ty.clone(), Mutability::Immutable, CbgrTier::Tier0,
        )));
        f.params.push(ParamDescriptor {
            name: m.intern_string(name), type_ref: ty, ..Default::default()
        });
    }
    f.semantic_params = Some(semantic);
    f.register_count = 6;
    f.return_type = float;
    f.bytecode_length = encode_instructions_with_fixup(&[
        I::LoadI { dst: Reg(2), value: 0 },
        I::Len { dst: Reg(3), arr: Reg(0), type_hint: 1 },
        I::GetE { dst: Reg(4), arr: Reg(1), idx: Reg(2) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(2), b: Reg(3) },
        I::JmpIf { cond: Reg(5), offset: -4 },
        I::Ret { value: Reg(4) },
    ], &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.finalize_header();
    let facts = TypedExecutionFacts::derive_for_module(&m);
    let mut region = verify_scalar_region(&m, id, &facts).unwrap();
    assert_eq!(view_fixed_len(&region, 0), Some(4096));
    assert_eq!(view_fixed_len(&region, 1), None);
    assert_eq!(view_fixed_len(&region, 2), None);
    let allocate = |r: &_| NativePlan::build(r, NativeTarget {
        gprs: 8, floats: 8, cvt_fi_clears_cache: false,
    }).loop_plan;
    let plan = allocate(&region);
    assert!(!plan.gprs.contains(&LoopGprAlloc::ViewLen(0)));
    assert!(plan.gprs.contains(&LoopGprAlloc::ViewData(1)));
    assert!(plan.gprs.contains(&LoopGprAlloc::ViewLen(1)));
    region.has_runtime_ops = true;
    let plan = allocate(&region);
    assert!(!plan.gprs.contains(&LoopGprAlloc::ViewData(1)));
    assert!(!plan.gprs.contains(&LoopGprAlloc::ViewLen(1)));
    region.view_params.as_mut_slice().swap(0, 1);
    assert_eq!(view_fixed_len(&region, 0), None);
    assert_eq!(view_fixed_len(&region, 1), None);
    assert!(allocate(&region).gprs.is_empty());
}
