//! T0196 TENSOR-VIEW-STRIDES-1 — the flat-index element accessors
//! (`get_element_f64` / `set_element_f64`) must honor a view's `offset`
//! and `strides`, not index the flat buffer from the data start.
//!
//! These pins build non-contiguous / offset views by hand (sharing the
//! base tensor's buffer, non-owning) and assert the accessors read and
//! write the *logically*-correct element. Before the fix every view
//! read raw buffer position, so a transpose/slice/flip silently
//! returned the wrong value.

use verum_vbc::dtype::DType;
use verum_vbc::interpreter::tensor::{TensorFlags, TensorHandle, tensor_concat, tensor_one_hot, tensor_stack, tensor_where};

/// Contiguous row-major base tensor filled with `vals`.
fn tensor_from(vals: &[f64], shape: &[usize]) -> TensorHandle {
    let mut t = TensorHandle::zeros(shape, DType::F64).expect("zeros");
    for (i, v) in vals.iter().enumerate() {
        assert!(t.set_element_f64(i, *v), "set {}", i);
    }
    t
}

/// Builds a NON-OWNING view over `base`'s buffer with the given logical
/// `shape`, `strides` (elements), `offset`, and contiguity. The view
/// lacks `OWNS_DATA`, so its `Drop` never touches the shared refcount —
/// `base` owns and frees the buffer. `base` must outlive the view.
fn view_over(
    base: &TensorHandle,
    shape: &[usize],
    strides: &[isize],
    offset: usize,
    contiguous: bool,
) -> TensorHandle {
    assert_eq!(shape.len(), strides.len());
    let mut v = TensorHandle::new();
    v.dtype = base.dtype;
    v.ndim = shape.len() as u8;
    v.numel = shape.iter().product();
    for (i, (&d, &s)) in shape.iter().zip(strides.iter()).enumerate() {
        v.shape[i] = d;
        v.strides[i] = s;
    }
    v.offset = offset;
    v.data = base.data; // share the buffer (NonNull is Copy)
    v.flags = if contiguous {
        TensorFlags::IS_VIEW | TensorFlags::CONTIGUOUS
    } else {
        TensorFlags::IS_VIEW
    };
    v
}

fn read_all(t: &TensorHandle) -> Vec<f64> {
    (0..t.numel).map(|i| t.get_element_f64(i).unwrap()).collect()
}

#[test]
fn where_reads_boolean_and_value_views_in_logical_order() {
    let mut flags = TensorHandle::zeros(&[2, 2], DType::Bool).unwrap();
    assert!(flags.set_element_f64(0, 1.0));
    assert!(flags.set_element_f64(2, 1.0));
    let mask = view_over(&flags, &[2, 2], &[-2, -1], 3, false);
    let nan = f64::from_bits(0x7ff8_0000_0000_002a);
    let a = tensor_from(&[-0.0, 9.0, nan, 16.0], &[2, 2]);
    let b = tensor_from(&[100.0, 101.0, 102.0, 103.0], &[2, 2]);
    let x = view_over(&a, &[2, 2], &[2, -1], 1, false);
    let y = view_over(&b, &[2, 2], &[1, 2], 0, false);
    let result = tensor_where(&mask, &x, &y).unwrap();
    let expected = [100.0, -0.0, 101.0, nan].map(f64::to_bits);
    for (index, bits) in expected.into_iter().enumerate() {
        assert_eq!(result.get_element_f64(index).unwrap().to_bits(), bits);
    }

    let flat = TensorHandle::zeros(&[4], DType::Bool).unwrap();
    assert!(tensor_where(&flat, &x, &y).is_none());
    assert!(tensor_where(&x, &x, &y).is_none());
    assert!(tensor_where(&mask, &x, &flags).is_none());
    let empty = TensorHandle::zeros(&[2, 0], DType::F32).unwrap();
    let empty_mask = TensorHandle::zeros(&[2, 0], DType::Bool).unwrap();
    let result = tensor_where(&empty_mask, &empty, &empty).unwrap();
    assert_eq!(&result.shape[..usize::from(result.ndim)], &[2, 0]);
    assert_eq!((result.dtype, result.numel), (DType::F32, 0));
}

#[test]
fn one_hot_reads_signed_and_unsigned_labels_in_view_order() {
    for dtype in [DType::I32, DType::I64, DType::U64] {
        let mut labels = TensorHandle::zeros(&[5], dtype).unwrap();
        for (index, label) in [5.0, 0.0, 5.0, 2.0, 5.0].into_iter().enumerate() {
            assert!(labels.set_element_f64(index, label));
        }
        let reversed = view_over(&labels, &[2], &[-2], 3, false);
        for output in [DType::F32, DType::F64] {
            let encoded = tensor_one_hot(&reversed, 3, output).unwrap();
            assert_eq!(encoded.dtype, output);
            assert_eq!(&encoded.shape[..2], &[2, 3]);
            assert_eq!(read_all(&encoded), [0., 0., 1., 1., 0., 0.]);
        }
        assert!(tensor_one_hot(&labels, 3, DType::F64).is_none());
    }

    let mut negative = TensorHandle::zeros(&[1], DType::I32).unwrap();
    assert!(negative.set_element_f64(0, -1.0));
    assert!(tensor_one_hot(&negative, 2, DType::F32).is_none());
}

#[test]
fn joins_interleave_logical_rows_and_preserve_views() {
    let base = tensor_from(&[0., 1., 2., 3., 4., 5.], &[2, 3]);
    let reversed = view_over(&base, &[2, 2], &[3, -1], 2, false);
    let column = view_over(&base, &[2, 1], &[3, 1], 0, false);
    let joined = tensor_concat(&[&reversed, &column], 1).unwrap();
    assert_eq!(&joined.shape[..2], &[2, 3]);
    assert_eq!(read_all(&joined), [2., 1., 0., 5., 4., 3.]);
    let row = view_over(&base, &[2], &[1], 3, true);
    let flipped = view_over(&base, &[2], &[-1], 2, false);
    let stacked = tensor_stack(&[&row, &flipped], 1).unwrap();
    assert_eq!(&stacked.shape[..2], &[2, 2]);
    assert_eq!(read_all(&stacked), [3., 2., 4., 1.]);
}

#[test]
fn joins_preserve_empty_extents_and_reject_incompatible_storage() {
    let empty = TensorHandle::zeros(&[2, 0], DType::I64).unwrap();
    let joined = tensor_concat(&[&empty, &empty], 1).unwrap();
    assert_eq!(
        (joined.ndim, joined.dtype, joined.numel),
        (2, DType::I64, 0)
    );
    assert_eq!(&joined.shape[..2], &[2, 0]);
    let base = tensor_from(&[0., 1., 2., 3.], &[2, 2]);
    assert!(tensor_concat(&[&empty, &base], 1).is_none());
    let invalid = view_over(&base, &[3], &[1], 3, true);
    assert!(tensor_concat(&[&invalid], 0).is_none());
    let before_origin = view_over(&base, &[2], &[-1], 0, false);
    assert!(tensor_stack(&[&before_origin], 0).is_none());
    assert!(TensorHandle::zeros(&[usize::MAX, 2], DType::I64).is_none());
}

#[test]
fn transpose_view_reads_logical_order() {
    // 2x3 row-major: [[0,1,2],[3,4,5]], strides [3,1].
    let base = tensor_from(&[0.0, 1.0, 2.0, 3.0, 4.0, 5.0], &[2, 3]);
    // Transpose to 3x2: swap shape and strides -> shape [3,2], strides [1,3].
    let t = view_over(&base, &[3, 2], &[1, 3], 0, false);
    // Row-major flat read of the transpose is the transposed order.
    assert_eq!(read_all(&t), vec![0.0, 3.0, 1.0, 4.0, 2.0, 5.0]);
    // The buggy raw-buffer read would have been the untransposed order.
    assert_ne!(read_all(&t), vec![0.0, 1.0, 2.0, 3.0, 4.0, 5.0]);
}

#[test]
fn offset_slice_view_reads_from_offset() {
    // Contiguous 1-D [10,11,12,13,14]; slice [2:] -> offset 2, len 3.
    let base = tensor_from(&[10.0, 11.0, 12.0, 13.0, 14.0], &[5]);
    let s = view_over(&base, &[3], &[1], 2, true); // contiguous fast path
    assert_eq!(read_all(&s), vec![12.0, 13.0, 14.0]);
}

#[test]
fn negative_stride_flip_view_reverses() {
    // Flip a 1-D [10,11,12]: strides [-1], base adjusted to last elem
    // (offset 2) so the physical offset stays in-bounds.
    let base = tensor_from(&[10.0, 11.0, 12.0], &[3]);
    let f = view_over(&base, &[3], &[-1], 2, false);
    assert_eq!(read_all(&f), vec![12.0, 11.0, 10.0]);
}

#[test]
fn set_through_transpose_view_lands_at_strided_position() {
    // Zeroed 2x3 base; write column-major via a 3x2 transpose view,
    // then read the base back to confirm the physical cell is correct.
    let base = tensor_from(&[0.0; 6], &[2, 3]);
    {
        let mut t = view_over(&base, &[3, 2], &[1, 3], 0, false);
        // Set logical (2,1) of the transpose -> flat logical index 5 ->
        // physical 2*1 + 1*3 = 5 -> base flat 5 (base[1][2]).
        assert!(t.set_element_f64(5, 99.0));
        // Set logical (0,1) -> flat 1 -> physical 0*1 + 1*3 = 3.
        assert!(t.set_element_f64(1, 42.0));
    }
    // Read the base contiguously; physical positions 3 and 5 changed.
    assert_eq!(
        read_all(&base),
        vec![0.0, 0.0, 0.0, 42.0, 0.0, 99.0],
        "writes must land at strided physical positions"
    );
}

#[test]
fn out_of_range_index_rejected_on_view() {
    let base = tensor_from(&[0.0, 1.0, 2.0, 3.0, 4.0, 5.0], &[2, 3]);
    let mut t = view_over(&base, &[3, 2], &[1, 3], 0, false);
    assert_eq!(t.get_element_f64(6), None);
    assert!(!t.set_element_f64(6, 1.0));
}

#[test]
fn contiguous_zero_offset_unchanged_regression() {
    // The fix must be byte-identical for the common contiguous,
    // zero-offset tensor: flat read == fill order.
    let base = tensor_from(&[7.0, 8.0, 9.0, 10.0], &[2, 2]);
    assert_eq!(read_all(&base), vec![7.0, 8.0, 9.0, 10.0]);
}

#[test]
fn clones_and_reshapes_copy_signed_views_in_logical_order() {
    use verum_vbc::interpreter::tensor::{tensor_clone, tensor_reshape, tensor_slice};

    let base = tensor_from(&[0., 1., 2., 3., 4., 5.], &[2, 3]);
    let reversed = view_over(&base, &[2, 2], &[3, -1], 2, false);
    let mut packed = tensor_clone(&reversed).unwrap();
    assert_eq!(read_all(&packed), [2., 1., 5., 4.]);
    assert!(packed.set_element_f64(0, 20.));
    assert_eq!(base.get_element_f64(2), Some(2.));
    assert_eq!(
        read_all(&tensor_reshape(&reversed, &[4]).unwrap()),
        [2., 1., 5., 4.]
    );
    assert_eq!(
        read_all(&tensor_slice(&reversed, &[(0, 2), (1, 2)]).unwrap()),
        [1., 4.]
    );
    let empty = tensor_slice(&reversed, &[(2, 2), (2, 2)]).unwrap();
    assert_eq!(&empty.shape[..2], &[0, 0]);
    assert_eq!(tensor_clone(&empty).unwrap().numel, 0);
    assert!(tensor_reshape(&base, &[usize::MAX, 2]).is_none());
}

#[cfg(feature = "codegen")]
#[test]
fn integer_transpose_preserves_the_physical_cells_in_source_and_wire() {
    use std::sync::Arc;
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::deserialize::deserialize_module_validated;
    use verum_vbc::interpreter::Interpreter;
    use verum_vbc::serialize::serialize_module;

    let source = r#"
        fn read_cell(data: &[USize], shape: &[USize], index: USize) -> USize {
            @vbc(TENSOR_INDEX_VALUE, @vbc(TENSOR_RESHAPE, @vbc(TENSOR_TRANSPOSE,
                @vbc(TENSOR_RESHAPE, @vbc(TENSOR_FROM_SLICE_USIZE, data), shape)), 6), index)
        }

        fn cells() -> Int {
            let data: [USize; 6] = [5, 6, 7, 9007199254740993, 9, 10];
            let shape: [USize; 2] = [2, 3];
            let wide = read_cell(&data[..], &shape[..], 1);
            let neighbor = read_cell(&data[..], &shape[..], 2);
            if wide == 9007199254740993 && neighbor == 6 { 1 } else { 0 }
        }
    "#;
    let parsed = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("strided_values"))
        .compile_module(&parsed)
        .unwrap();
    let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for module in [module, restored] {
        let entry = module
            .find_function_by_name("strided_values.cells")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1));
    }
}

#[test]
fn a_strided_view_retains_the_allocation_and_validates_its_full_span() {
    use verum_vbc::interpreter::tensor::StridedTensorView;

    let base = tensor_from(&[0., 1., 2., 3., 4., 5.], &[2, 3]);
    let mut reversed = StridedTensorView::new(&base, &[2, 2], &[3, -1], 2).unwrap();
    let transposed = reversed.permute(&[1, 0]).unwrap();
    assert!(reversed.permute(&[0, 0]).is_none());
    assert!(reversed.permute(&[0, 2]).is_none());
    assert!(reversed.set(2, 23.));
    assert_eq!(base.get_element_f64(5), Some(23.));
    assert_eq!(transposed.get(1), Some(23.));
    let packed = reversed.to_tensor().unwrap();
    assert!(reversed.set(2, 41.));
    assert_eq!(packed.get_element_f64(2), Some(23.));
    drop(reversed);
    assert_eq!(base.get_element_f64(5), Some(41.));
    drop(base);
    assert_eq!(
        (transposed.get(0), transposed.get(1)),
        (Some(2.), Some(41.))
    );
    assert_eq!((transposed.get(2), transposed.get(3)), (Some(1.), Some(4.)));
    assert_eq!(transposed.get(4), None);

    let scalar = tensor_from(&[7.], &[]);
    let repeated = StridedTensorView::new(&scalar, &[3], &[0], 0).unwrap();
    drop(scalar);
    assert_eq!(read_all(&repeated.to_tensor().unwrap()), [7., 7., 7.]);
    let base = tensor_from(&[1., 2., 3.], &[3]);
    assert!(StridedTensorView::new(&base, &[2], &[-1], 0).is_none());
    assert!(StridedTensorView::new(&base, &[2], &[2], 1).is_none());
    assert!(StridedTensorView::new(&base, &[3, 3], &[isize::MAX, 1], 1).is_none());
    assert!(StridedTensorView::new(&base, &[2, 3], &[1], 0).is_none());
    assert!(StridedTensorView::new(&base, &[1; 9], &[0; 9], 0).is_none());
    assert!(StridedTensorView::new(&base, &[0], &[1], 4).is_none());
    assert_eq!(
        StridedTensorView::new(&base, &[0], &[1], 3).unwrap().get(0),
        None
    );
}
