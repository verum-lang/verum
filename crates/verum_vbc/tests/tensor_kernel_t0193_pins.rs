//! Kernel-level pins for the T0193/T0199/T0200 tensor campaign —
//! exercise the interpreter tensor kernels directly, below the
//! bytecode wire, so wire defects and kernel defects triage apart.

use verum_vbc::dtype::DType;
use verum_vbc::interpreter::tensor::{
    TensorHandle, tensor_argmin, tensor_broadcast, tensor_det, tensor_norm, tensor_trace,
};

fn tensor_from(vals: &[f64], shape: &[usize]) -> TensorHandle {
    let mut t = TensorHandle::zeros(shape, DType::F64).expect("zeros");
    for (i, v) in vals.iter().enumerate() {
        assert!(t.set_element_f64(i, *v), "set {}", i);
    }
    t
}

#[test]
fn quantized_rows_use_each_channels_scale_and_zero_in_logical_order() {
    use verum_vbc::interpreter::kernel::dispatch_quantized_matmul;
    use verum_vbc::interpreter::tensor::{TensorFlags, tensor_cast};
    let columns = tensor_from(&[-8.0, -8.0, -3.0, -8.0, 7.0, 7.0], &[3, 2]);
    let mut weights = tensor_cast(&columns, DType::I8).unwrap();
    weights.shape[..2].copy_from_slice(&[2, 3]);
    weights.strides[..2].copy_from_slice(&[1, 2]);
    weights.flags.remove(TensorFlags::CONTIGUOUS);
    let factors = tensor_from(&[0.2, 0.2], &[2]);
    let zeros = tensor_cast(&tensor_from(&[-3.0, -8.0], &[2]), DType::I8).unwrap();
    let rows = tensor_from(&[2.0, 3.0, 4.0, -1.0, 0.0, 0.5], &[1, 2, 3]);
    for dtype in [DType::F32, DType::F64] {
        let input = tensor_cast(&rows, dtype).unwrap();
        let scale = tensor_cast(&factors, dtype).unwrap();
        let result = dispatch_quantized_matmul(&input, &weights, &scale, &zeros).unwrap();
        assert_eq!(&result.shape[..3], &[1, 2, 2]);
        assert_eq!(result.dtype, dtype);
        for (index, expected) in [6.0, 12.0, 2.0, 1.5].into_iter().enumerate() {
            assert!((result.get_element_f64(index).unwrap() - expected).abs() < 1e-6);
        }
    }
    let wrong = tensor_from(&[0.2, 0.2], &[2, 1]);
    assert!(dispatch_quantized_matmul(&rows, &weights, &wrong, &zeros).is_none());
    let empty = TensorHandle::zeros(&[3, 0], DType::F64).unwrap();
    let empty_weights = TensorHandle::zeros(&[2, 0], DType::I8).unwrap();
    let result = dispatch_quantized_matmul(&empty, &empty_weights, &factors, &zeros).unwrap();
    assert_eq!(&result.shape[..2], &[3, 2]);
    assert_eq!(result.get_element_f64(5), Some(0.0));
}

#[test]
fn det_of_diagonal_is_product() {
    let d = tensor_from(&[2.0, 0.0, 0.0, 3.0], &[2, 2]);
    assert_eq!(tensor_det(&d), Some(6.0));
}

#[test]
fn trace_of_diagonal_is_sum() {
    let d = tensor_from(&[2.0, 0.0, 0.0, 3.0], &[2, 2]);
    assert_eq!(tensor_trace(&d), Some(5.0));
}

#[test]
fn argmin_finds_smallest() {
    let t = tensor_from(&[3.0, 1.0, 2.0], &[3]);
    let (idx, val) = tensor_argmin(&t, None).expect("argmin");
    assert_eq!(idx, 1);
    assert_eq!(val, 1.0);
}

#[test]
fn l2_norm_pythagorean() {
    let t = tensor_from(&[3.0, 4.0], &[2]);
    let n = tensor_norm(&t, 2).expect("norm");
    assert!((n - 5.0).abs() < 1e-9, "n={}", n);
}

#[test]
fn broadcast_identity_preserves_values() {
    let t = tensor_from(&[1.0, 2.0], &[1, 2]);
    let b = tensor_broadcast(&t, &[1, 2]).expect("identity broadcast");
    assert_eq!(b.get_element_f64(0), Some(1.0));
    assert_eq!(b.get_element_f64(1), Some(2.0));
}

#[test]
fn broadcast_row_tile() {
    let t = tensor_from(&[1.0, 2.0], &[1, 2]);
    let b = tensor_broadcast(&t, &[2, 2]).expect("row tile");
    assert_eq!(b.get_element_f64(0), Some(1.0));
    assert_eq!(b.get_element_f64(1), Some(2.0));
    assert_eq!(b.get_element_f64(2), Some(1.0));
    assert_eq!(b.get_element_f64(3), Some(2.0));
}
