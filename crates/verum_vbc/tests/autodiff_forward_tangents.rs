use verum_vbc::instruction::TensorBinaryOp;
use verum_vbc::interpreter::autodiff::{GradMode, GradientTape, TapeOp};
use verum_vbc::interpreter::tensor::{DType, TensorHandle, tensor_binop, tensor_from_slice};

fn direction(
    op: TapeOp,
    lhs: TensorHandle,
    rhs: TensorHandle,
    dlhs: Option<TensorHandle>,
    drhs: Option<TensorHandle>,
) -> TensorHandle {
    let binary = match op {
        TapeOp::Add => TensorBinaryOp::Add,
        TapeOp::Sub => TensorBinaryOp::Sub,
        _ => unreachable!(),
    };
    let result = tensor_binop(&lhs, &rhs, binary).unwrap();
    let mut tape = GradientTape::new();
    tape.begin_scope(GradMode::Forward).unwrap();
    let lhs = tape.track_tensor(lhs).unwrap();
    let rhs = tape.track_tensor(rhs).unwrap();
    let out = tape.track_tensor(result).unwrap();
    tape.record_op(op, &[lhs, rhs], out, Default::default())
        .unwrap();
    if let Some(tangent) = dlhs {
        tape.set_input_tangent(lhs, tangent).unwrap();
    }
    if let Some(tangent) = drhs {
        tape.set_input_tangent(rhs, tangent).unwrap();
    }
    tape.backward().unwrap();
    tape.get_tangent(out)
        .expect("the seeded operand reaches the output")
        .clone()
}

fn scalar(value: f64) -> TensorHandle {
    TensorHandle::full(&[], DType::F64, value).unwrap()
}

#[test]
fn addition_and_subtraction_accept_either_seed() {
    for (lhs, rhs, sum, difference) in [
        (None, Some(-2.0), -2.0, 2.0),
        (None, Some(3.0), 3.0, -3.0),
        (Some(1.5), None, 1.5, 1.5),
        (Some(-1.0), Some(3.0), 2.0, -4.0),
        (None, Some(0.0), 0.0, 0.0),
    ] {
        for (op, expected) in [(TapeOp::Add, sum), (TapeOp::Sub, difference)] {
            let actual = direction(
                op,
                scalar(7.0),
                scalar(3.0),
                lhs.map(scalar),
                rhs.map(scalar),
            );
            assert_eq!(actual.get_scalar_f64(), Some(expected));
        }
    }
}

#[test]
fn partial_tangents_broadcast_to_both_primal_axes() {
    let column = tensor_from_slice(&[4.0, 5.0], &[2, 1], DType::F64).unwrap();
    let row = tensor_from_slice(&[6.0, 7.0, 8.0], &[1, 3], DType::F64).unwrap();
    let drow = tensor_from_slice(&[0.25, -1.5, 2.0], &[1, 3], DType::F64).unwrap();
    let dcol = tensor_from_slice(&[-2.0, 1.5], &[2, 1], DType::F64).unwrap();
    for (dlhs, drhs, op, expected) in [
        (
            None,
            Some(drow.clone()),
            TapeOp::Add,
            [0.25, -1.5, 2.0, 0.25, -1.5, 2.0],
        ),
        (
            None,
            Some(drow),
            TapeOp::Sub,
            [-0.25, 1.5, -2.0, -0.25, 1.5, -2.0],
        ),
        (
            Some(dcol),
            None,
            TapeOp::Sub,
            [-2.0, -2.0, -2.0, 1.5, 1.5, 1.5],
        ),
    ] {
        let actual = direction(op, column.clone(), row.clone(), dlhs, drhs);
        assert_eq!(&actual.shape[..actual.ndim as usize], &[2, 3]);
        for (index, value) in expected.into_iter().enumerate() {
            assert_eq!(actual.get_element_f64(index), Some(value));
        }
    }
}
