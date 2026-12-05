//! Exact curvature of the scalar operations reached by a recorded callback.
use super::autodiff::{GradScope, TapeOp, TensorId};
use verum_common::List;

#[derive(Clone, Copy, Default)]
struct Partials {
    a: f64,
    b: f64,
    aa: f64,
    ab: f64,
    bb: f64,
}

impl Partials {
    fn unary(first: f64, second: f64) -> Self {
        Self {
            a: first,
            aa: second,
            ..Self::default()
        }
    }

    fn at(op: TapeOp, left: f64, right: f64, value: f64) -> Option<Self> {
        if !left.is_finite() || !right.is_finite() || !value.is_finite() {
            return None;
        }
        let partials = match op {
            TapeOp::Add => Self {
                a: 1.0,
                b: 1.0,
                ..Self::default()
            },
            TapeOp::Sub => Self {
                a: 1.0,
                b: -1.0,
                ..Self::default()
            },
            TapeOp::Mul => Self {
                a: right,
                b: left,
                ab: 1.0,
                ..Self::default()
            },
            TapeOp::Div => {
                let inverse = right.recip();
                Self {
                    a: inverse,
                    b: -value * inverse,
                    aa: 0.0,
                    ab: -inverse * inverse,
                    bb: 2.0 * value * inverse * inverse,
                }
            }
            TapeOp::Neg => Self::unary(-1.0, 0.0),
            TapeOp::Exp => Self::unary(value, value),
            TapeOp::Log => Self::unary(left.recip(), -left.recip().powi(2)),
            TapeOp::Sqrt => Self::unary(0.5 / value, -0.25 / (value * value * value)),
            TapeOp::Sin => Self::unary(left.cos(), -value),
            TapeOp::Cos => Self::unary(-left.sin(), -value),
            TapeOp::Tan => {
                let slope = 1.0 + value * value;
                Self::unary(slope, 2.0 * value * slope)
            }
            TapeOp::Tanh => {
                let slope = 1.0 - value * value;
                Self::unary(slope, -2.0 * value * slope)
            }
            TapeOp::Sinh => Self::unary(left.cosh(), value),
            TapeOp::Cosh => Self::unary(left.sinh(), value),
            TapeOp::Abs if left != 0.0 => Self::unary(left.signum(), 0.0),
            TapeOp::Atanh => {
                let slope = (1.0 - left * left).recip();
                Self::unary(slope, 2.0 * left * slope * slope)
            }
            TapeOp::Sigmoid => {
                let slope = value * (1.0 - value);
                Self::unary(slope, slope * (1.0 - 2.0 * value))
            }
            _ => return None,
        };
        [
            partials.a,
            partials.b,
            partials.aa,
            partials.ab,
            partials.bb,
        ]
        .into_iter()
        .all(f64::is_finite)
        .then_some(partials)
    }
}

pub(super) fn supports_second_order(op: TapeOp, a: f64, b: f64, output: f64) -> bool {
    Partials::at(op, a, b, output).is_some()
}

struct LocalOperation {
    left: usize,
    right: usize,
    output: usize,
    rule: Partials,
}

fn zeroed(len: usize) -> Result<List<f64>, &'static str> {
    let bytes = len
        .checked_mul(size_of::<f64>())
        .ok_or("Hessian storage size overflow")?;
    if bytes > verum_common::layout::MAX_ALLOCATION_SIZE {
        return Err("Hessian storage exceeds the allocation limit");
    }
    let mut values = List::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| "cannot allocate Hessian storage")?;
    values.resize(len, 0.0);
    Ok(values)
}

/// One primal tape, one adjoint pass, and one directional pass per input. This
/// yields the Hessian of the path actually taken, including repeated uses of an input.
pub(super) fn dense_hessian(
    scope: &GradScope,
    output: Option<TensorId>,
) -> Result<List<f64>, &'static str> {
    differentiate(scope, output, None)
}

pub(super) fn differentiate(
    scope: &GradScope,
    output: Option<TensorId>,
    direction: Option<&[f64]>,
) -> Result<List<f64>, &'static str> {
    let dimensions = scope.wrt.len();
    if direction.is_some_and(|d| d.len() != dimensions) {
        return Err("expected one Hessian direction per input coordinate");
    }
    let rows = if direction.is_some() { 1 } else { dimensions };
    let mut result = zeroed(
        rows.checked_mul(dimensions)
            .ok_or("Hessian matrix size overflow")?,
    )?;
    let Some(output) = output.filter(|id| !scope.stopped.contains(id)) else {
        return Ok(result);
    };
    let n = scope.tensors.len();
    // One unused slot supplies the zero contribution for a unary operator's second argument.
    let mut adjoint = zeroed(n + 1)?;
    let mut tangent = zeroed(n + 1)?;
    let mut directional_adjoint = zeroed(n + 1)?;
    let scalar = |id: TensorId| {
        scope
            .tensors
            .get(&id)
            .and_then(|v| v.get_scalar_f64())
            .ok_or("Hessian operation requires a recorded Float")
    };
    let index = |id: TensorId| {
        let i = id.0 as usize;
        if i < n {
            Ok(i)
        } else {
            Err("invalid Hessian node identity")
        }
    };
    let mut ops = List::with_capacity(scope.tape.len());
    for entry in &scope.tape {
        if scope.stopped.contains(&entry.output) {
            continue;
        }
        let (left, right, right_value) = match entry.inputs.as_slice() {
            [a] => (*a, n, 0.0),
            [a, b] => (*a, index(*b)?, scalar(*b)?),
            _ => return Err("no second-order rule for this operation"),
        };
        let rule = Partials::at(entry.op, scalar(left)?, right_value, scalar(entry.output)?)
            .ok_or("no second-order rule for this operation at the supplied point")?;
        ops.push(LocalOperation {
            left: index(left)?,
            right,
            output: index(entry.output)?,
            rule,
        });
    }
    adjoint[index(output)?] = 1.0;
    for op in ops.iter().rev() {
        let weight = adjoint[op.output];
        if weight != 0.0 {
            adjoint[op.left] += weight * op.rule.a;
            adjoint[op.right] += weight * op.rule.b;
        }
    }
    for row in 0..rows {
        tangent.fill(0.0);
        directional_adjoint.fill(0.0);
        if let Some(components) = direction {
            for (seed, component) in scope.wrt.iter().zip(components) {
                if !scope.stopped.contains(seed) {
                    tangent[index(*seed)?] = *component;
                }
            }
        } else {
            let seed = scope.wrt[row];
            if scope.stopped.contains(&seed) {
                continue;
            }
            tangent[index(seed)?] = 1.0;
        }
        for op in &ops {
            tangent[op.output] = op.rule.a * tangent[op.left] + op.rule.b * tangent[op.right];
        }
        for op in ops.iter().rev() {
            let first = directional_adjoint[op.output];
            let weight = adjoint[op.output];
            if first == 0.0 && weight == 0.0 {
                continue;
            }
            let da = tangent[op.left];
            let db = tangent[op.right];
            directional_adjoint[op.left] +=
                first * op.rule.a + weight * (op.rule.aa * da + op.rule.ab * db);
            directional_adjoint[op.right] +=
                first * op.rule.b + weight * (op.rule.ab * da + op.rule.bb * db);
        }
        for (col, input) in scope.wrt.iter().enumerate() {
            if !scope.stopped.contains(input) {
                result[row * dimensions + col] = directional_adjoint[index(*input)?];
            }
        }
    }
    Ok(result)
}
