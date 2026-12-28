//! Numeric @abs uses UnaryI even when its operand is a Float.
use super::*;
use verum_vbc::instruction::{BinaryFloatOp, Instruction as I, UnaryIntOp};

#[test]
fn float_meta_call_and_explicit_float_op_have_the_same_magnitude() {
    let ast = Parser::new("fn probe(x: Float) -> Float { @abs(x) }")
        .parse_module()
        .unwrap();
    let source = VbcCodegen::new().compile_module(&ast).unwrap();
    let probe = source.find_function_by_name("probe").unwrap();
    let body = source
        .get_function(probe)
        .unwrap()
        .instructions
        .as_ref()
        .unwrap();
    assert!(
        body.iter().any(|op| matches!(
            op,
            I::UnaryI {
                op: UnaryIntOp::Abs,
                ..
            }
        )),
        "{body:?}"
    );

    let in_place = scalar_probe(
        TypeId::FLOAT,
        2,
        &[
            I::Mov {
                dst: Reg(1),
                src: Reg(0),
            },
            I::UnaryI {
                op: UnaryIntOp::Abs,
                dst: Reg(1),
                src: Reg(1),
            },
            I::Ret { value: Reg(1) },
        ],
    );
    for (route, image) in [
        ("source", source),
        ("in-place", in_place),
        ("explicit", unary_probe(UnaryFloatOp::Abs)),
    ] {
        let id = image.find_function_by_name("probe").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image.clone())).unwrap();
        with_native(&image, |engine| {
            // SAFETY: Each probe above has exactly the ABI (Float) -> Float.
            let native =
                unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> f64>("probe") }
                    .unwrap();
            for x in unary_inputs().chain([-1.25, 1.25]) {
                let input = Value::from_f64(x);
                let output = vm.execute_function_with_args(id, &[input]).unwrap();
                let interpreted = output.try_as_f64().unwrap_or_else(|| {
                    panic!(
                        "{route}: abs({:#x}) returned non-Float {:#x}",
                        input.to_bits(),
                        output.to_bits()
                    )
                });
                check_unary_result("VM", UnaryFloatOp::Abs, x, interpreted, x.abs());
                assert!(interpreted.is_sign_positive(), "{route}: VM abs({x:?})");
                // SAFETY: The argument matches the ABI and the engine is live.
                let actual = unsafe { native.call(x) };
                assert_eq!(actual.to_bits(), x.abs().to_bits(), "{route}: abs({x:?})");
            }
        });
    }
}

#[test]
fn a_later_float_use_does_not_change_integer_abs() {
    // A whole-function scan sees r1 as a floating register. Its reaching
    // value at abs is the result of an integer conversion.
    let body = [
        I::CvtToI {
            dst: Reg(1),
            src: Reg(0),
        },
        I::UnaryI {
            op: UnaryIntOp::Abs,
            dst: Reg(1),
            src: Reg(1),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(1),
            a: Reg(0),
            b: Reg(0),
        },
        I::Ret { value: Reg(2) },
    ];
    check_dynamic_conversions(
        scalar_probe(TypeId::INT, 3, &body),
        &[(-43.5, 43), (45.5, 45), (i64::MIN as f64, i64::MIN)],
    );
}
