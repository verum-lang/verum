//! T6711. A variant payload and a later value can share a VBC register.
use super::*;
use verum_common::layout::{VALUE_SLOT_SIZE, VARIANT_PAYLOAD_OFFSET, VARIANT_TAG_OFFSET};
use verum_vbc::instruction::{BinaryFloatOp, BinaryIntOp, Instruction as I};

enum Extraction {
    Separate,
    InPlace,
    ReuseAfterCopy,
}

fn payload_probe(ty: TypeId, extraction: Extraction, tail: &[I]) -> VbcModule {
    let dst = match extraction {
        Extraction::InPlace => Reg(0),
        Extraction::Separate | Extraction::ReuseAfterCopy => Reg(1),
    };
    let mut code = List::new();
    code.push(I::GetVariantData {
        dst,
        variant: Reg(0),
        field: 0,
    });
    code.push(I::Mov {
        dst: Reg(2),
        src: dst,
    });
    if matches!(extraction, Extraction::ReuseAfterCopy) {
        code.push(I::LoadI {
            dst: Reg(0),
            value: 0,
        });
    }
    code.extend_from_slice(tail);
    scalar_probe_with_input(
        TypeRef::Instantiated {
            base: TypeId::MAYBE,
            args: List::from_single(TypeRef::Concrete(ty)).into(),
        },
        ty,
        6,
        &code,
    )
}

const FIELD: usize = (VARIANT_PAYLOAD_OFFSET / VALUE_SLOT_SIZE) as usize;

fn some(bits: u64) -> [u64; FIELD + 1] {
    let mut slots = [0; FIELD + 1];
    slots[0] = u64::from(TypeId::MAYBE.0);
    slots[(VARIANT_TAG_OFFSET / VALUE_SLOT_SIZE) as usize] = 1;
    slots[FIELD] = bits;
    slots
}

#[test]
fn later_float_destination_cannot_retype_an_integer_variant_index() {
    // Multiply the unboxed row by a stride before r2 is reused as an
    // unrelated Float. Interpreting the integer bits as doubles makes
    // both operands subnormal and their product zero for small rows.
    let module = payload_probe(
        TypeId::INT,
        Extraction::Separate,
        &[
            I::LoadI {
                dst: Reg(3),
                value: 7,
            },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(4),
                a: Reg(2),
                b: Reg(3),
            },
            I::CvtIF {
                dst: Reg(5),
                src: Reg(3),
            },
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(2),
                a: Reg(5),
                b: Reg(5),
            },
            I::Ret { value: Reg(4) },
        ],
    );
    with_native(&module, |engine| {
        // SAFETY: The lowered Maybe argument is an i64 handle, result Int is i64.
        let probe =
            unsafe { engine.get_function::<unsafe extern "C" fn(u64) -> i64>("probe") }.unwrap();
        for row in [0_i64, 1, 2, 6, 257, -4] {
            let storage = some(row as u64);
            // SAFETY: The aligned variant, including the tag and entire first
            // payload word, remains live during this read-only call.
            let stride = unsafe { probe.call(storage.as_ptr() as u64) };
            assert_eq!(stride, row * 7, "row {row}");
        }
    });
}

#[test]
fn live_float_payload_reaches_generic_multiply_through_a_move() {
    // This time r2 is genuinely read as Float in its current lifetime.
    // BinaryI is also used for generic multiplication of two Float values.
    let module = payload_probe(
        TypeId::FLOAT,
        Extraction::Separate,
        &[
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(4),
                a: Reg(2),
                b: Reg(2),
            },
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(5),
                a: Reg(4),
                b: Reg(2),
            },
            I::Ret { value: Reg(5) },
        ],
    );
    with_native(&module, |engine| {
        // SAFETY: The lowered Maybe argument is an i64 handle, result Float is f64.
        let probe =
            unsafe { engine.get_function::<unsafe extern "C" fn(u64) -> f64>("probe") }.unwrap();
        for x in [-2.5_f64, -0.125, 0.0, 1.25, 7.0] {
            let storage = some(x.to_bits());
            // SAFETY: See the integer probe. The same slot now stores Float bits.
            let actual = unsafe { probe.call(storage.as_ptr() as u64) };
            assert_eq!(actual.to_bits(), (x * x + x).to_bits(), "x = {x}");
        }
    });
}

#[test]
fn sibling_float_branch_cannot_retype_an_integer_variant_index() {
    check_sibling_float_branch(Extraction::Separate);
}

#[test]
fn in_place_extraction_reads_the_parameter_before_replacing_it() {
    check_sibling_float_branch(Extraction::InPlace);
}

#[test]
fn overwriting_the_parameter_cannot_retype_an_earlier_payload_copy() {
    check_sibling_float_branch(Extraction::ReuseAfterCopy);
}

fn check_sibling_float_branch(extraction: Extraction) {
    use verum_vbc::instruction::{CompareOp, FloatToIntMode};

    // The fallthrough arm computes and returns a Float sum, converted
    // to Int. Its definition of r2 cannot reach the other arm's multiply.
    let module = payload_probe(
        TypeId::INT,
        extraction,
        &[
            I::LoadI {
                dst: Reg(3),
                value: 7,
            },
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(4),
                a: Reg(2),
                b: Reg(3),
            },
            I::JmpNot {
                cond: Reg(4),
                offset: 5,
            },
            I::CvtIF {
                dst: Reg(5),
                src: Reg(3),
            },
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(2),
                a: Reg(5),
                b: Reg(5),
            },
            I::CvtFI {
                mode: FloatToIntMode::Trunc,
                dst: Reg(5),
                src: Reg(2),
            },
            I::Ret { value: Reg(5) },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(4),
                a: Reg(2),
                b: Reg(3),
            },
            I::Ret { value: Reg(4) },
        ],
    );
    with_native(&module, |engine| {
        // SAFETY: The lowered Maybe argument is an i64 handle, result Int is i64.
        let probe =
            unsafe { engine.get_function::<unsafe extern "C" fn(u64) -> i64>("probe") }.unwrap();
        for (row, expected) in [(7_i64, 14), (6, 42), (2, 14), (-4, -28)] {
            let storage = some(row as u64);
            // SAFETY: The complete aligned variant remains live throughout
            // the call. Only the first payload word is read.
            let actual = unsafe { probe.call(storage.as_ptr() as u64) };
            assert_eq!(actual, expected, "row {row}");
        }
    });
}
