#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

use verum_common::Text;
use verum_vbc::{
    bytecode::encode_instructions_with_fixup,
    deserialize::deserialize_module_validated,
    instruction::{
        BinaryIntOp, CbgrSubOpcode, CompareOp, CubicalSubOpcode as Cubical, Instruction as Op, Reg,
    },
    module::{Constant, FunctionDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

#[test]
fn published_interval_algebra_executes_in_a_native_program() {
    let source = stdlib_client::module(
        include_str!("../../verum_vbc/tests/fixtures/cubical_interval.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/cubical_interval.vr"),
    );
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [source, wire] {
        source_image::run_module(module, |_| {});
    }
}

fn image(body: &[Op]) -> VbcModule {
    image_with_constants(body, &[])
}

fn image_with_constants(body: &[Op], constants: &[Constant]) -> VbcModule {
    let mut module = VbcModule::new("cubical_graph".into());
    module.constants.extend_from_slice(constants);
    module.header.constant_pool_count = module.constants.len() as u32;
    let mut main = FunctionDescriptor::new(module.intern_string("main"));
    main.register_count = 8;
    main.return_type = TypeRef::Concrete(TypeId::INT);
    main.bytecode_length = encode_instructions_with_fixup(body, &mut module.bytecode) as u32;
    main.instructions = Some(body.to_vec());
    module.add_function(main);
    deserialize_module_validated(&serialize_module(&module).expect("encode graph"))
        .expect("admit graph")
}

#[test]
fn nested_constant_path_carries_the_whole_point_after_wire_reload() {
    let refl = |dst, src| Op::CubicalExtended {
        sub_op: Cubical::PathRefl.to_byte(),
        dst: Reg(dst),
        args: vec![Reg(src)],
    };
    for point in [
        Constant::Int(73),
        Constant::Int128 {
            raw: (1_u128 << 90) + 73,
            signed: false,
        },
    ] {
        let module = image_with_constants(
            &[
                Op::LoadK {
                    dst: Reg(0),
                    const_id: 0,
                },
                refl(1, 0),
                refl(2, 1),
                Op::CmpI {
                    op: CompareOp::Ne,
                    dst: Reg(3),
                    a: Reg(2),
                    b: Reg(0),
                },
                Op::JmpIf {
                    cond: Reg(3),
                    offset: 3,
                },
                Op::LoadI {
                    dst: Reg(4),
                    value: 73,
                },
                Op::Ret { value: Reg(4) },
                Op::LoadI {
                    dst: Reg(4),
                    value: 9,
                },
                Op::Ret { value: Reg(4) },
            ],
            &[point],
        );
        source_image::run_module(module, |_| {});
    }
}

#[test]
fn projection_retains_the_high_bits_and_the_width_of_subsequent_narrow_values() {
    let module = image_with_constants(
        &[
            Op::CubicalExtended {
                sub_op: Cubical::IntervalI0.to_byte(),
                dst: Reg(0),
                args: vec![],
            },
            Op::LoadK {
                dst: Reg(1),
                const_id: 0,
            },
            empty(2, 0, 1),
            project(3, 2),
            Op::CmpI {
                op: CompareOp::Ne,
                dst: Reg(4),
                a: Reg(3),
                b: Reg(1),
            },
            Op::JmpIf {
                cond: Reg(4),
                offset: 9,
            },
            Op::LoadI {
                dst: Reg(1),
                value: -1,
            },
            empty(2, 0, 1),
            project(3, 2),
            Op::LoadI {
                dst: Reg(5),
                value: 0,
            },
            Op::CmpI {
                op: CompareOp::Ge,
                dst: Reg(4),
                a: Reg(3),
                b: Reg(5),
            },
            Op::JmpIf {
                cond: Reg(4),
                offset: 3,
            },
            Op::LoadI {
                dst: Reg(6),
                value: 73,
            },
            Op::Ret { value: Reg(6) },
            Op::LoadI {
                dst: Reg(6),
                value: 9,
            },
            Op::Ret { value: Reg(6) },
        ],
        &[Constant::Int128 {
            raw: (1_u128 << 90) + 73,
            signed: false,
        }],
    );
    source_image::run_module(module, |_| {});
}

fn empty(dst: u16, face: u16, base: u16) -> Op {
    Op::CubicalExtended {
        sub_op: Cubical::GlueEmpty.to_byte(),
        dst: Reg(dst),
        args: vec![Reg(face), Reg(base)],
    }
}

fn project(dst: u16, graph: u16) -> Op {
    Op::CubicalExtended {
        sub_op: Cubical::Unglue.to_byte(),
        dst: Reg(dst),
        args: vec![Reg(graph)],
    }
}

#[test]
fn nested_graphs_retain_their_bases_across_register_reuse_and_multiple_projections() {
    let module = image(&[
        Op::CubicalExtended {
            sub_op: Cubical::IntervalI0.to_byte(),
            dst: Reg(0),
            args: vec![],
        },
        Op::LoadI {
            dst: Reg(1),
            value: 36,
        },
        empty(2, 0, 1),
        empty(3, 0, 2),
        Op::LoadI {
            dst: Reg(1),
            value: 1,
        },
        empty(2, 0, 1),
        project(4, 3),
        project(5, 4),
        project(4, 4),
        project(2, 2),
        Op::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(6),
            a: Reg(5),
            b: Reg(4),
        },
        Op::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(7),
            a: Reg(6),
            b: Reg(2),
        },
        Op::Ret { value: Reg(7) },
    ]);
    source_image::run_module(module, |_| {});
}

fn refuses(body: &[Op], reason: &str) {
    let output = source_image::execute_module(image(body), |_| {});
    let error = Text::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && error.contains(reason),
        "{} {error}",
        output.status
    );
}

#[test]
fn native_cubical_endpoints_compare_before_narrowing() {
    // Pass a wide i1 through reversal and then use the resulting i0 to form Glue.
    // The same low word with any high bit set must fail at reversal, not at Glue.
    for (point, reason) in [
        (1, None),
        (
            (1_u128 << 64) | 1,
            Some("invalid cubical interval coordinate"),
        ),
        (1_u128 << 64, Some("invalid cubical interval coordinate")),
    ] {
        let module = image_with_constants(
            &[
                Op::LoadK {
                    dst: Reg(0),
                    const_id: 0,
                },
                Op::CubicalExtended {
                    sub_op: Cubical::IntervalRev.to_byte(),
                    dst: Reg(1),
                    args: [Reg(0)].into_iter().collect(),
                },
                Op::LoadI {
                    dst: Reg(2),
                    value: 73,
                },
                empty(3, 1, 2),
                project(4, 3),
                Op::Ret { value: Reg(4) },
            ],
            &[Constant::Int128 {
                raw: point,
                signed: false,
            }],
        );
        if let Some(message) = reason {
            let output = source_image::execute_module(module, |_| {});
            let error = Text::from_utf8_lossy(&output.stderr);
            assert!(
                !output.status.success() && error.contains(message),
                "{} {error}",
                output.status
            );
        } else {
            source_image::run_module(module, |_| {});
        }
    }
}

#[test]
fn empty_graph_requires_i0_and_rejects_boolean_false() {
    for face in [
        Op::CubicalExtended {
            sub_op: Cubical::IntervalI1.to_byte(),
            dst: Reg(0),
            args: vec![],
        },
        Op::LoadFalse { dst: Reg(0) },
    ] {
        refuses(
            &[
                face,
                Op::LoadI {
                    dst: Reg(1),
                    value: 73,
                },
                empty(2, 0, 1),
                project(3, 2),
                Op::Ret { value: Reg(3) },
            ],
            "GlueEmpty requires the empty face i0",
        );
    }
}

#[test]
fn unglue_rejects_unissued_addresses_and_live_non_graph_allocations() {
    for candidate in [
        Op::LoadI {
            dst: Reg(2),
            value: 0,
        },
        Op::LoadI {
            dst: Reg(2),
            value: 0x1234_0000,
        },
        Op::CbgrExtended {
            sub_op: CbgrSubOpcode::AllocateUser.to_byte(),
            operands: vec![2, 0, 1],
        },
    ] {
        refuses(
            &[
                Op::LoadI {
                    dst: Reg(0),
                    // Large enough for the entire graph. A size-only check
                    // would mistake this live ordinary allocation for Glue.
                    value: 32,
                },
                Op::LoadI {
                    dst: Reg(1),
                    value: 16,
                },
                candidate,
                project(3, 2),
                Op::Ret { value: Reg(3) },
            ],
            "Unglue requires a live Glue graph",
        );
    }
}
