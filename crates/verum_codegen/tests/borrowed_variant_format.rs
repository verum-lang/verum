//! T6692. Observe the selected tag independently from the decimal payload.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction as I, Reg, TypeRef,
    bytecode::decode_instructions,
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    encoding::decode_reg,
    instruction::TextSubOpcode,
    serialize::serialize_module,
    types::{CbgrTier, Mutability, TypeId},
};

const RENDER: &str = r#"
    type Packet is Single { amount: Int } | Double { low: Int, high: Int } | Empty;
    fn probe_render(item: &Packet) -> Text {
        match item {
            Packet.Single { amount } => f"single={amount}",
            Packet.Double { low, high } => f"double={low}/{high}",
            Packet.Empty => "empty",
        }
    }
"#;

const DIRECT: &str = r#"
    fn main() -> Int {
        let one = Packet.Single { amount: 37 };
        let two = Packet.Double { low: -41, high: 83 };
        let none = Packet.Empty;
        print(probe_render(&one));
        print(probe_render(&two));
        print(probe_render(&none));
        73
    }
"#;

const PROJECTED: &str = r#"
    type Envelope is Ready(Packet) | Missing;
    fn probe_forward(input: Envelope) -> Text {
        match input {
            Envelope.Ready(packet) => probe_render(&packet),
            Envelope.Missing => "missing",
        }
    }
    fn main() -> Int {
        let one = Packet.Single { amount: 37 };
        let two = Packet.Double { low: -41, high: 83 };
        let none = Packet.Empty;
        print(probe_forward(Envelope.Ready(one)));
        print(probe_forward(Envelope.Ready(two)));
        print(probe_forward(Envelope.Ready(none)));
        73
    }
"#;

fn decimal(op: &I) -> Option<(Reg, Reg)> {
    let I::TextExtended { sub_op, operands } = op else {
        return None;
    };
    if *sub_op != TextSubOpcode::IntToText as u8 {
        return None;
    }
    let mut cursor = 0;
    let dst = decode_reg(operands, &mut cursor).expect("text destination");
    let src = decode_reg(operands, &mut cursor).expect("decimal source");
    assert_eq!(cursor, operands.len());
    Some((dst, src))
}

// The straight-line arm must format the number *read from* its own field.
// Never let a preceding conversion or a recycled register supply the proof.
fn field_of(prefix: &[I], mut input: Reg) -> Option<u32> {
    for op in prefix.iter().rev() {
        match op {
            I::GetVariantDataRef { dst, field, .. } if *dst == input => return Some(*field),
            I::Mov { dst, src } if *dst == input => input = *src,
            I::Mov { dst, .. }
            | I::LoadK { dst, .. }
            | I::GetVariantDataRef { dst, .. }
            | I::Concat { dst, .. }
            | I::Deref { dst, .. }
            | I::CloneTyped { dst, .. }
            | I::ToString { dst, .. }
                if *dst != input => {}
            I::DropTyped { src, .. } if *src != input => {}
            I::ChkRef { .. } | I::Nop => {}
            _ if decimal(op).is_some_and(|(dst, _)| dst != input) => {}
            _ => return None,
        }
    }
    None
}

// Scalar storage may copy an owned Int. A pure observation may consume the
// load directly. Neither an unrelated clone nor a different type is evidence.
fn decimal_read<'a>(prefix: &'a [I], number: Reg) -> Option<(&'a [I], Reg)> {
    let (input, before) = match prefix.split_last()? {
        (
            I::CloneTyped {
                dst,
                src,
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            before,
        ) if *dst == number => (*src, before),
        _ => (number, prefix),
    };
    let (I::Deref { dst, ref_reg }, before) = before.split_last()? else {
        return None;
    };
    (*dst == input && *dst != *ref_reg).then_some((before, *ref_reg))
}

fn exercise_images(wire: verum_vbc::VbcModule, expected: &[u8]) {
    let entry = wire.find_function_by_name("main").unwrap();
    let mut vm =
        verum_vbc::interpreter::Interpreter::try_new_validated(wire.clone().into()).unwrap();
    vm.state.enable_output_capture();
    vm.run_global_ctors().unwrap();
    let value = vm.execute_function(entry).expect("execute VBC1");
    assert_eq!(value.try_as_i64(), Some(73));
    assert_eq!(vm.state.get_stderr(), "");
    assert_eq!(vm.state.get_stdout().as_bytes(), expected, "VM payload");
    drop(vm);
    let run = source_image::execute_module(wire, |_| {});
    let actual = Text::from_utf8_lossy(&run.stdout);
    assert_eq!(run.status.code(), Some(73), "{run:?}");
    assert!(run.stderr.is_empty(), "{run:?}");
    let tags: List<_> = actual
        .as_str()
        .lines()
        .map(|line| line.split('=').next().unwrap())
        .collect();
    assert_eq!(
        tags.as_slice(),
        ["single", "double", "empty"],
        "variant selection: {actual}"
    );
    assert_eq!(run.stdout.as_slice(), expected, "native payload: {actual}");
}

fn exercise(caller: &str, grant: &str, tier: CbgrTier, mutability: Mutability) {
    let render_source = RENDER.replace("&Packet", &format!("{grant}Packet"));
    let source = format!("{render_source}\n{caller}");
    let ast = Parser::new(&source).parse_module().expect("parse source");
    let original = VbcCodegen::new().compile_module(&ast).expect("source VBC");
    let bytes = serialize_module(&original).expect("serialize module");
    assert_eq!(&bytes[..4], b"VBC1");
    let wire = deserialize_module_validated(&bytes).expect("admit VBC1");
    verum_vbc::validate::validate_module(&wire).expect("validate VBC1");
    let render = wire
        .get_function(wire.find_function_by_name("probe_render").unwrap())
        .unwrap();
    assert!(matches!(
        render.semantic_parameter_types(),
        Some([Some(TypeRef::Reference {
            mutability: emitted,
            tier: actual,
            ..
        })]) if *actual == tier && *emitted == mutability
    ));
    let start = render.bytecode_offset as usize;
    let ops = decode_instructions(&wire.bytecode[start..start + render.bytecode_length as usize])
        .expect("decode serialized render");
    let mut fields = List::new();
    for (pc, op) in ops.iter().enumerate() {
        let Some((_, number)) = decimal(op) else {
            continue;
        };
        let Some((before, input)) = decimal_read(&ops[..pc], number) else {
            panic!("no read before decimal conversion at {pc}: {ops:#?}");
        };
        let checked = matches!(before.last(), Some(I::ChkRef { ref_reg }) if *ref_reg == input);
        assert_eq!(checked, tier == CbgrTier::Tier0, "{ops:#?}");
        fields.push(field_of(before, input));
    }
    assert_eq!(fields.as_slice(), [Some(0), Some(0), Some(1)], "{ops:#?}");
    exercise_images(wire, b"single=37\ndouble=-41/83\nempty\n");
}

#[test]
fn local_variants_select_their_arm_and_print_each_borrowed_integer() {
    exercise(DIRECT, "&", CbgrTier::Tier0, Mutability::Immutable);
}

#[test]
fn projected_variants_select_their_arm_and_print_each_borrowed_integer() {
    exercise(PROJECTED, "&", CbgrTier::Tier0, Mutability::Immutable);
}

#[test]
fn exclusive_grant_allows_reading_both_payloads() {
    let caller = DIRECT.replace("let ", "let mut ").replace('&', "&mut ");
    exercise(&caller, "&mut ", CbgrTier::Tier0, Mutability::Mutable);
}

#[test]
fn checked_grants_read_without_dynamic_validation() {
    let shared = DIRECT.replace('&', "&checked ");
    exercise(&shared, "&checked ", CbgrTier::Tier1, Mutability::Immutable);
    let exclusive = DIRECT
        .replace("let ", "let mut ")
        .replace('&', "&checked mut ");
    exercise(
        &exclusive,
        "&checked mut ",
        CbgrTier::Tier1,
        Mutability::Mutable,
    );
}

#[test]
fn field_order_and_a_neighboring_text_do_not_change_zero_or_signed_decimal_reads() {
    let source = r#"
        type Packet is Single { amount: Int } | Double { name: Text, low: Int, high: Int } | Empty;
        fn probe_render(item: &checked Packet) -> Text {
            match item {
                Packet.Single { amount } => f"single={amount}",
                Packet.Double { high: right, low: left, name } => f"double={left}/{right}",
                Packet.Empty => "empty",
            }
        }
        fn main() -> Int {
            let one = Packet.Single { amount: 0 };
            let two = Packet.Double { name: "adjacent", low: -41, high: 83 };
            let none = Packet.Empty;
            print(probe_render(&checked one));
            print(probe_render(&checked two));
            print(probe_render(&checked none));
            73
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    exercise_images(wire, b"single=0\ndouble=-41/83\nempty\n");
}

#[test]
fn shadowing_a_borrowed_payload_does_not_load_through_a_number() {
    let body = RENDER.replace(
        r#"f"single={amount}""#,
        r#"{ let amount: Int = 31; f"single={amount}" }"#,
    );
    assert_ne!(body, RENDER);
    let source = format!("{body}\n{DIRECT}");
    let ast = Parser::new(&source)
        .parse_module()
        .expect("parse shadowing");
    let original = VbcCodegen::new().compile_module(&ast).expect("source VBC");
    let bytes = serialize_module(&original).unwrap();
    let wire = deserialize_module_validated(&bytes).unwrap();
    exercise_images(wire, b"single=31\ndouble=-41/83\nempty\n");
}

fn specialized_render(parameter: &str) -> List<I> {
    // The declaration and the binding name are identical for all specializations.
    // The owner type decides whether this projection contains a signed Int.
    let source = format!(
        r#"
            type Packet<T> is Single {{ amount: T }} | Empty;
            fn probe_render(item: &Packet<{parameter}>) -> Text {{
                match item {{
                    Packet.Single {{ amount }} => f"single={{amount}}",
                    Packet.Empty => "empty",
                }}
            }}
            fn main() -> Int {{ 0 }}
        "#
    );
    render_instructions(&source)
}

fn render_instructions(source: &str) -> List<I> {
    let ast = Parser::new(source)
        .parse_module()
        .expect("parse parameterized sum");
    let module = VbcCodegen::new()
        .compile_module(&ast)
        .expect("compile parameterized sum");
    let bytes = serialize_module(&module).unwrap();
    assert_eq!(&bytes[..4], b"VBC1");
    let wire = deserialize_module_validated(&bytes).unwrap();
    let render = wire
        .get_function(wire.find_function_by_name("probe_render").unwrap())
        .unwrap();
    let start = render.bytecode_offset as usize;
    decode_instructions(&wire.bytecode[start..start + render.bytecode_length as usize])
        .unwrap()
        .into_iter()
        .collect()
}

#[test]
fn same_named_generic_variants_use_their_own_tag_field_and_witness() {
    const LEFT: &str =
        "type Left<T> is Ready { amount: T, foreign_only: Int, marker: Int } | Empty;";
    const RIGHT: &str = "type Right<T> is Empty | Ready { marker: Int, amount: T };";
    const RECORD: &str = "type Ready is { amount: Int, foreign_only: Int, marker: Bool };";
    for declarations in [[LEFT, RIGHT, RECORD], [RECORD, RIGHT, LEFT]] {
        let head = declarations.join("\n");
        for (owner, tag, slot) in [("Right", 1, 1), ("Left", 0, 0)] {
            for ty in ["Int", "Bool", "&Int"] {
                let source = format!(
                    r#"
                   {head}
                   fn probe_render(item: &{owner}<{ty}>) -> Text {{
                       match item {{
                           {owner}.Ready {{ amount: n, .. }} => f"{{n}}",
                           {owner}.Empty => "",
                       }}
                   }}
                   fn main() -> Int {{ 0 }}
                "#
                );
                let ops = render_instructions(&source);
                let tested = ops.iter().find_map(|op| match op {
                    I::IsVar {
                        value: Reg(0), tag, ..
                    } => Some(*tag),
                    _ => None,
                });
                assert_eq!(tested, Some(tag), "{source}: {ops:#?}");
                let projections: List<_> = ops
                    .iter()
                    .filter_map(|op| match op {
                        I::GetVariantDataRef { field, .. } => Some(*field),
                        _ => None,
                    })
                    .collect();
                assert_eq!(projections.as_slice(), [slot], "{source}: {ops:#?}");
                let reads: List<_> = ops
                    .iter()
                    .enumerate()
                    .filter_map(|(pc, op)| {
                        let (_, word) = decimal(op)?;
                        let (prefix, reference) =
                            decimal_read(&ops.as_slice()[..pc], word).expect("integer load");
                        Some(field_of(prefix, reference).expect("bound payload"))
                    })
                    .collect();
                if ty == "Int" {
                    assert_eq!(reads.as_slice(), [slot], "{source}: {ops:#?}");
                } else {
                    assert!(reads.is_empty(), "{source}: {ops:#?}");
                }
            }
        }
        for (owner, field) in [("Left", "amount"), ("Right", "foreign_only")] {
            let source = format!(
                r#"
                {head}
                fn probe_render(item: &Right<Bool>) -> Text {{
                    match item {{
                        {owner}.Ready {{ {field}, .. }} => f"{{{field}}}",
                        Right.Empty => "",
                    }}
                }}
                fn main() -> Int {{ 0 }}
            "#
            );
            let ast = Parser::new(&source)
                .parse_module()
                .expect("parse invalid ownership");
            let Err(error) = VbcCodegen::new().compile_module(&ast) else {
                panic!("cross-owner field accepted: {source}");
            };
            let message = error.to_string();
            assert!(
                message.contains("Ready")
                    || message.contains("scrutinee")
                    || message.contains(field),
                "{source}: {message}"
            );
        }
    }
}

#[test]
fn substitution_uses_the_payload_declaration_and_does_not_flatten_nested_borrows() {
    for ty in ["Int", "Bool", "Text", "&Int"] {
        let ops = specialized_render(ty);
        assert!(
            ops.iter()
                .any(|op| matches!(op, I::GetVariantDataRef { .. })),
            "{ty}: {ops:#?}"
        );
        let integer_reads = ops
            .iter()
            .enumerate()
            .filter(|(pc, op)| {
                let Some((_, reg)) = decimal(op) else {
                    return false;
                };
                decimal_read(&ops.as_slice()[..*pc], reg).is_some()
            })
            .count();
        assert_eq!(integer_reads, usize::from(ty == "Int"), "{ty}: {ops:#?}");
        if ty != "Int" {
            assert!(
                !ops.iter().any(|op| decimal(op).is_some()),
                "{ty}: {ops:#?}"
            );
        }
    }
}

#[test]
fn variant_slot_requires_an_inherited_borrow_and_a_stable_binding() {
    // The access grant applies to Packet, while mutability in the pattern
    // applies to the local binding itself. Only the latter invalidates proof.
    for (grant, binding, allowed) in [
        ("&", "n", true),
        ("&mut ", "n", true),
        ("&checked mut ", "n", true),
        ("&unsafe ", "n", false),
        ("&unsafe ", "ref n", false),
        ("&unsafe mut ", "ref mut n", false),
        ("&", "mut n", false),
        ("&mut ", "ref mut n", false),
    ] {
        let source = format!(
            r#"
            type Packet is Left(Int) | Empty;
            fn probe_render(item: {grant}Packet) -> Text {{
                match item {{
                    Packet.Left({binding}) => f"{{n}}",
                    Packet.Empty => "empty",
                }}
            }}
            fn main() -> Int {{ 0 }}
            "#
        );
        let ops = render_instructions(&source);
        assert!(
            ops.iter()
                .any(|op| matches!(op, I::GetVariantDataRef { .. }))
        );
        let mut reads = 0;
        for (pc, op) in ops.iter().enumerate() {
            if let I::Deref { ref_reg, .. } = op {
                if field_of(&ops.as_slice()[..pc], *ref_reg).is_some() {
                    reads += 1;
                }
            }
        }
        assert_eq!(reads, usize::from(allowed), "{grant} {binding}: {ops:#?}");
        assert_eq!(
            ops.iter().filter(|op| decimal(op).is_some()).count(),
            usize::from(allowed),
            "{grant} {binding}: {ops:#?}"
        );
    }
}

#[test]
fn a_join_requires_the_same_slot_evidence_from_every_arm() {
    for (left, right, count) in [("n", "n", 1), ("n", "ref n", 0), ("ref n", "n", 0)] {
        let source = format!(
            r#"
            type Packet is Left(Int) | Right(Int);
            fn probe_render(item: &Packet) -> Text {{
                match item {{
                    Packet.Left({left}) | Packet.Right({right}) => f"{{n}}",
                }}
            }}
            fn main() -> Int {{ 0 }}
            "#
        );
        let ops = render_instructions(&source);
        assert_eq!(
            ops.iter()
                .filter(|op| matches!(op, I::GetVariantDataRef { .. }))
                .count(),
            2,
            "{left} | {right}: {ops:#?}"
        );
        assert_eq!(
            ops.iter().filter(|op| decimal(op).is_some()).count(),
            count,
            "{left} | {right}: {ops:#?}"
        );
    }
}

#[test]
fn inner_tier_does_not_reauthorize_an_unmanaged_projection_path() {
    for (owner, field, allowed) in [
        ("&", "&", true),
        ("&mut ", "&", true),
        ("&unsafe ", "&", false),
        ("&unsafe mut ", "&checked ", false),
        ("&", "&unsafe ", false),
    ] {
        let source = format!(
            r#"
            type Packet is Left(Int) | Empty;
            type Envelope is Ready({field}Packet) | Missing;
            fn probe_render(item: {owner}Envelope) -> Text {{
                match item {{
                    Envelope.Ready(Packet.Left(n)) => f"{{n}}",
                    _ => "empty",
                }}
            }}
            fn main() -> Int {{ 0 }}
            "#
        );
        let ops = render_instructions(&source);
        assert_eq!(
            ops.iter()
                .filter(|op| matches!(op, I::GetVariantDataRef { .. }))
                .count(),
            2,
            "{owner} {field}: {ops:#?}"
        );
        // Unwrapping the outer payload still needs its own Deref.
        // Only the decimal conversion's read is subject to this gate.
        assert_eq!(
            ops.iter().filter(|op| decimal(op).is_some()).count(),
            usize::from(allowed),
            "{owner} {field}: {ops:#?}"
        );
    }
}
