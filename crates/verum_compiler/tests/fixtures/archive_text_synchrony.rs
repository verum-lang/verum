//! The archive must see a checked, non-suspending operation and a matching unit return.
use super::{produce, publish};
use verum_types::core_metadata::ArchiveSynchrony;
use verum_vbc::{
    Instruction, TypeId, TypeRef, VbcModule,
    bytecode::{decode_instructions, encode_instructions},
    instruction::TextSubOpcode,
};

const FORMATTER: &str = r#"
    module archive.equalities;
    public fn report(number: Int) { let message = f"position {number}"; }
"#;

fn assert_synchrony(published: &VbcModule, body: &VbcModule, expected: bool) {
    let id = published
        .find_function_by_name("archive.equalities.report")
        .unwrap();
    let span = published
        .get_function(id)
        .unwrap()
        .source_signature
        .as_ref()
        .unwrap()
        .span;
    let mut metadata = publish(published).expect("checked archive metadata");
    let mut graph = ArchiveSynchrony::default();
    graph.observe(body);
    graph.publish(&mut metadata);
    let site = (
        "archive.equalities".into(),
        span.file_id.raw(),
        span.start,
        span.end,
    );
    assert_eq!(metadata.synchronous_bodies.contains_key(&site), expected);
}

#[test]
fn synchronous_formatting_requires_an_executable_body_and_a_unit_return() {
    let actual = produce(FORMATTER, false);
    let id = actual
        .find_function_by_name("archive.equalities.report")
        .unwrap();
    let descriptor = actual.get_function(id).unwrap();
    let start = descriptor.bytecode_offset as usize;
    let ops =
        decode_instructions(&actual.bytecode[start..start + descriptor.bytecode_length as usize])
            .unwrap();
    assert!(matches!(ops.last(), Some(Instruction::RetV)), "{ops:?}");
    assert!(
        ops.iter()
            .any(|op| matches!(op, Instruction::Concat { .. })),
        "{ops:?}"
    );
    assert!(
        ops.iter()
            .any(|op| matches!(op,Instruction::TextExtended{sub_op,..}
        if *sub_op==TextSubOpcode::IntToText.to_byte())),
        "{ops:?}"
    );
    assert_synchrony(&actual, &actual, true);
    assert_synchrony(&actual, &produce(FORMATTER, true), false);
    let mut suspending = actual.clone();
    suspending.get_function_mut(id).unwrap().properties |= verum_vbc::types::PropertySet::ASYNC;
    assert_synchrony(&actual, &suspending, false);
    let mut wrong = actual.clone();
    wrong.get_function_mut(id).unwrap().return_type = TypeRef::Concrete(TypeId::INT);
    assert_synchrony(&actual, &wrong, false);
}

#[test]
fn a_text_hint_or_an_unproved_operation_is_not_checked_formatting() {
    let actual = produce(FORMATTER, false);
    let id = actual
        .find_function_by_name("archive.equalities.report")
        .unwrap();
    let f = actual.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let mut ops =
        decode_instructions(&actual.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    let index = ops
        .iter()
        .position(|op| {
            matches!(op,Instruction::TextExtended{sub_op,..}
        if *sub_op==TextSubOpcode::IntToText.to_byte())
        })
        .unwrap();
    let Instruction::TextExtended { operands, .. } = &ops[index] else {
        unreachable!()
    };
    let mut cursor = 0;
    let dst = verum_vbc::encoding::decode_reg(operands, &mut cursor).unwrap();
    let arr = verum_vbc::encoding::decode_reg(operands, &mut cursor).unwrap();
    let mut trailing = operands.clone();
    trailing.push(0);
    let mut outside = Default::default();
    verum_vbc::encoding::encode_reg(dst, &mut outside);
    verum_vbc::encoding::encode_reg(verum_vbc::instruction::Reg(f.register_count), &mut outside);
    for replacement in [
        Instruction::Len {
            dst,
            arr,
            type_hint: verum_common::well_known_types::WellKnownType::Text.len_type_hint(),
        },
        Instruction::TextExtended {
            sub_op: TextSubOpcode::TryZeroOwned.to_byte(),
            operands: operands.clone(),
        },
        Instruction::TextExtended {
            sub_op: TextSubOpcode::IntToText.to_byte(),
            operands: trailing,
        },
        Instruction::TextExtended {
            sub_op: TextSubOpcode::IntToText.to_byte(),
            operands: outside,
        },
    ] {
        let mut changed = actual.clone();
        ops[index] = replacement;
        let offset = changed.bytecode.len() as u32;
        encode_instructions(&ops, &mut changed.bytecode);
        let len = changed.bytecode.len() as u32 - offset;
        let f = changed.get_function_mut(id).unwrap();
        f.bytecode_offset = offset;
        f.bytecode_length = len;
        assert_synchrony(&actual, &changed, false);
    }
}

#[test]
fn the_archived_text_projection_uses_byte_length_instead_of_a_layout_hint() {
    let source = r#"
        module archive.equalities;
        @intrinsic("text_byte_len")
        @inline(always)
        public fn text_byte_len(text: &Text) -> Int;
        implement Text {
            @inline(always)
            public fn len(&self) -> Int { text_byte_len(self) }
        }
        public type Header is { file: Text };
        public fn report(info: &Header) -> Int { info.file.len() }
    "#;
    let module = produce(source, false);
    let id = module
        .find_function_by_name("archive.equalities.report")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let mut ops =
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    let length = ops
        .iter_mut()
        .find(|op| {
            matches!(op,Instruction::TextExtended{sub_op,..}
        if *sub_op == TextSubOpcode::ByteLen.to_byte())
        })
        .expect("expected a direct text length");
    assert_synchrony(&module, &module, true);
    let Instruction::TextExtended { operands, .. } = length else {
        unreachable!()
    };
    let mut cursor = 0;
    let dst = verum_vbc::encoding::decode_reg(operands, &mut cursor).unwrap();
    let arr = verum_vbc::encoding::decode_reg(operands, &mut cursor).unwrap();
    *length = Instruction::Len {
        dst,
        arr,
        type_hint: verum_common::well_known_types::WellKnownType::Text.len_type_hint(),
    };
    let mut mutated = module.clone();
    let offset = mutated.bytecode.len() as u32;
    encode_instructions(&ops, &mut mutated.bytecode);
    let len = mutated.bytecode.len() as u32 - offset;
    let f = mutated.get_function_mut(id).unwrap();
    f.bytecode_offset = offset;
    f.bytecode_length = len;
    verum_vbc::validate::validate_module(&mutated).expect("well-formed dynamic length mutation");
    assert_synchrony(&module, &mutated, false);
}
