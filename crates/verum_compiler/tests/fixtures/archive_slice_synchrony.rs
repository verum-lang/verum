//! Structural queries are local. Foreign calls, callbacks, and other
//! instructions must still supply their own synchrony evidence.
use super::{produce, publish};
use verum_types::core_metadata::ArchiveSynchrony;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::{decode_instructions, encode_instructions},
    instruction::{CbgrSubOpcode, SystemSubOpcode},
};

#[test]
fn synchronous_slice_queries_require_two_checked_registers_and_no_open_calls() {
    let source = r#"
        module archive.equalities;
        public fn extent(bytes: &[Byte]) -> USize { @intrinsic("slice_len", bytes) }
        public fn address(bytes: &[Byte]) -> *const Byte { @intrinsic("slice_as_ptr", bytes) }
        public fn invoke(callback: fn() -> USize) -> USize { callback() }
        @ffi("libSystem.B.dylib")
        extern { fn getpid() -> Int32; }
        public fn outside() -> Int32 { unsafe { getpid() } }
    "#;
    let module = produce(source, false);
    let mut metadata = publish(&module).unwrap();
    let key = |name: &str| {
        let id = module
            .find_function_by_name(&format!("archive.equalities.{name}"))
            .unwrap();
        let span = module
            .get_function(id)
            .unwrap()
            .source_signature
            .as_ref()
            .unwrap()
            .span;
        (
            "archive.equalities".into(),
            span.file_id.raw(),
            span.start,
            span.end,
        )
    };
    let mut check = |body: &VbcModule, rejected: Option<&str>| {
        let mut graph = ArchiveSynchrony::default();
        graph.observe(body);
        graph.publish(&mut metadata);
        for name in ["extent", "address", "invoke", "outside"] {
            let expected = matches!(name, "extent" | "address") && rejected != Some(name);
            assert_eq!(
                metadata.synchronous_bodies.contains_key(&key(name)),
                expected,
                "{name}, mutation on {rejected:?}"
            );
        }
    };
    check(&module, None);
    for name in ["invoke", "outside"] {
        let id = module
            .find_function_by_name(&format!("archive.equalities.{name}"))
            .unwrap();
        let f = module.get_function(id).unwrap();
        let offset = f.bytecode_offset as usize;
        let ops =
            decode_instructions(&module.bytecode[offset..offset + f.bytecode_length as usize])
                .unwrap();
        assert!(
            ops.iter().any(|op| match op {
                Instruction::CallClosureTyped { .. } => name == "invoke",
                Instruction::FfiExtended { sub_op, .. } =>
                    name == "outside" && *sub_op == SystemSubOpcode::CallFfiC as u8,
                _ => false,
            }),
            "{name}: {ops:?}"
        );
    }
    for (name, opcode) in [
        ("extent", CbgrSubOpcode::SliceLen),
        ("address", CbgrSubOpcode::Unslice),
    ] {
        let id = module
            .find_function_by_name(&format!("archive.equalities.{name}"))
            .unwrap();
        let f = module.get_function(id).unwrap();
        let offset = f.bytecode_offset as usize;
        let ops =
            decode_instructions(&module.bytecode[offset..offset + f.bytecode_length as usize])
                .unwrap();
        let position = ops
            .iter()
            .position(
                |op| matches!(op,Instruction::CbgrExtended{sub_op,..} if *sub_op==opcode.to_byte()),
            )
            .unwrap();
        let Instruction::CbgrExtended { operands, .. } = &ops[position] else {
            unreachable!()
        };
        let [dst, src] = operands.as_slice() else {
            panic!("expected two single-byte registers")
        };
        let invalid = u8::try_from(f.register_count).unwrap();
        assert!(invalid < 128);
        for bytes in [
            &[*dst][..],
            &[*dst, *src, 0],
            &[*dst, invalid],
            &[invalid, *src],
            &[0x80, *dst, *src],
            &[*dst, 0x80],
        ] {
            let mut altered = module.clone();
            let mut mutated = ops.clone();
            let Instruction::CbgrExtended { operands, .. } = &mut mutated[position] else {
                unreachable!()
            };
            operands.clear();
            operands.extend_from_slice(bytes);
            let offset = altered.bytecode.len() as u32;
            encode_instructions(&mutated, &mut altered.bytecode);
            let len = altered.bytecode.len() as u32 - offset;
            let f = altered.get_function_mut(id).unwrap();
            f.bytecode_offset = offset;
            f.bytecode_length = len;
            check(&altered, Some(name));
        }
    }
}
