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
fn list_projection_checks_declared_storage_before_using_a_length_hint() {
    // The minimal type-checker fixture does not install core.collections.
    // Exercise the producer and archive reader with the intrinsic List layout.
    let ast = super::parse(
        r#"
        module archive.equalities;
        mount core.collections.list.List;
        public type Shape is { axes: List<Int>, label: Text };
        public fn rank(shape: &Shape) -> Int { shape.axes.len() }
        "#,
    );
    let list_ast = super::parse(super::indexed_mapper_origins::LIST_SOURCE);
    let list_module =
        super::VbcCodegen::with_config(super::CodegenConfig::new("core.collections.list"))
            .collect_declaration_interface(&[&list_ast])
            .unwrap();
    let mut builder = super::ArchiveBuilder::new();
    builder
        .add_module("core.collections.list", &list_module, &[])
        .unwrap();
    let list_archive = builder.finish();
    let mut generator = super::VbcCodegen::with_config(super::CodegenConfig::new(super::OWNER));
    verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&list_archive)
        .apply_lazy_with_types(&mut generator, &ast, &[])
        .unwrap();
    generator.collect_unit_declarations(&[&ast]).unwrap();
    generator
        .compile_unit_items(&[&ast], verum_vbc::codegen::ItemFailurePolicy::Strict)
        .unwrap();
    let module = generator.finalize_module_from_state().unwrap();
    let id = module
        .find_function_by_name("archive.equalities.rank")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let span = f.source_signature.as_ref().unwrap().span;
    let site = (
        "archive.equalities".into(),
        span.file_id.raw(),
        span.start,
        span.end,
    );
    let start = f.bytecode_offset as usize;
    let ops =
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    let mut builder = super::ArchiveBuilder::new();
    builder
        .add_module("core.collections.list", &list_module, &[])
        .unwrap();
    builder.add_module(super::OWNER, &module, &[]).unwrap();
    let mut metadata = super::archive_to_core_metadata(&builder.finish()).unwrap();
    for field in [0, 1, 2] {
        let mut altered = module.clone();
        let mut code = ops.clone();
        let Some(Instruction::GetF { field_idx, .. }) = code
            .iter_mut()
            .find(|op| matches!(op, Instruction::GetF { .. }))
        else {
            panic!("missing projection {ops:?}")
        };
        *field_idx = field;
        let offset = altered.bytecode.len() as u32;
        encode_instructions(&code, &mut altered.bytecode);
        let len = altered.bytecode.len() as u32 - offset;
        let changed = altered.get_function_mut(id).unwrap();
        changed.bytecode_offset = offset;
        changed.bytecode_length = len;
        let mut graph = ArchiveSynchrony::default();
        graph.observe(&altered);
        graph.publish(&mut metadata);
        assert_eq!(
            metadata.synchronous_bodies.contains_key(&site),
            field == 0,
            "{code:?}"
        );
    }
}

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
        if name == "extent" {
            // Exercise the executable evidence, independent of source names.
            // Neither an unknown layout hint nor an out-of-frame register
            // may inherit the public signature's synchrony.
            use verum_vbc::instruction::Reg;
            for (out, input, hint) in [
                (*dst, *src, 1),
                (*dst, *src, 7),
                (*dst, *src, 0),
                (*dst, *src, 8),
                (invalid, *src, 1),
                (*dst, invalid, 1),
            ] {
                let mut altered = module.clone();
                let mut mutated = ops.clone();
                mutated[position] = Instruction::Len {
                    dst: Reg(out.into()),
                    arr: Reg(input.into()),
                    type_hint: hint,
                };
                let offset = altered.bytecode.len() as u32;
                encode_instructions(&mutated, &mut altered.bytecode);
                let len = altered.bytecode.len() as u32 - offset;
                let changed = altered.get_function_mut(id).unwrap();
                changed.bytecode_offset = offset;
                changed.bytecode_length = len;
                check(&altered, Some(name));
            }
        }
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
