//! Replay a byte fold from its wire body, with no source body available to the consumer.
use std::sync::Arc;
use verum_ast::{FileId, ItemKind, source_signature::capture_source_signature};
use verum_fast_parser::FastParser;
use verum_types::core_metadata::{
    ArchiveSynchrony, CoreMetadata, FunctionDescriptor, ParamDescriptor,
};
use verum_vbc::{
    ArithSubOpcode, Instruction, Reg, TypeId, TypeRef, VbcModule,
    bytecode::encode_instructions,
    module::{CallableDeclarationIdentity, ParamDescriptor as Parameter},
};

const FOLD: u8 = ArithSubOpcode::FxHashBytes as u8;
const NAME: &str = "archive.bytes.fold";

fn fixture() -> (VbcModule, CoreMetadata) {
    let ast = FastParser::new()
        .parse_module_str(
            r#"public fn fold(seed: Int, input: &[Byte]) -> Int {
                @intrinsic("fxhash_bytes", seed, input)
            }"#,
            FileId::new(1),
        )
        .unwrap();
    let ItemKind::Function(source) = &ast.items[0].kind else {
        panic!("function")
    };
    let signature = Arc::new(capture_source_signature(source, false).unwrap());
    assert!(signature.body.is_none());
    let mut module = VbcModule::new("archive.bytes".into());
    let mut function = verum_vbc::FunctionDescriptor::new(module.intern_string(NAME));
    function.declaration_identity = Some(CallableDeclarationIdentity {
        source_name: module.intern_string("fold"),
        lexical_parent: None,
    });
    function.has_source_body = true;
    function.source_signature = Some(signature.clone());
    function.return_type = TypeRef::Concrete(TypeId::INT);
    let bytes = TypeRef::Reference {
        inner: Box::new(TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)))),
        mutability: Default::default(),
        tier: Default::default(),
    };
    let mut params = verum_common::List::new();
    for (name, ty, type_ref) in [
        ("seed", "Int", function.return_type.clone()),
        ("input", "&[Byte]", bytes),
    ] {
        function.params.push(Parameter {
            name: module.intern_string(name),
            type_name: module.intern_string(ty),
            type_ref,
            ..Default::default()
        });
        params.push(ParamDescriptor {
            name: name.into(),
            ty: ty.into(),
            declared_ty: ty.into(),
            has_default: false,
            default_literal: None,
        });
    }
    module.add_function(function);
    let mut metadata = CoreMetadata::default();
    metadata.functions.insert(
        NAME.into(),
        FunctionDescriptor {
            name: NAME.into(),
            module_path: "archive.bytes".into(),
            origin_module_path: None,
            source_signature: Some(signature),
            generic_params: Default::default(),
            params,
            return_type: "Int".into(),
            contexts: Default::default(),
            is_async: false,
            is_unsafe: false,
            intrinsic_id: None,
            parent_type: None,
            impl_generic_names: Default::default(),
            is_const: false,
            decl_span: None,
            is_public: true,
            explicit_type_param_ids: None,
        },
    );
    (module, metadata)
}

#[test]
fn archived_byte_fold_requires_its_opcode_signature_and_canonical_registers() {
    let (mut module, mut metadata) = fixture();
    let mut check = |op, operands: &[u8], result, count, expect| {
        module.bytecode.clear();
        let body = [
            Instruction::ArithExtended {
                sub_op: op,
                operands: operands.into(),
            },
            Instruction::Ret { value: Reg(result) },
        ];
        module.functions[0].bytecode_length =
            encode_instructions(&body, &mut module.bytecode) as u32;
        module.functions[0].register_count = count;
        let mut graph = ArchiveSynchrony::default();
        graph.observe(&module);
        graph.publish(&mut metadata);
        assert_eq!(
            !metadata.synchronous_bodies.is_empty(),
            expect,
            "{op:#x} {operands:?}"
        );
    };
    check(FOLD, &[2, 0, 1], 2, 3, true);
    check(FOLD, &[0x80, 128, 0, 1], 128, 129, true);
    check(ArithSubOpcode::CheckedMulU as u8, &[2, 0, 1], 2, 3, false);
    for bad in [
        &[2, 0][..],
        &[2, 0, 1, 0],
        &[3, 0, 1],
        &[2, 3, 1],
        &[2, 0, 3],
        &[2, 0, 0x80],
        &[2, 0, 0x80, 1],
    ] {
        check(FOLD, bad, 2, 3, false);
    }
    check(FOLD, &[2, 0, 0xc0, 0], 2, u16::MAX, false);

    // The same span with a different header cannot inherit the accepted body.
    check(FOLD, &[2, 0, 1], 2, 3, true);
    let mut graph = ArchiveSynchrony::default();
    graph.observe(&module);
    let exported = metadata
        .functions
        .get_mut(&verum_common::Text::from(NAME))
        .unwrap();
    Arc::make_mut(exported.source_signature.as_mut().unwrap()).return_type = None;
    graph.publish(&mut metadata);
    assert!(metadata.synchronous_bodies.is_empty());
}
