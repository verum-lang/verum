//! Spawn workers receive type arguments at creation, not at a source call site.
#![cfg(feature = "codegen")]

use verum_common::Map;
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, Instruction, TypeRef, VbcModule,
    bytecode::{decode_instructions, encode_instructions},
    codegen::{CodegenConfig, CodegenError, CodegenErrorKind, VbcCodegen},
    types::{TypeId, TypeParamId},
};

fn library() -> VbcModule {
    let ast = Parser::new(
        r#"
        module jobs;
        public async fn launch<T, U>(value: Int) -> Int {
            let handle = spawn { value + T.size + U.size };
            handle.await
        }
        public async fn empty<T>() -> Int {
            let handle = spawn { T.size };
            handle.await
        }
    "#,
    )
    .parse_module()
    .unwrap();
    VbcCodegen::with_config(CodegenConfig::new("jobs"))
        .compile_module(&ast)
        .unwrap()
}

fn wire(module: &VbcModule) -> VbcModule {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    verum_vbc::deserialize::deserialize_module(&bytes).unwrap()
}

fn import(module: &VbcModule) -> Result<VbcModule, CodegenError> {
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("client"));
    cg.import_archive_module_types(module);
    let remap: Map<_, _> = module
        .functions
        .iter()
        .enumerate()
        .map(|(index, f)| (f.id.0, FunctionId(1900 + index as u32)))
        .collect();
    cg.merge_archive_function_bodies(module, &remap.into());
    cg.finalize_module_from_state()
}

fn worker(module: &VbcModule) -> FunctionId {
    decode_instructions(&module.bytecode)
        .unwrap()
        .into_iter()
        .find_map(|op| match op {
            Instruction::Spawn {
                func_id,
                lexical_types,
                ..
            } if lexical_types.len() == 2 => Some(FunctionId(func_id)),
            _ => None,
        })
        .expect("two lexical binders")
}

#[test]
fn import_uses_spawn_edges_before_and_after_serialization() {
    let mut module = library();
    let id = worker(&module);
    let plain = module.intern_string("unnamed_body");
    module.get_function_mut(id).unwrap().name = plain;
    for source in [&module, &wire(&module)] {
        let client = import(source).unwrap();
        let mut edges = 0;
        for op in decode_instructions(&client.bytecode).unwrap() {
            if let Instruction::Spawn {
                func_id,
                lexical_types,
                args,
                ..
            } = op
            {
                let target = client
                    .get_function(FunctionId(func_id))
                    .expect("relocated worker");
                assert_eq!(target.params.len(), usize::from(args.count));
                assert_eq!(target.type_params.len(), lexical_types.len());
                for (slot, witness) in target.type_params.iter().zip(lexical_types) {
                    assert_eq!(witness, TypeRef::Generic(slot.id));
                }
                edges += 1;
            }
        }
        assert_eq!(edges, 2);
    }
}

#[test]
fn a_generated_name_cannot_replace_the_creating_instruction_or_its_evidence() {
    let source = wire(&library());
    let target = worker(&source);
    for mutation in 0..5 {
        let mut damaged = source.clone();
        let entry = damaged.find_function_by_name("jobs.launch").unwrap();
        let owner = damaged.get_function_mut(entry).unwrap();
        let start = owner.bytecode_offset as usize;
        let end = start + owner.bytecode_length as usize;
        let mut ops = decode_instructions(&damaged.bytecode[start..end]).unwrap();
        // A valid but stale decoded cache must not authorize damaged wire bytes.
        damaged.get_function_mut(entry).unwrap().instructions = Some(ops.clone());
        let spawn = ops
            .iter_mut()
            .find(|op| matches!(op, Instruction::Spawn { .. }))
            .unwrap();
        let Instruction::Spawn {
            func_id,
            lexical_types,
            args,
            ..
        } = spawn
        else {
            unreachable!()
        };
        assert_eq!(FunctionId(*func_id), target);
        match mutation {
            0 => *func_id = entry.0,
            1 => lexical_types.swap(0, 1),
            2 => lexical_types[0] = TypeRef::Concrete(TypeId::INT),
            3 => args.count = 0,
            _ => damaged.get_function_mut(target).unwrap().type_params[0].id = TypeParamId(12),
        }
        let mut bytes = Default::default();
        encode_instructions(&ops, &mut bytes);
        let offset = damaged.append_bytecode(&bytes);
        let owner = damaged.get_function_mut(entry).unwrap();
        owner.bytecode_offset = offset;
        owner.bytecode_length = bytes.len() as u32;
        let err = import(&damaged).expect_err("missing or contradictory spawn edge");
        assert!(
            matches!(err.kind, CodegenErrorKind::InvalidSourceSignature(_)),
            "{err}"
        );
        assert!(err.to_string().contains("owner slots lack"), "{err}");
    }
}
