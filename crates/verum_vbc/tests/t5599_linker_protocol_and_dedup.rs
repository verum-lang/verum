//! T5599 regression tests for `VbcLinker`:
//! - Per-entry canonical `TypeId`/`ProtocolId` remapping when independent archive
//!   entries assign overlapping local IDs (`TypeId::FIRST_USER = 19`), keeping
//!   `validate_module` clean for applied protocol implementations.
//! - Protocol stub-to-declaration upgrade in place (both decl-before-stub and
//!   stub-before-decl) + `ProtocolImpl` deduplication.
//! - Reserved `TypeId` bands (builtin `< 19`, meta `256..=259`, semantic
//!   `512..=1023`) preserved without dropping descriptors or padding invalid
//!   `TypeDescriptor::default()` entries.
//! - Descriptor field remapping (`alias_target`, `variant.payload`,
//!   `TypeParamDescriptor.type_bounds`, `ParamDescriptor.default`,
//!   `declaration_type_bindings` with ambiguity tracking).
//! - Identical `SourceDefinitionIdentity` function deduplication + negative
//!   control proving distinct identities are preserved separately.

use smallvec::SmallVec;
use verum_ast::decl::{ImplDecl, ImplKind};
use verum_ast::source_implementation::AssociatedImplementationSource;
use verum_ast::span::Span;
use verum_ast::ty::{Ident, Path, Type, TypeKind as AstTypeKind};
use verum_common::{List, Maybe, OrderedMap, Text};
use verum_vbc::archive::ArchiveBuilder;
use verum_vbc::bytecode::{decode_instructions, encode_instructions};
use verum_vbc::instruction::{Instruction, Reg, RegRange};
use verum_vbc::linker::VbcLinker;
use verum_vbc::module::{
    ConstId, Constant, FunctionDescriptor, FunctionId, ParamDescriptor, SourceDefinitionIdentity,
    VbcModule,
};
use verum_vbc::types::{
    ImplementationApplication, ProtocolId, ProtocolImpl, StringId, TypeDescriptor, TypeId,
    TypeKind, TypeParamDescriptor, TypeParamId, TypeRef, VariantDescriptor, VariantKind,
    Visibility,
};
use verum_vbc::validate::validate_module;

fn dummy_impl_source(origin: &str, proto_name: &str, target_name: &str) -> AssociatedImplementationSource {
    let span = Span::dummy();
    let proto_path = Path::from_ident(Ident::new(proto_name, span));
    let target_path = Path::from_ident(Ident::new(target_name, span));
    let decl = ImplDecl {
        is_unsafe: false,
        generics: List::new(),
        kind: ImplKind::Protocol {
            protocol: proto_path,
            protocol_args: List::new(),
            for_type: Type::new(AstTypeKind::Path(target_path), span),
        },
        generic_where_clause: Maybe::None,
        meta_where_clause: Maybe::None,
        items: List::new(),
        specialize_attr: Maybe::None,
        span,
    };
    AssociatedImplementationSource::new(Text::from(origin), &decl)
        .expect("construct AssociatedImplementationSource")
}

fn make_defined_fn(
    module: &mut VbcModule,
    id: u32,
    name: &str,
    origin: Option<&str>,
    source_definition: Option<SourceDefinitionIdentity>,
    body: &[Instruction],
) -> FunctionDescriptor {
    let name_id = module.intern_string(name);
    let origin_id = origin.map(|o| module.intern_string(o));
    let offset = module.bytecode.len() as u32;
    let mut encoded = Vec::new();
    encode_instructions(body, &mut encoded);
    let length = encoded.len() as u32;
    module.bytecode.extend_from_slice(&encoded);

    let mut desc = FunctionDescriptor::new(name_id);
    desc.id = FunctionId(id);
    desc.origin_module = origin_id;
    desc.bytecode_offset = offset;
    desc.bytecode_length = length;
    desc.has_source_body = true;
    desc.register_count = 4;
    desc.visibility = Visibility::Public;
    desc.source_definition = source_definition;
    desc
}

#[test]
fn colliding_local_type_and_protocol_ids_preserve_applied_impl_validation() {
    // Entry A: declares record `Alpha` at local TypeId(19).
    let mut mod_a = VbcModule::new("core.alpha".to_string());
    let alpha_name = mod_a.intern_string("Alpha");
    let alpha_origin = mod_a.intern_string("core.alpha");
    let mut alpha = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: alpha_name,
        kind: TypeKind::Record,
        origin_module: Some(alpha_origin),
        ..TypeDescriptor::default()
    };
    alpha.alignment = 8;
    mod_a.types.push(alpha);

    // Entry B: ALSO assigns local TypeId(19) to generic protocol `Mapper<T>`
    // (1 type param), and local TypeId(20) to `Beta` implementing `Mapper<Int>`.
    let mut mod_b = VbcModule::new("core.beta".to_string());
    let mapper_name = mod_b.intern_string("Mapper");
    let beta_name = mod_b.intern_string("Beta");
    let b_origin = mod_b.intern_string("core.beta");
    let t_name = mod_b.intern_string("T");

    let mut mapper = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: mapper_name,
        kind: TypeKind::Protocol,
        origin_module: Some(b_origin),
        ..TypeDescriptor::default()
    };
    mapper.type_params.push(TypeParamDescriptor {
        name: t_name,
        id: TypeParamId(0),
        ..TypeParamDescriptor::default()
    });
    mod_b.types.push(mapper);

    let mut beta = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER + 1),
        name: beta_name,
        kind: TypeKind::Record,
        origin_module: Some(b_origin),
        ..TypeDescriptor::default()
    };
    beta.protocols.push(ProtocolImpl {
        source_implementation: Some(dummy_impl_source("core.beta", "Mapper", "Beta")),
        protocol: ProtocolId(TypeId::FIRST_USER),
        methods: Vec::new(),
        associated_types: Vec::new(),
        application: Some(ImplementationApplication {
            scope: [1u8; 32],
            arguments: vec![TypeRef::Concrete(TypeId::INT)],
        }),
        protocol_args_text: Vec::new(),
        type_param_fn_bounds: Vec::new(),
    });
    mod_b.types.push(beta);

    let mut builder = ArchiveBuilder::new();
    builder.add_module("core.alpha", &mod_a, &[]).expect("add alpha");
    builder.add_module("core.beta", &mod_b, &[]).expect("add beta");
    let archive = builder.finish();

    let mut linker = VbcLinker::new("x86_64-unknown-linux-gnu");
    linker.add_archive(&archive).expect("add_archive");
    let merged = linker.finalize();

    // Both `Alpha` and `Mapper` must survive with distinct TypeIds.
    let alpha_desc = merged
        .types
        .iter()
        .find(|d| merged.get_string(d.name) == Some("Alpha"))
        .expect("Alpha survives");
    let mapper_desc = merged
        .types
        .iter()
        .find(|d| merged.get_string(d.name) == Some("Mapper"))
        .expect("Mapper survives");
    let beta_desc = merged
        .types
        .iter()
        .find(|d| merged.get_string(d.name) == Some("Beta"))
        .expect("Beta survives");

    assert_ne!(alpha_desc.id, mapper_desc.id);
    assert_eq!(mapper_desc.kind, TypeKind::Protocol);
    assert_eq!(mapper_desc.type_params.len(), 1);
    assert_eq!(beta_desc.protocols.len(), 1);
    assert_eq!(beta_desc.protocols[0].protocol, ProtocolId(mapper_desc.id.0));

    // Validator must accept the applied protocol implementation with zero errors.
    validate_module(&merged).expect("merged module passes full VBC validation");
}

#[test]
fn protocol_stub_before_full_declaration_upgrades_and_dedups_impls() {
    // Module 1 arrives FIRST with a lightweight stub for `From` (0 type_params,
    // origin_module = None) and `Boxed` implementing `From<Int>`.
    let mut mod_stub = VbcModule::new("user.consumer".to_string());
    let from_name = mod_stub.intern_string("From");
    let boxed_name = mod_stub.intern_string("Boxed");
    let boxed_origin = mod_stub.intern_string("user.consumer");

    let from_stub = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: from_name,
        kind: TypeKind::Protocol,
        origin_module: None,
        ..TypeDescriptor::default()
    };
    mod_stub.types.push(from_stub);

    let impl_row = ProtocolImpl {
        source_implementation: Some(dummy_impl_source("user.consumer", "From", "Boxed")),
        protocol: ProtocolId(TypeId::FIRST_USER),
        methods: Vec::new(),
        associated_types: Vec::new(),
        application: Some(ImplementationApplication {
            scope: [2u8; 32],
            arguments: vec![TypeRef::Concrete(TypeId::INT)],
        }),
        protocol_args_text: Vec::new(),
        type_param_fn_bounds: Vec::new(),
    };
    let mut boxed_1 = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER + 1),
        name: boxed_name,
        kind: TypeKind::Record,
        origin_module: Some(boxed_origin),
        ..TypeDescriptor::default()
    };
    boxed_1.protocols.push(impl_row.clone());
    mod_stub.types.push(boxed_1);

    // Module 2 arrives SECOND with the full declaration of `From<T>` (1 param)
    // and repeats the same `ProtocolImpl` on `Boxed`.
    let mut mod_decl = VbcModule::new("core.base.convert".to_string());
    let from_name_2 = mod_decl.intern_string("From");
    let from_origin_2 = mod_decl.intern_string("core.base.convert");
    let t_name = mod_decl.intern_string("T");
    let boxed_name_2 = mod_decl.intern_string("Boxed");
    let boxed_origin_2 = mod_decl.intern_string("user.consumer");

    let mut from_full = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER + 5),
        name: from_name_2,
        kind: TypeKind::Protocol,
        origin_module: Some(from_origin_2),
        ..TypeDescriptor::default()
    };
    from_full.type_params.push(TypeParamDescriptor {
        name: t_name,
        id: TypeParamId(0),
        ..TypeParamDescriptor::default()
    });
    mod_decl.types.push(from_full);

    let mut boxed_2 = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER + 6),
        name: boxed_name_2,
        kind: TypeKind::Record,
        origin_module: Some(boxed_origin_2),
        ..TypeDescriptor::default()
    };
    let mut impl_row_2 = impl_row;
    impl_row_2.protocol = ProtocolId(TypeId::FIRST_USER + 5);
    boxed_2.protocols.push(impl_row_2);
    mod_decl.types.push(boxed_2);

    let mut linker = VbcLinker::new("x86_64-unknown-linux-gnu");
    linker.add_user_module(mod_stub).expect("add stub module");
    linker.add_user_module(mod_decl).expect("add decl module");
    let merged = linker.finalize();

    let from_entries: Vec<&TypeDescriptor> = merged
        .types
        .iter()
        .filter(|d| merged.get_string(d.name) == Some("From"))
        .collect();
    assert_eq!(from_entries.len(), 1, "stub must upgrade in place, not duplicate");
    assert_eq!(from_entries[0].type_params.len(), 1, "upgraded protocol keeps its type param");

    let boxed = merged
        .types
        .iter()
        .find(|d| merged.get_string(d.name) == Some("Boxed"))
        .expect("Boxed present");
    assert_eq!(boxed.protocols.len(), 1, "duplicate ProtocolImpl must be deduplicated");
    assert_eq!(boxed.protocols[0].protocol, ProtocolId(from_entries[0].id.0));

    validate_module(&merged).expect("upgraded protocol module validates cleanly");
}

#[test]
fn reserved_type_id_bands_are_preserved_and_skipped_during_allocation() {
    let mut m = VbcModule::new("core.many".to_string());
    let origin = m.intern_string("core.many");

    // Reserved builtin descriptor (TypeId::INT = 2) and semantic descriptor (TypeId::LIST = 512).
    let int_name = m.intern_string("Int");
    m.types.push(TypeDescriptor {
        id: TypeId::INT,
        name: int_name,
        kind: TypeKind::Primitive,
        origin_module: Some(origin),
        ..TypeDescriptor::default()
    });
    let list_name = m.intern_string("List");
    m.types.push(TypeDescriptor {
        id: TypeId::LIST,
        name: list_name,
        kind: TypeKind::Record,
        origin_module: Some(origin),
        ..TypeDescriptor::default()
    });

    // Push 260 user types so allocation crosses the reserved meta band (256..=259).
    for i in 0..260u32 {
        let nm = m.intern_string(&format!("UserType{i}"));
        let raw_id = if i < 237 {
            TypeId::FIRST_USER + i
        } else {
            260 + (i - 237)
        };
        m.types.push(TypeDescriptor {
            id: TypeId(raw_id),
            name: nm,
            kind: TypeKind::Record,
            origin_module: Some(origin),
            ..TypeDescriptor::default()
        });
    }

    let mut linker = VbcLinker::new("x86_64-unknown-linux-gnu");
    linker.add_user_module(m).expect("add module");
    let merged = linker.finalize();

    // Reserved descriptors must retain their exact IDs and never be dropped.
    assert!(merged.get_type(TypeId::INT).is_some(), "Int descriptor preserved");
    assert!(merged.get_type(TypeId::LIST).is_some(), "List descriptor preserved");

    // No user type may land inside meta (256..=259) or semantic (512..=1023) bands,
    // and no bogus TypeDescriptor::default() padding (name == EMPTY, id == UNIT) may exist.
    for desc in &merged.types {
        let name = merged.get_string(desc.name).unwrap_or("");
        assert!(!name.is_empty(), "must never pad with TypeDescriptor::default()");
        if name.starts_with("UserType") {
            assert!(!desc.id.is_builtin(), "user type allocated in builtin band: {:?}", desc.id);
            assert!(!desc.id.is_meta_type(), "user type allocated in meta band: {:?}", desc.id);
            assert!(!desc.id.is_semantic_type(), "user type allocated in semantic band: {:?}", desc.id);
        }
    }
}

#[test]
fn descriptor_fields_and_declaration_type_bindings_are_remapped() {
    // Module 1 occupies TypeId(19) so Module 2's TypeId(19) MUST shift to TypeId(20).
    let mut mod_a = VbcModule::new("mod.a".to_string());
    let pad_name = mod_a.intern_string("Pad");
    let pad_origin = mod_a.intern_string("mod.a");
    mod_a.types.push(TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: pad_name,
        kind: TypeKind::Record,
        origin_module: Some(pad_origin),
        ..TypeDescriptor::default()
    });
    mod_a.constants.push(Constant::Int(111));
    let mut a_bindings = OrderedMap::new();
    a_bindings.insert(Text::from("Shared"), Some(Text::from("core.Shared")));
    a_bindings.insert(Text::from("Conflict"), Some(Text::from("mod.a.Conflict")));
    mod_a
        .declaration_type_bindings
        .insert(Text::from("shared.owner"), a_bindings);

    // Module 2 uses local TypeId(19) (`Inner`) inside `alias_target`,
    // `variant.payload`, `type_param.type_bounds`, and `FunctionDescriptor.type_params[].type_bounds`,
    // plus `ParamDescriptor.default = Some(ConstId(0))`.
    let mut mod_b = VbcModule::new("mod.b".to_string());
    let b_origin = mod_b.intern_string("mod.b");
    let inner_name = mod_b.intern_string("Inner");
    let alias_name = mod_b.intern_string("InnerAlias");
    let sum_name = mod_b.intern_string("Wrapper");
    let var_name = mod_b.intern_string("Wrap");
    let tp_name = mod_b.intern_string("F");
    let param_name = mod_b.intern_string("x");
    mod_b.constants.push(Constant::Int(777));

    mod_b.types.push(TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: inner_name,
        kind: TypeKind::Record,
        origin_module: Some(b_origin),
        ..TypeDescriptor::default()
    });
    mod_b.types.push(TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER + 1),
        name: alias_name,
        kind: TypeKind::Record,
        origin_module: Some(b_origin),
        alias_target: Some(TypeRef::Concrete(TypeId(TypeId::FIRST_USER))),
        ..TypeDescriptor::default()
    });
    let mut sum_desc = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER + 2),
        name: sum_name,
        kind: TypeKind::Sum,
        origin_module: Some(b_origin),
        ..TypeDescriptor::default()
    };
    sum_desc.type_params.push(TypeParamDescriptor {
        name: tp_name,
        id: TypeParamId(0),
        type_bounds: SmallVec::from_elem(TypeRef::Concrete(TypeId(TypeId::FIRST_USER)), 1),
        ..TypeParamDescriptor::default()
    });
    sum_desc.variants.push(VariantDescriptor {
        name: var_name,
        tag: 0,
        payload: Some(TypeRef::Concrete(TypeId(TypeId::FIRST_USER))),
        kind: VariantKind::Tuple,
        arity: 1,
        ..VariantDescriptor::default()
    });
    mod_b.types.push(sum_desc);

    let mut f = make_defined_fn(&mut mod_b, 0, "use_inner", Some("mod.b"), None, &[Instruction::RetV]);
    f.type_params.push(TypeParamDescriptor {
        name: tp_name,
        id: TypeParamId(0),
        type_bounds: SmallVec::from_elem(TypeRef::Concrete(TypeId(TypeId::FIRST_USER)), 1),
        ..TypeParamDescriptor::default()
    });
    f.params.push(ParamDescriptor {
        name: param_name,
        type_ref: TypeRef::Concrete(TypeId(TypeId::FIRST_USER)),
        is_mut: false,
        default: Some(ConstId(0)),
        type_name: StringId::EMPTY,
    });
    mod_b.functions.push(f);

    let mut b_bindings = OrderedMap::new();
    b_bindings.insert(Text::from("Shared"), Some(Text::from("core.Shared")));
    b_bindings.insert(Text::from("Conflict"), Some(Text::from("mod.b.Conflict")));
    mod_b
        .declaration_type_bindings
        .insert(Text::from("shared.owner"), b_bindings);

    let mut linker = VbcLinker::new("x86_64-unknown-linux-gnu");
    linker.add_user_module(mod_a).expect("add mod_a");
    linker.add_user_module(mod_b).expect("add mod_b");
    let merged = linker.finalize();

    let inner_id = merged
        .types
        .iter()
        .find(|d| merged.get_string(d.name) == Some("Inner"))
        .expect("Inner")
        .id;
    assert_ne!(inner_id, TypeId(TypeId::FIRST_USER), "Inner must have been shifted past Pad");

    let alias_desc = merged
        .types
        .iter()
        .find(|d| merged.get_string(d.name) == Some("InnerAlias"))
        .expect("InnerAlias");
    assert_eq!(alias_desc.alias_target, Some(TypeRef::Concrete(inner_id)));

    let sum = merged
        .types
        .iter()
        .find(|d| merged.get_string(d.name) == Some("Wrapper"))
        .expect("Wrapper");
    assert_eq!(sum.type_params[0].type_bounds[0], TypeRef::Concrete(inner_id));
    assert_eq!(sum.variants[0].payload, Some(TypeRef::Concrete(inner_id)));

    let func = merged
        .functions
        .iter()
        .find(|fn_desc| merged.get_string(fn_desc.name) == Some("use_inner"))
        .expect("use_inner");
    assert_eq!(func.type_params[0].type_bounds[0], TypeRef::Concrete(inner_id));
    assert_eq!(func.params[0].default, Some(ConstId(1)), "ParamDescriptor.default must remap to ConstId(1)");

    // Agreeing binding survives; disagreeing binding becomes explicit `None` ambiguity.
    let owner_map = merged
        .declaration_type_bindings
        .get(&Text::from("shared.owner"))
        .expect("merged declaration_type_bindings");
    assert_eq!(
        owner_map.get(&Text::from("Shared")),
        Some(&Some(Text::from("core.Shared")))
    );
    assert_eq!(owner_map.get(&Text::from("Conflict")), Some(&None));
}

#[test]
fn identical_source_definition_functions_deduplicate_while_distinct_identities_survive() {
    let shared_identity = SourceDefinitionIdentity {
        version: 1,
        digest: [0xAA; 32],
        implementation_scope: Some([0x11; 32]),
    };
    let distinct_identity_a = SourceDefinitionIdentity {
        version: 1,
        digest: [0xBB; 32],
        implementation_scope: None,
    };
    let distinct_identity_b = SourceDefinitionIdentity {
        version: 1,
        digest: [0xCC; 32],
        implementation_scope: None,
    };

    // Module A defines `Result.map_err` (shared identity) and `helper` (digest 0xBB).
    let mut mod_a = VbcModule::new("core.base.result".to_string());
    let map_err_a = make_defined_fn(
        &mut mod_a,
        0,
        "core.base.result.Result.map_err",
        Some("core.base.result"),
        Some(shared_identity),
        &[Instruction::RetV],
    );
    let helper_a = make_defined_fn(
        &mut mod_a,
        1,
        "helper",
        Some("core.base.result"),
        Some(distinct_identity_a),
        &[Instruction::RetV],
    );
    mod_a.functions.push(map_err_a);
    mod_a.functions.push(helper_a);

    // Module B duplicates `Result.map_err` (same identity!), calls it from `caller`,
    // and defines `helper` with a DISTINCT digest (0xCC).
    let mut mod_b = VbcModule::new("user.app".to_string());
    let map_err_b = make_defined_fn(
        &mut mod_b,
        0,
        "core.base.result.Result.map_err",
        Some("core.base.result"),
        Some(shared_identity),
        &[Instruction::RetV],
    );
    let caller_b = make_defined_fn(
        &mut mod_b,
        1,
        "caller",
        Some("user.app"),
        None,
        &[
            Instruction::Call {
                dst: Reg(0),
                func_id: 0,
                args: RegRange {
                    start: Reg(1),
                    count: 0,
                },
            },
            Instruction::RetV,
        ],
    );
    let helper_b = make_defined_fn(
        &mut mod_b,
        2,
        "helper",
        Some("core.base.result"),
        Some(distinct_identity_b),
        &[Instruction::RetV],
    );
    mod_b.functions.push(map_err_b);
    mod_b.functions.push(caller_b);
    mod_b.functions.push(helper_b);

    let mut linker = VbcLinker::new("x86_64-unknown-linux-gnu");
    linker.add_user_module(mod_a).expect("add mod_a");
    linker.add_user_module(mod_b).expect("add mod_b");
    let merged = linker.finalize();

    // Identical `Result.map_err` collapsed to 1 function (FunctionId(0)).
    let map_err_fns: Vec<&FunctionDescriptor> = merged
        .functions
        .iter()
        .filter(|f| merged.get_string(f.name) == Some("core.base.result.Result.map_err"))
        .collect();
    assert_eq!(map_err_fns.len(), 1, "identical SourceDefinitionIdentity must deduplicate");

    // Distinct `helper` definitions MUST BOTH survive (negative control).
    let helper_fns: Vec<&FunctionDescriptor> = merged
        .functions
        .iter()
        .filter(|f| merged.get_string(f.name) == Some("helper"))
        .collect();
    assert_eq!(helper_fns.len(), 2, "distinct SourceDefinitionIdentity must NOT collapse");

    // `caller` in mod_b must redirect its call to mod_a's deduplicated `map_err` FunctionId.
    let caller = merged
        .functions
        .iter()
        .find(|f| merged.get_string(f.name) == Some("caller"))
        .expect("caller present");
    let slice = &merged.bytecode
        [caller.bytecode_offset as usize..(caller.bytecode_offset + caller.bytecode_length) as usize];
    let decoded = decode_instructions(slice).expect("decode caller");
    match &decoded[0] {
        Instruction::Call { func_id, .. } => {
            assert_eq!(*func_id, map_err_fns[0].id.0, "caller redirected to canonical deduped fid");
        }
        other => panic!("expected Call, got {other:?}"),
    }

    // All function IDs remain strictly dense & monotone.
    for (i, f) in merged.functions.iter().enumerate() {
        assert_eq!(f.id.0, i as u32);
    }
}
