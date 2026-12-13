use verum_vbc::{
    bytecode_remap::{IdRemap, rewrite_type_ref_ids},
    module::FunctionId,
    mono::{InstantiationRequest, TypeSubstitution},
    types::{ProtocolApplication, ProtocolId, TypeId, TypeParamId, TypeRef},
};

fn parameter(id: u16) -> TypeRef { TypeRef::Generic(TypeParamId(id)) }
fn projection(base: TypeRef, qualifier: TypeRef, argument: TypeRef) -> TypeRef {
    TypeRef::AssociatedProjection {
        base: Box::new(base),
        qualifier: Some(ProtocolApplication { protocol: ProtocolId(71), args: vec![qualifier] }),
        assoc: "Rows".into(), args: vec![argument],
    }
}

#[test]
fn nested_projection_substitution_preserves_local_and_outer_binders() {
    let input = TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1, params: vec![parameter(0)],
        return_type: Box::new(projection(parameter(1), parameter(2), parameter(0))),
        contexts: Default::default(),
    };
    let mut substitution = TypeSubstitution::empty();
    substitution.bind(TypeParamId(0), parameter(7));
    substitution.bind(TypeParamId(1), TypeRef::Concrete(TypeId::TEXT));
    let expected = TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1, params: vec![parameter(0)],
        return_type: Box::new(projection(parameter(8), TypeRef::Concrete(TypeId::TEXT), parameter(0))),
        contexts: Default::default(),
    };
    assert_eq!(substitution.apply(&input).unwrap(), expected);
}

#[test]
fn projection_cache_identity_includes_family_and_protocol_arguments() {
    let base = TypeRef::Concrete(TypeId(3100));
    let hash = |ty| InstantiationRequest::compute_hash(FunctionId(3), &[ty]);
    let initial = hash(projection(base.clone(), TypeRef::ConstValue(1), TypeRef::Concrete(TypeId::INT)));
    assert_ne!(initial, hash(projection(base.clone(), TypeRef::ConstValue(2), TypeRef::Concrete(TypeId::INT))));
    assert_ne!(initial, hash(projection(base, TypeRef::ConstValue(1), TypeRef::Concrete(TypeId::TEXT))));
}

#[test]
fn remapping_visits_all_projection_owners_without_rebinding_generics() {
    struct Relocate;
    impl IdRemap for Relocate {
        fn map_type_id(&self, id: TypeId) -> TypeId { TypeId(id.0 + 100) }
        fn map_protocol(&self, id: ProtocolId) -> ProtocolId { ProtocolId(id.0 + 200) }
    }
    let mut ty = projection(TypeRef::Concrete(TypeId(3000)),
        TypeRef::Instantiated { base: TypeId(3001), args: vec![parameter(5)] },
        TypeRef::Concrete(TypeId(3002)));
    rewrite_type_ref_ids(&mut ty, &Relocate);
    assert_eq!(ty, TypeRef::AssociatedProjection {
        base: Box::new(TypeRef::Concrete(TypeId(3100))),
        qualifier: Some(ProtocolApplication { protocol: ProtocolId(271), args: vec![
            TypeRef::Instantiated { base: TypeId(3101), args: vec![parameter(5)] },
        ] }),
        assoc: "Rows".into(), args: vec![TypeRef::Concrete(TypeId(3102))],
    });
}


#[test]
fn applied_projection_roundtrips_in_instruction_and_archive() {
    use verum_vbc::{Instruction, bytecode::{decode_instruction, encode_instruction},
        instruction::Reg, module::{FunctionDescriptor, VbcModule},
        serialize::serialize_module, deserialize::deserialize_module};
    let ty = projection(parameter(0), TypeRef::ConstValue(23),
        TypeRef::Tuple(vec![parameter(1), TypeRef::ConstValue(7)]));
    let instruction = Instruction::LoadT { dst: Reg(0), type_ref: ty.clone() };
    let mut bytes = Vec::new();
    encode_instruction(&instruction, &mut bytes);
    let mut offset = 0;
    assert_eq!(decode_instruction(&bytes, &mut offset).unwrap(), instruction);
    assert_eq!(offset, bytes.len());
    let mut module = VbcModule::new("transport".into());
    let name = module.intern_string("signature");
    let mut function = FunctionDescriptor::new(name);
    function.return_type = ty.clone();
    module.functions.push(function);
    let restored = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    assert_eq!(restored.functions[0].return_type, ty);
}

#[cfg(feature = "codegen")]
fn member_implementation(target: &str) -> verum_ast::source_implementation::AssociatedImplementationSource {
    let source = format!("implement Source for Carrier {{ type Item = {target}; }}");
    let ast = verum_fast_parser::Parser::new(&source).parse_module().unwrap();
    let verum_ast::ItemKind::Impl(declaration) = &ast.items[0].kind else { panic!("source implementation"); };
    verum_ast::source_implementation::AssociatedImplementationSource::new("projection_runtime".into(), declaration).unwrap()
}

#[cfg(feature = "codegen")]
fn load_projection(binding: Option<TypeRef>, args: Vec<TypeRef>) -> verum_vbc::module::VbcModule {
    use verum_vbc::{Instruction, bytecode::encode_instruction, instruction::Reg,
        module::{FunctionDescriptor, VbcModule}, types::{ProtocolImpl, TypeDescriptor, TypeKind}};
    let mut module = VbcModule::new("projection_runtime".into());
    let name = module.intern_string("Carrier");
    let mut carrier = TypeDescriptor { id: TypeId(3000), name, kind: TypeKind::Record, ..Default::default() };
    if let Some(body) = binding {
        let assoc = module.intern_string("Item");
        carrier.protocols.push(ProtocolImpl { source_implementation: Some(member_implementation("Text")), protocol: ProtocolId(3100), methods: vec![],
            associated_types: vec![(assoc, body)], application: None, protocol_args_text: vec![], type_param_fn_bounds: vec![] });
    }
    module.types.push(carrier);
    let name = module.intern_string("Source");
    let parsed = verum_fast_parser::Parser::new("type Source is protocol { type Item; };").parse_module().unwrap();
    let verum_ast::ItemKind::Type(source) = &parsed.items[0].kind else { panic!("protocol declaration") };
    module.types.push(TypeDescriptor { id: TypeId(3100), name, kind: TypeKind::Protocol,
        resource_discipline: source.resource_discipline(),
        source_declaration: Some(source.clone()), ..Default::default() });
    let name = module.intern_string("probe");
    let mut function = FunctionDescriptor::new(name);
    function.register_count = 1;
    for instruction in [Instruction::LoadT { dst: Reg(0), type_ref: TypeRef::AssociatedProjection {
        base: Box::new(TypeRef::Concrete(TypeId(3000))), qualifier: None, assoc: "Item".into(), args,
    } }, Instruction::Ret { value: Reg(0) }] { encode_instruction(&instruction, &mut module.bytecode); }
    function.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(function);
    module
}

#[test]
#[cfg(feature = "codegen")]
fn load_type_uses_the_associated_assignment_instead_of_its_receiver() {
    use verum_vbc::{interpreter::Interpreter, serialize::serialize_module, deserialize::deserialize_module};
    let module = load_projection(Some(TypeRef::Concrete(TypeId::TEXT)), vec![]);
    let restored = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for module in [module, restored] {
        let result = Interpreter::new(std::sync::Arc::new(module)).execute_function(FunctionId(0)).unwrap();
        assert_eq!(result.as_type_id(), TypeId::TEXT);
        assert_ne!(result.as_type_id(), TypeId(3000));
    }
}

#[test]
#[cfg(feature = "codegen")]
fn missing_or_unrepresented_family_never_loads_the_receiver_as_its_type() {
    use verum_vbc::interpreter::{Interpreter, InterpreterError};
    let mut erased = load_projection(Some(TypeRef::Concrete(TypeId::TEXT)), vec![]);
    erased.types.iter_mut().find(|ty| ty.id == TypeId(3100)).unwrap().source_declaration = None;
    let mut no_implementation = load_projection(Some(TypeRef::Concrete(TypeId::TEXT)), vec![]);
    no_implementation.types.iter_mut().find(|ty| ty.id == TypeId(3000)).unwrap().protocols[0].source_implementation = None;
    let mut defaulted = load_projection(Some(TypeRef::Concrete(TypeId::TEXT)), vec![]);
    let parsed = verum_fast_parser::Parser::new("type Source is protocol { type Item<T = Int>; };").parse_module().unwrap();
    let verum_ast::ItemKind::Type(source) = &parsed.items[0].kind else { panic!("family declaration") };
    defaulted.types.iter_mut().find(|ty| ty.id == TypeId(3100)).unwrap().source_declaration = Some(source.clone());
    for module in [load_projection(None, vec![]), erased, no_implementation, defaulted,
        load_projection(Some(TypeRef::Concrete(TypeId::TEXT)), vec![TypeRef::Concrete(TypeId::INT)])] {
        let error = Interpreter::new(std::sync::Arc::new(module)).execute_function(FunctionId(0)).unwrap_err();
        assert!(matches!(error, InterpreterError::InvalidBytecode { message, .. }
            if message.contains("declaration-owned binding")), "must explicitly refuse incomplete evidence");
    }
}

#[test]
fn truncated_applied_projection_bytecode_is_rejected_at_every_boundary() {
    use verum_vbc::{Instruction, bytecode::{decode_instruction, encode_instruction}, instruction::Reg};
    let instruction = Instruction::LoadT { dst: Reg(0), type_ref:
        projection(TypeRef::Concrete(TypeId(3000)), TypeRef::ConstValue(23), parameter(7)) };
    let mut bytes = Vec::new();
    encode_instruction(&instruction, &mut bytes);
    for end in 0..bytes.len() {
        assert!(decode_instruction(&bytes[..end], &mut 0).is_err(), "accepted truncation {end}");
    }
}

#[cfg(feature = "codegen")]
fn projected_receiver() -> verum_vbc::VbcModule {
    projected_receiver_with(None).unwrap()
}

#[cfg(feature = "codegen")]
fn projected_receiver_with(
    replacement: Option<(&str, &str)>,
) -> verum_vbc::codegen::CodegenResult<verum_vbc::VbcModule> {
    use verum_ast::ItemKind;
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};
    let source = r#"
module app;
mount core.base.protocols.Deref;
type Measure is protocol { type Product; };
type Numeric is ();
type Logical is ();
implement Measure for Numeric { type Product = Int; }
implement Measure for Logical { type Product = Bool; }

type Envelope<T> is { slot: T };
implement<T> Deref for Envelope<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.slot }
}
type Cell<T> is { value: T };
implement<T> Cell<T> {
    fn identity(&self) -> UInt64 { T.id }
}
type Job<F: Measure> is { source: F, cell: Envelope<Cell<F.Product>> };
implement<F: Measure> Job<F> {
    fn identity(&self) -> UInt64 { self.cell.identity() }
}
fn main() -> Int {
    let number: Job<Numeric> = Job {
        source: Numeric(), cell: Envelope { slot: Cell { value: 73 } },
    };
    let flag: Job<Logical> = Job {
        source: Logical(), cell: Envelope { slot: Cell { value: true } },
    };
    if number.identity() == Int.id && flag.identity() == Bool.id
        && number.identity() != flag.identity() { 73 } else { -1 }
}
"#;
    let source = match replacement {
        Some((from, to)) => source.replace(from, to),
        None => source.to_owned(),
    };
    let ast = verum_fast_parser::Parser::new(&source).parse_module().unwrap();
    let mut protocols =
        verum_fast_parser::Parser::new(include_str!("../../../core/base/protocols.vr"))
            .parse_module()
            .unwrap();
    protocols.items.retain(|item| match &item.kind {
        ItemKind::Module(module) => module.items.is_none(),
        ItemKind::Type(declaration) => declaration.name.as_str() == "Deref",
        _ => false,
    });
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("app"));
    let files = [&protocols, &ast];
    compiler.collect_unit_declarations(&files)?;
    compiler.resolve_pending_imports();
    compiler.compile_unit_items(&files, ItemFailurePolicy::Strict)?;
    compiler.finalize_module_from_state()
}

#[test]
#[cfg(feature = "codegen")]
fn a_local_deref_namesake_does_not_authorize_an_implicit_projection() {
    let error = projected_receiver_with(Some((
        "mount core.base.protocols.Deref;",
        "type Deref is protocol { type Target; fn deref(&self) -> &Self.Target; };",
    ))).unwrap_err();
    assert!(error.to_string().contains("method requires a declared shared dereference of the original place"), "{error}");
}

#[test]
#[cfg(feature = "codegen")]
fn symbolic_deref_target_must_match_the_selected_implementations_result() {
    let error = projected_receiver_with(Some(("type Target = T;", "type Target = Bool;")))
        .unwrap_err();
    assert!(error.to_string().contains("Deref method must return its declared Target"), "{error}");
}

#[cfg(feature = "codegen")]
fn replay_receiver(module: verum_vbc::VbcModule) -> verum_vbc::interpreter::InterpreterResult<verum_vbc::Value> {
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    verum_vbc::validate::validate_module(&module).unwrap();
    let entry = module.find_function_by_name("app.main").unwrap();
    verum_vbc::interpreter::Interpreter::new(module.into()).execute_function(entry)
}

#[test]
#[cfg(feature = "codegen")]
fn dereferenced_method_witness_selects_its_concrete_receivers_associated_member() {
    let module = projected_receiver();
    let job = module.find_function_by_name("app.Job.identity").unwrap();
    let fun = module.get_function(job).unwrap();
    let start = fun.bytecode_offset as usize;
    let body = &module.bytecode[start..start + fun.bytecode_length as usize];
    let instructions = verum_vbc::bytecode::decode_instructions(body).unwrap();
    let cell = module.find_function_by_name("app.Cell.identity").unwrap();
    let measure = module.types.iter().find(|ty| module.get_string(ty.name) == Some("Measure")).unwrap();
    assert!(instructions.iter().any(|op| match op {
        verum_vbc::Instruction::CallG { func_id, type_args, .. } if *func_id == cell.0 =>
            matches!(type_args.as_slice(), [TypeRef::AssociatedProjection { base, qualifier: Some(owner), assoc, args }]
                if **base == parameter(0) && owner.protocol.0 == measure.id.0 && owner.args.is_empty()
                    && assoc == "Product" && args.is_empty()),
        _ => false,
    }));
    assert_eq!(replay_receiver(module).unwrap().try_as_i64(), Some(73));
}

#[test]
#[cfg(feature = "codegen")]
fn conditional_equations_require_every_bound_and_keep_the_declaring_protocol() {
    use verum_vbc::{associated_types::resolve_projection, codegen::{CodegenConfig, VbcCodegen}};
    use verum_vbc::{deserialize::deserialize_module_validated, serialize::serialize_module};
    let ast = verum_fast_parser::Parser::new(r#"
        module bounds;
        type Project is protocol { type Item; };
        type Other is protocol { type Item; };
        type Permit is protocol {};
        type Both is { n: Int };
        type Missing is { n: Int };
        type Wrap<T> is { value: T };
        implement Project for Both { type Item = Int; }
        implement Other for Both { type Item = Bool; }
        implement Permit for Both {}
        implement Project for Missing { type Item = Int; }
        implement<T: Project + Permit> Project for Wrap<T> { type Item = T.Item; }
    "#).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("bounds"))
        .collect_declaration_interface(&[&ast]).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for module in [module, wire] {
        let id = |name| module.types.iter().find(|ty| module.get_string(ty.name) == Some(name)).unwrap().id;
        let project = ProtocolApplication { protocol: ProtocolId(id("Project").0), args: vec![] };
        let wrap = |name| TypeRef::instantiated(id("Wrap"), [TypeRef::Concrete(id(name))]);
        let item = |ty: &TypeRef| resolve_projection(&module, ty, Some(&project), "Item", &[]).unwrap();
        assert_eq!(item(&wrap("Missing")), None);
        let Some(TypeRef::AssociatedProjection { base, qualifier, assoc, args }) = item(&wrap("Both")) else {
            panic!("the declared projection was lost");
        };
        assert_eq!((base.as_ref(), qualifier.as_ref(), assoc.as_str(), args.len()),
            (&TypeRef::Concrete(id("Both")), Some(&project), "Item", 0));
        assert_eq!(item(&base), Some(TypeRef::Concrete(TypeId::INT)));

        let both = wrap("Both");
        let permit = id("Permit");
        let mut unrelated = module.clone();
        let foreign = unrelated.intern_string("unrelated");
        unrelated.types.iter_mut().find(|ty| ty.id == permit).unwrap().origin_module = Some(foreign);
        assert_eq!(resolve_projection(&unrelated, &both, Some(&project), "Item", &[]).unwrap(), None);
    }
}

#[test]
#[cfg(feature = "codegen")]
fn qualified_runtime_members_require_the_selected_unconditional_row() {
    use verum_vbc::{associated_types::resolve_projection, codegen::{CodegenConfig, VbcCodegen}};
    let ast = verum_fast_parser::Parser::new(r#"
        module app;
        type P is protocol { type Item; };
        type Q is protocol { type Item; };
        type Required is protocol {};
        type Value<T> is { value: T };
        type Special<T> is { value: T };
        type Conditional<T> is { value: T };
        implement<T> P for Value<T> { type Item = T; }
        implement<T> Q for Value<T> { type Item = Bool; }
        implement P for Special<Int> { type Item = Bool; }
        implement<T: Required> P for Conditional<T> { type Item = Bool; }
    "#).parse_module().unwrap();
    let mut module = VbcCodegen::with_config(CodegenConfig::new("app"))
        .collect_declaration_interface(&[&ast]).unwrap();
    let id = |name| module.types.iter().find(|ty| module.get_string(ty.name) == Some(name)).unwrap().id;
    let (p, q, value, special, conditional) = (id("P"), id("Q"), id("Value"), id("Special"), id("Conditional"));
    let item = module.intern_string("Item");
    // A carried equation cannot make the source head cover a different
    // argument or discharge an implementation requirement.
    for ty in [special, conditional] {
        let owner = module.types.iter_mut().find(|owner| owner.id == ty).unwrap();
        owner.protocols[0].associated_types = vec![(item, TypeRef::Concrete(TypeId::BOOL))];
    }
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    let qualified = |id: TypeId| ProtocolApplication { protocol: ProtocolId(id.0), args: vec![] };
    let (selected_p, selected_q) = (qualified(p), qualified(q));
    let byte = TypeRef::Concrete(TypeId::U8);
    fn resolve(
        module: &verum_vbc::VbcModule, ty: &TypeRef, qualifier: Option<&ProtocolApplication>, args: &[TypeRef],
    ) -> Option<TypeRef> {
        resolve_projection(module, ty, qualifier, "Item", args).unwrap()
    }
    for module in [module, wire] {
        let base = TypeRef::instantiated(value, [byte.clone()]);
        assert_eq!(resolve(&module, &base, None, &[]), None);
        assert_eq!(resolve(&module, &base, Some(&selected_p), &[]), Some(byte.clone()));
        assert_eq!(resolve(&module, &base, Some(&selected_q), &[]), Some(TypeRef::Concrete(TypeId::BOOL)));
        assert_eq!(resolve(&module, &base, Some(&selected_p), std::slice::from_ref(&byte)), None);
        let wrong = ProtocolApplication { protocol: ProtocolId(p.0), args: vec![byte.clone()] };
        assert_eq!(resolve(&module, &base, Some(&wrong), &[]), None);
        for owner in [special, conditional] {
            assert_eq!(resolve(&module, &TypeRef::instantiated(owner, [byte.clone()]), Some(&selected_p), &[]), None);
        }
    }
}

#[test]
#[cfg(feature = "codegen")]
fn erased_and_ambiguous_receiver_assignments_cannot_supply_witnesses() {
    use verum_vbc::interpreter::InterpreterError;
    for ambiguous in [false, true] {
        let mut module = projected_receiver();
        let index = module.types.iter().position(|ty| module.get_string(ty.name) == Some("Numeric")).unwrap();
        let owner = &mut module.types[index];
        if ambiguous {
            let mut competing = owner.protocols.iter().find(|p| !p.associated_types.is_empty()).unwrap().clone();
            let protocol = module.get_type(TypeId(competing.protocol.0)).unwrap().clone();
            let alternate_id = TypeId(module.types.iter().map(|ty| ty.id.0).max().unwrap() + 1);
            let name = module.intern_string("AlternateMeasure");
            let source = verum_fast_parser::Parser::new("type AlternateMeasure is protocol { type Product; };")
                .parse_module().unwrap();
            let verum_ast::ItemKind::Type(declaration) = &source.items[0].kind else { panic!("protocol") };
            module.types.push(verum_vbc::types::TypeDescriptor {
                id: alternate_id, name, source_declaration: Some(declaration.clone()), ..protocol
            });
            competing.protocol = ProtocolId(alternate_id.0);
            competing.associated_types[0].1 = TypeRef::Concrete(TypeId::BOOL);
            module.types[index].protocols.push(competing);
        } else {
            owner.protocols.clear();
        }
        let numeric = TypeRef::Concrete(module.types[index].id);
        assert_eq!(verum_vbc::associated_types::resolve_projection(&module, &numeric, None, "Product", &[]).unwrap(), None);
        // A missing or ambiguous witness must fail even when reflection is
        // requested separately from the ownership checks in the interpreter.
        let product = TypeRef::AssociatedProjection {
            base: Box::new(numeric),
            qualifier: None,
            assoc: "Product".into(),
            args: vec![],
        };
        assert_eq!(
            module.type_identity(&product).unwrap_err(),
            "type reflection requires a resolved projection witness",
        );
        let error = replay_receiver(module).unwrap_err();
        let InterpreterError::InvalidOperand { message } = &error else { panic!("{error}") };
        assert_eq!(
            message,
            "typed destruction lacks a concrete owned declaration: Numeric.Product for Job<Numeric> in app.main",
        );
    }
}

#[test]
#[cfg(feature = "codegen")]
fn nested_associated_witness_cycles_fail_before_loading_a_type_head() {
    use verum_vbc::interpreter::{Interpreter, InterpreterError};
    let mut module = load_projection(None, vec![]);
    let member = module.intern_string("Item");
    let projection = TypeRef::AssociatedProjection {
        base: Box::new(TypeRef::Concrete(TypeId(3000))), qualifier: None,
        assoc: "Item".into(), args: vec![],
    };
    let owner = module.types.iter_mut().find(|ty| ty.id == TypeId(3000)).unwrap();
    owner.protocols.push(verum_vbc::types::ProtocolImpl {
        source_implementation: Some(member_implementation("(Carrier.Item, Carrier.Item)")), protocol: ProtocolId(3100), methods: vec![],
        associated_types: vec![(member, TypeRef::Tuple(vec![projection.clone(), projection.clone()]))],
        application: None,
        protocol_args_text: vec![], type_param_fn_bounds: vec![],
    });
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    use verum_vbc::{copy_plan, drop_plan, types::{CbgrTier, Mutability}};
    let owned = TypeRef::Tuple(vec![projection.clone()]);
    assert!(copy_plan::build(&restored, &owned).is_err());
    assert!(drop_plan::build(&restored, &owned).is_err());
    let reference = TypeRef::reference(projection, Mutability::Immutable, CbgrTier::Tier0);
    let signature = TypeRef::Function {
        params: vec![reference.clone()], return_type: Box::new(TypeRef::Concrete(TypeId::UNIT)),
        is_async: false, contexts: Default::default(),
    };
    assert!(copy_plan::build(&restored, &signature).is_err());
    assert!(drop_plan::build(&restored, &signature).is_err());
    let borrowed = TypeRef::Tuple(vec![reference]);
    assert_eq!(restored.resource_discipline(&borrowed), verum_common::ResourceDiscipline::Unrestricted);
    let plan = copy_plan::build(&restored, &borrowed).unwrap();
    assert!(matches!(plan.nodes.as_slice(), [copy_plan::CopyNode::Record { .. }, copy_plan::CopyNode::Identity]));
    let drop_plan::DropPlan::Record { fields, .. } = drop_plan::build(&restored, &borrowed).unwrap()
        else { panic!("tuple cleanup"); };
    assert!(matches!(fields.as_slice(), [drop_plan::DropPlan::Ignore]));
    let error = Interpreter::new(restored.into()).execute_function(FunctionId(0)).unwrap_err();
    assert!(matches!(&error, InterpreterError::InvalidBytecode { message, .. }
        if message.contains("associated-type expansion") && message.contains("limit")), "{error}");
}
