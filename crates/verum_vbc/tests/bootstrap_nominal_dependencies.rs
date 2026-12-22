#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, CodegenErrorKind, CodegenResult, VbcCodegen};
use verum_vbc::module::VbcModule;
use verum_vbc::types::{TypeId, TypeRef};

fn source(text: &str) -> verum_ast::Module {
    Parser::new(text).parse_module().expect("parse source")
}
fn producer(name: &str, text: &str) -> VbcModule {
    VbcCodegen::with_config(CodegenConfig::new(name))
        .compile_module(&source(text))
        .expect("producer")
}
fn import(text: &str, available: &[&VbcModule]) -> VbcModule {
    compile_boundary(text, available, true)
}
fn compile_boundary(text: &str, available: &[&VbcModule], carry_nominals: bool) -> VbcModule {
    try_compile_boundary(text, available, carry_nominals).expect("compile consumer")
}
fn try_compile_boundary(text: &str, available: &[&VbcModule], carry_nominals: bool) -> CodegenResult<VbcModule> {
    let ast = source(text);
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    for i in 0..400 {
        codegen
            .ctx_mut()
            .intern_string_raw(&format!("foreign_pool_{i}"));
    }
    if carry_nominals {
        codegen
            .import_bootstrap_nominal_dependencies(&[&ast], available)?;
    }
    codegen
        .collect_unit_declarations(&[&ast])?;
    codegen.compile_function_bodies(&ast)
}
fn descriptor<'a>(module: &'a VbcModule, name: &str) -> &'a verum_vbc::types::TypeDescriptor {
    module
        .types
        .iter()
        .find(|ty| module.strings.get(ty.name) == Some(name))
        .expect(name)
}
fn named_id(module: &VbcModule, name: &str) -> TypeId {
    descriptor(module, name).id
}

#[test]
fn implicit_prelude_uses_the_selected_export_and_respects_explicit_mounts() {
    let provider = producer("sample.source", "module sample.source; public type Parcel<T> is { value: T };");
    let decoy = producer("sample.other", "module sample.other; public type Parcel<T> is { other: T };");
    for (mount, visible) in [("", true), ("mount core.prelude.Other;", false)] {
        let ast = source(&format!("module consumer; {mount} fn keep<T>(value: Parcel<T>) -> Int {{ 1 }}"));
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        compiler.import_bootstrap_nominal_dependencies_with_resolver(
            &[&ast], &[&decoy, &provider], |path| {
                (path == "core.prelude.Parcel").then(|| "sample.source.Parcel".into())
            },
        ).unwrap();
        if !visible {
            let error = compiler.collect_unit_declarations(&[&ast]).unwrap_err();
            assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(message)
                if message.contains("unresolved nominal type 'Parcel'")), "{error}");
            continue;
        }
        compiler.collect_unit_declarations(&[&ast]).unwrap();
        let module = compiler.compile_function_bodies(&ast).unwrap();
        let keep = module.get_function(module.find_function_by_name("consumer.keep").unwrap()).unwrap();
        let declared = &keep.semantic_parameter_types().unwrap()[0];
        let Some(TypeRef::Instantiated { base, args }) = declared else { panic!("{declared:?}") };
        assert_eq!(args.as_slice(), &[TypeRef::Generic(keep.type_params[0].id)]);
        let owner = module.get_type(*base).unwrap().origin_module.unwrap();
        assert_eq!(module.get_string(owner), Some("sample.source"));
    }
}

#[test]
fn relative_mounts_preserve_the_source_nominal_owner() {
    let owner = producer("core.handles", "module core.handles; public type Handle is { raw: Int };");
    let stranger = producer("unrelated", "module unrelated; public type Handle is { raw: Bool };");
    for (scope, mount) in [
        ("core.provider.file", "core.handles.Handle"),
        ("core.provider.file", "super.super.handles.Handle"),
        ("core.provider.file", "cog.handles.Handle"),
        ("core", ".handles.Handle"),
    ] {
        let ast = source(&format!(
            "module {scope}; mount {mount} as Owned; fn accept(x: Owned) -> Int {{ 7 }}"
        ));
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(scope));
        codegen.import_bootstrap_nominal_dependencies(&[&ast], &[&stranger, &owner]).unwrap();
        codegen.collect_unit_declarations(&[&ast]).unwrap();
        let module = codegen.compile_function_bodies(&ast).unwrap();
        let handle = descriptor(&module, "Handle");
        assert_eq!(module.strings.get(handle.origin_module.unwrap()), Some("core.handles"), "{mount}");
        let function = module.functions.iter().find(|f|
            module.strings.get(f.name).is_some_and(|name| name.ends_with(".accept"))).unwrap();
        assert_eq!(function.params[0].type_ref,
            TypeRef::Concrete(handle.id), "{mount}");
    }
}

#[test]
fn wildcard_mounts_preserve_exact_public_type_authority() {
    let owner = producer("core.handles", "module core.handles; public type Handle is { raw: Int };");
    let stranger = producer("unrelated", "module unrelated; public type Handle is { raw: Bool };");
    for mount in ["core.handles.*", "super.super.handles.*", "cog.handles.*"] {
        let module = import(&format!("module core.provider.file; mount {mount}; fn accept(x: Handle) -> Int {{ 7 }}"), &[&stranger, &owner]);
        let function = module.functions.iter().find(|f| module.strings.get(f.name).is_some_and(|n| n.ends_with(".accept"))).unwrap();
        let ty = function.semantic_parameter_types().unwrap()[0].as_ref().unwrap_or_else(|| panic!("{mount}: no declaration"));
        let declaration = module.get_type(ty.base_type_id().unwrap()).unwrap();
        assert_eq!(module.strings.get(declaration.origin_module.unwrap()), Some("core.handles"));
    }
}

#[test]
fn wildcard_ambiguity_and_private_names_never_become_ownership_evidence() {
    let left = producer("left", "module left; public type Handle is { raw: Int }; type Hidden is { raw: Int };");
    let right = producer("right", "module right; public type Handle is { raw: Bool };");
    for (mount, ty) in [("mount left.*; mount right.*;", "Handle"), ("mount left.*;", "Hidden")] {
        let error = try_compile_boundary(&format!("module consumer; {mount} fn accept(x: {ty}) -> Int {{ 7 }}"), &[&left, &right], true)
            .err().expect("ambiguous or private source type must refuse before publication");
        assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(message)
            if message.contains(&format!("unresolved nominal type '{ty}'"))), "{mount}: {error}");
    }
}

#[test]
fn explicit_mount_and_local_declaration_override_wildcard_ambiguity() {
    let left = producer("left", "module left; public type Handle is { raw: Int };");
    let right = producer("right", "module right; public type Handle is { raw: Bool };");
    for (declaration, owner) in [("mount left.Handle;", "left"), ("type Handle is { raw: Text };", "consumer")] {
        let module = import(&format!("module consumer; mount left.*; mount right.*; {declaration} fn accept(x: Handle) -> Int {{ 7 }}"), &[&left, &right]);
        let function = module.functions.iter().find(|f| module.strings.get(f.name).is_some_and(|n| n.ends_with(".accept"))).unwrap();
        let ty = function.semantic_parameter_types().unwrap()[0].as_ref().unwrap();
        let declaration = module.get_type(ty.base_type_id().unwrap()).unwrap();
        assert_eq!(module.strings.get(declaration.origin_module.unwrap()), Some(owner));
    }
}

#[test]
fn nested_nominal_function_signature_survives_bootstrap_import() {
    let dependency = producer(
        "alpha",
        "module alpha; public type Handle<T> is { item: T }; public type Batch<T> is { head: T }; type Unused is { x: Int };",
    );
    let text = "module consumer; mount alpha.{Handle, Batch}; type Local is { value: Int }; fn accept(x: Batch<Handle<Local>>) -> Int { 7 }";
    // Omitting the dependency's declaration must refuse; an opaque pointer
    // cannot stand in for either of these nominal signature positions.
    let missing = try_compile_boundary(text, &[&dependency], false)
        .err().expect("missing nominal declarations must refuse");
    assert!(matches!(&missing.kind, CodegenErrorKind::InvalidSourceSignature(message)
        if message.contains("unresolved nominal type 'Batch'")), "{missing}");
    let result = import(text, &[&dependency]);
    let function = result
        .functions
        .iter()
        .find(|f| {
            result
                .strings
                .get(f.name)
                .is_some_and(|name| name == "accept" || name.ends_with(".accept"))
        })
        .unwrap();
    assert_eq!(
        function.params[0].type_ref,
        TypeRef::Instantiated {
            base: named_id(&result, "Batch"),
            args: vec![TypeRef::Instantiated {
                base: named_id(&result, "Handle"),
                args: vec![TypeRef::Concrete(named_id(&result, "Local"))]
            }]
        }
    );
    assert!(
        !result
            .types
            .iter()
            .any(|ty| result.strings.get(ty.name) == Some("Unused"))
    );
    assert_eq!(
        result
            .strings
            .get(descriptor(&result, "Handle").fields[0].name),
        Some("item")
    );
}

#[test]
fn structural_dependency_closure_uses_source_ids_and_string_pool() {
    let dependency = producer(
        "alpha",
        "module alpha; type Leaf is { value: Int }; public type Wrapper is { nested: Leaf }; type Other is { x: Int, y: Int };",
    );
    let result = import(
        "module consumer; mount alpha.Wrapper; fn accept(x: Wrapper) -> Int { 7 }",
        &[&dependency],
    );
    assert_eq!(
        descriptor(&result, "Wrapper").fields[0].type_ref,
        TypeRef::Concrete(named_id(&result, "Leaf"))
    );
    assert_eq!(
        result
            .strings
            .get(descriptor(&result, "Wrapper").fields[0].type_name),
        Some("Leaf")
    );
    assert_eq!(
        result
            .strings
            .get(descriptor(&result, "Leaf").fields[0].name),
        Some("value")
    );
}

#[test]
fn distinct_qualified_dependencies_remain_distinct_in_both_orders() {
    let alpha = producer("alpha", "module alpha; public type Envelope is { left: Int };");
    let beta = producer(
        "beta",
        "module beta; public type Envelope is { right: Text, extra: Int };",
    );
    for available in [&[&alpha, &beta][..], &[&beta, &alpha][..]] {
        let result = import(
            "module consumer; mount alpha; mount beta; fn accept(a: alpha.Envelope, b: beta.Envelope) -> Int { 7 }",
            available,
        );
        let function = result
            .functions
            .iter()
            .find(|f| {
                result
                    .strings
                    .get(f.name)
                    .is_some_and(|name| name == "accept" || name.ends_with(".accept"))
            })
            .unwrap();
        assert_ne!(function.params[0].type_ref, function.params[1].type_ref);
        let count = result
            .types
            .iter()
            .filter(|ty| {
                result
                    .strings
                    .get(ty.name)
                    .is_some_and(|name| name.ends_with("Envelope"))
            })
            .count();
        assert_eq!(count, 2);
    }
}

#[test]
fn declared_generic_shadows_a_foreign_nominal_with_the_same_name() {
    let dependency = producer(
        "alpha",
        "module alpha; public type Handle<T> is { item: T }; type T is { value: Int };",
    );
    let result = import(
        "module consumer; mount alpha.Handle; fn accept<T>(x: Handle<T>) -> T { x.item }",
        &[&dependency],
    );
    let function = result
        .functions
        .iter()
        .find(|f| {
            result
                .strings
                .get(f.name)
                .is_some_and(|name| name == "accept" || name.ends_with(".accept"))
        })
        .unwrap();
    assert_eq!(
        function.params[0].type_ref,
        TypeRef::Instantiated {
            base: named_id(&result, "Handle"),
            args: vec![TypeRef::Generic(verum_vbc::types::TypeParamId(0))]
        }
    );
}

#[test]
fn missing_user_id_is_rejected_instead_of_reused_in_consumer_pool() {
    let mut dependency = producer("alpha", "module alpha; public type Wrapper is { value: Int };");
    let ty = dependency
        .types
        .iter_mut()
        .find(|ty| dependency.strings.get(ty.name) == Some("Wrapper"))
        .unwrap();
    ty.fields[0].type_ref = TypeRef::Concrete(TypeId(87654));
    let ast =
        source("module consumer; mount alpha.Wrapper; fn accept(value: Wrapper) -> Int { 1 }");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    let error = codegen
        .import_bootstrap_nominal_dependencies(&[&ast], &[&dependency])
        .expect_err("unknown id");
    assert!(
        error.to_string().contains("unknown source TypeId 87654"),
        "{error}"
    );
}

#[test]
fn source_function_ids_are_never_copied_as_consumer_function_ids() {
    let mut dependency = producer(
        "alpha",
        "module alpha; public type Wrapper is { value: Int }; fn foreign() -> Int { 1 }",
    );
    let foreign = dependency
        .functions
        .iter()
        .find(|f| {
            dependency
                .strings
                .get(f.name)
                .is_some_and(|n| n.ends_with("foreign"))
        })
        .unwrap()
        .id
        .0;
    let wrapper = dependency
        .types
        .iter_mut()
        .find(|ty| dependency.strings.get(ty.name) == Some("Wrapper"))
        .unwrap();
    wrapper.drop_fn = Some(foreign);
    wrapper.clone_fn = Some(foreign);
    let ast = source("module consumer; mount alpha.Wrapper; fn accept(x: Wrapper) -> Int { 7 }");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    // Same raw number and bare name deliberately belong to a different owner.
    codegen.ctx_mut().register_function(
        "foreign".to_owned(),
        verum_vbc::codegen::context::FunctionInfo {
            callable_signature: None,
            id: verum_vbc::module::FunctionId(foreign),
            ..Default::default()
        },
    );
    codegen
        .import_bootstrap_nominal_dependencies(&[&ast], &[&dependency])
        .unwrap();
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    let result = codegen.compile_function_bodies(&ast).unwrap();
    assert_eq!(descriptor(&result, "Wrapper").drop_fn, None);
    assert_eq!(descriptor(&result, "Wrapper").clone_fn, None);
}

#[test]
fn dependency_closure_keeps_methods_from_duplicate_declaration_carriers() {
    let mut dependency = producer("alpha", r#"
        module alpha;
        public type Owner is { value: Int };
        type First is { value: Int };
        type Second is { value: Int };
        type Stranger is { value: Int };
        implement Owner {
            fn first(&self) -> First { First { value: self.value } }
            fn second(&self) -> Second { Second { value: self.value } }
        }
        implement Stranger { fn unrelated(&self) -> Int { self.value } }
    "#);
    let mut imported = descriptor(&dependency, "Owner").clone();
    imported.id = TypeId(70000);
    imported.name = dependency.strings.intern("alpha.Owner");
    for function in &mut dependency.functions {
        match dependency.strings.get(function.name) {
            Some(name) if name.ends_with("Owner.second") => {
                function.parent_type = Some(imported.id);
            }
            Some(name) if name.ends_with("Stranger.unrelated") => {
                // Unselected methods must not expand the dependency closure.
                function.return_type = TypeRef::Concrete(TypeId(87654));
            }
            _ => {}
        }
    }
    for imported_first in [false, true] {
        let mut dependency = dependency.clone();
        if imported_first { dependency.types.insert(0, imported.clone()); }
        else { dependency.types.push(imported.clone()); }
        let result = import(
            "module consumer; mount alpha.Owner; fn accept(x: Owner) -> Int { 7 }",
            &[&dependency],
        );
        descriptor(&result, "First");
        descriptor(&result, "Second");
        assert!(!result.types.iter().any(|ty| result.strings.get(ty.name) == Some("Stranger")));
    }
}

#[test]
fn method_signature_closure_and_registry_return_use_consumer_type_ids() {
    let dependency = producer(
        "alpha",
        "module alpha; type Hidden is { value: Int }; public type Wrapper is { value: Int }; implement Wrapper { fn reveal(&self) -> Hidden { Hidden { value: self.value } } }",
    );
    let ast = source("module consumer; mount alpha.Wrapper; fn accept(x: Wrapper) -> Int { 7 }");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    let original = dependency
        .functions
        .iter()
        .find(|f| {
            dependency
                .strings
                .get(f.name)
                .is_some_and(|n| n.ends_with("Wrapper.reveal"))
        })
        .unwrap();
    codegen.ctx_mut().register_function(
        "alpha.Wrapper.reveal".to_owned(),
        verum_vbc::codegen::context::FunctionInfo {
            callable_signature: None,
            id: verum_vbc::module::FunctionId(9123),
            return_type: Some(original.return_type.clone()),
            ..Default::default()
        },
    );
    codegen
        .import_bootstrap_nominal_dependencies(&[&ast], &[&dependency])
        .unwrap();
    let carried = codegen.ctx_mut().functions["alpha.Wrapper.reveal"]
        .return_type
        .clone()
        .unwrap();
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    let result = codegen.compile_function_bodies(&ast).unwrap();
    assert_eq!(carried, TypeRef::Concrete(named_id(&result, "Hidden")));
}

#[test]
fn missing_explicit_mount_does_not_import_a_same_leaf_ancestor() {
    let dependency = producer("alpha", "module alpha; public type Wrapper is { value: Int };");
    let ast = source("module consumer; mount alpha.child.Wrapper; fn accept(x: Wrapper) -> Int { 7 }");
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    assert_eq!(compiler.import_bootstrap_nominal_dependencies(&[&ast], &[&dependency]).unwrap(), 0,
        "the missing child cannot import its ancestor's same-leaf declaration");
    let error = compiler.collect_unit_declarations(&[&ast]).unwrap_err();
    assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(message)
        if message.contains("unresolved nominal type 'Wrapper'")), "{error}");
}

#[test]
fn mount_aliases_preserve_both_qualified_nominal_owners() {
    let alpha = producer("alpha", "module alpha; public type Envelope is { left: Int };");
    let beta = producer("beta", "module beta; public type Envelope is { right: Text };");
    let result = import(
        "module consumer; mount alpha.Envelope as A; mount beta.Envelope as B; fn accept(a: A, b: B) -> Int { 7 }",
        &[&alpha, &beta],
    );
    let function = result
        .functions
        .iter()
        .find(|f| {
            result
                .strings
                .get(f.name)
                .is_some_and(|name| name.ends_with("accept"))
        })
        .unwrap();
    assert_ne!(function.params[0].type_ref, function.params[1].type_ref);
    assert!(!matches!(
        function.params[0].type_ref,
        TypeRef::Concrete(TypeId::PTR)
    ));
    assert!(!matches!(
        function.params[1].type_ref,
        TypeRef::Concrete(TypeId::PTR)
    ));
}

#[test]
fn promoted_names_and_originless_descriptors_keep_identity_on_reimport() {
    let mut dependency = producer("alpha", "module alpha; public type Wrapper is { value: Int };");
    let promoted = dependency.strings.intern("alpha.Wrapper");
    let ty = dependency
        .types
        .iter_mut()
        .find(|ty| dependency.strings.get(ty.name) == Some("Wrapper"))
        .unwrap();
    ty.name = promoted;
    ty.origin_module = None;
    let source = "module consumer; mount alpha.Wrapper; fn accept(x: Wrapper) -> Int { 7 }";
    let first = import(source, &[&dependency]);
    let second = import(source, &[&first]);
    let wrapper = descriptor(&second, "Wrapper");
    assert_eq!(
        wrapper.origin_module.and_then(|id| second.strings.get(id)),
        Some("alpha")
    );
    let function = second
        .functions
        .iter()
        .find(|f| {
            second
                .strings
                .get(f.name)
                .is_some_and(|name| name.ends_with("accept"))
        })
        .unwrap();
    assert_eq!(function.params[0].type_ref, TypeRef::Concrete(wrapper.id));
}

#[test]
fn explicit_nested_hole_binds_the_imported_nominal_in_the_call_witness() {
    use verum_vbc::{bytecode::decode_instruction, instruction::Instruction};
    let dependency = producer(
        "alpha",
        "module alpha; public type Handle<T> is { item: T }; public type Batch<T> is { head: T };",
    );
    let text = r#"
module consumer;
mount alpha.{Handle, Batch};
type Local is { value: Int };
type Factory is { marker: Int };
implement Factory { fn make<C>(self) -> C { C.default() } }
fn probe(factory: Factory) -> Int {
    let result: Batch<Handle<Local>> = factory.make<Batch<_>>();
    7
}
"#;
    let result = import(text, &[&dependency]);
    let function = result
        .functions
        .iter()
        .find(|f| {
            result
                .strings
                .get(f.name)
                .is_some_and(|name| name.ends_with("probe"))
        })
        .unwrap();
    let mut pc = function.bytecode_offset as usize;
    let end = pc + function.bytecode_length as usize;
    let expected = TypeRef::Instantiated {
        base: named_id(&result, "Batch"),
        args: vec![TypeRef::Instantiated {
            base: named_id(&result, "Handle"),
            args: vec![TypeRef::Concrete(named_id(&result, "Local"))],
        }],
    };
    let mut witnesses = Vec::new();
    while pc < end {
        if let Instruction::CallG { type_args, .. } =
            decode_instruction(&result.bytecode, &mut pc).unwrap()
        {
            witnesses.push(type_args);
        }
    }
    assert_eq!(witnesses, vec![vec![expected]]);
}

fn bundled_sum_patterns(
    pattern: &str,
    local_first: bool,
) -> verum_vbc::codegen::CodegenResult<VbcModule> {
    let provider = producer("crypto", "module crypto; public type Algorithm is Alpha | Extra | Shared;");
    let local = source(r#"
        module bundle.internal_alg;
        type Algorithm is Shared | Alpha | SiblingOnly;
        fn local_tag(a: Algorithm) -> Int { match a { Algorithm.Shared => 7, _ => 0 } }
    "#);
    let consumer = source(&format!(
        "module bundle.keys;
         mount crypto.{{Algorithm}};
         fn imported_tag(a: &Algorithm) -> Int {{ match a {{ Algorithm.{pattern} => 9, _ => 0 }} }}"
    ));
    let files = if local_first { [&local, &consumer] } else { [&consumer, &local] };
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("bundle"));
    codegen.import_bootstrap_nominal_dependencies(&files, &[&provider])?;
    codegen.collect_unit_declarations(&files)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&files, verum_vbc::codegen::ItemFailurePolicy::Strict)?;
    codegen.finalize_module_from_state()
}

#[test]
fn sibling_sum_does_not_shadow_a_files_explicit_mount() {
    use verum_vbc::{Instruction, bytecode::decode_instructions};
    for local_first in [false, true] {
        for (variant, expected) in [("Shared", 2), ("Extra", 1)] {
            let module = bundled_sum_patterns(variant, local_first).unwrap();
            let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
            let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
            for (name, tag) in [
                ("bundle.keys.imported_tag", expected),
                ("bundle.internal_alg.local_tag", 0),
            ] {
                let id = module.find_function_by_name(name).unwrap();
                let function = module.get_function(id).unwrap();
                let start = function.bytecode_offset as usize;
                let end = start + function.bytecode_length as usize;
                let ops = decode_instructions(&module.bytecode[start..end]).unwrap();
                assert!(ops.iter().any(|op| matches!(op, Instruction::IsVar { tag: actual, .. } if *actual == tag)),
                    "{name}: expected tag {tag}, got {ops:?}");
            }
        }
    }
    assert!(bundled_sum_patterns("SiblingOnly", true).is_err());
}

fn awaited_bound_pattern(body: &str) -> verum_vbc::codegen::CodegenResult<VbcModule> {
    let sums = producer("package", "
        module package.sums;
        public type First<T> is Empty | Good(T);
        public type Second<T> is Good(T) | Empty;
        public type RemoteValue is Empty | Ready(Int);
        public type Remote is protocol { async fn fetch(&self) -> RemoteValue; };
    ");
    let ast = source(&format!(
        "module service.adapter;
         mount package.sums.{{First, Second, Remote}};
         type Endpoint is protocol {{ async fn invoke(&self) -> First<Int>; }};
         type Other<T> is protocol {{ async fn invoke(&self) -> Second<T>; }};
         type Adapter<R> is {{ inner: R }};
         {body}"
    ));
    let files = [&ast];
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("service"));
    codegen.import_bootstrap_nominal_dependencies(&files, &[&sums])?;
    codegen.collect_unit_declarations(&files)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&files, verum_vbc::codegen::ItemFailurePolicy::Strict)?;
    codegen.finalize_module_from_state()
}

#[test]
fn awaited_protocol_method_uses_the_receiver_binders_declared_result() {
    use verum_vbc::{Instruction, bytecode::decode_instructions};
    let module = awaited_bound_pattern("
        type RemoteValue is Ready(Int) | Empty;
        async fn remote<R: Remote>(item: R) -> Int {
            match item.fetch().await { Ready(n) => n, _ => 0 }
        }
        implement<R: Endpoint> Adapter<R> {
            async fn from_field(&self) -> Int {
                match self.inner.invoke().await { Good(n) => n, _ => 0 }
            }
            async fn shadow<R: Other<Int>>(&self, item: R) -> Int {
                match item.invoke().await { Good(n) => n, _ => 0 }
            }
        }
        async fn from_argument<R>(item: R) -> Int where type R: Endpoint {
            match item.invoke().await { Good(n) => n, _ => 0 }
        }
    ").unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    for (name, tag) in [("from_field", 1), ("shadow", 0), ("from_argument", 1), ("remote", 1)] {
        let function = module.functions.iter().find(|f| module.strings.get(f.name)
            .is_some_and(|path| path.rsplit('.').next() == Some(name))).unwrap();
        let start = function.bytecode_offset as usize;
        let ops = decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize]).unwrap();
        assert!(ops.iter().any(|op| matches!(op, Instruction::IsVar { tag: actual, .. } if *actual == tag)),
            "{name}: {ops:?}");
    }
}

#[test]
fn awaited_protocol_result_rejects_an_absent_variant() {
    let err = awaited_bound_pattern("
        type Unrelated is Absent(Int) | Nope;
        implement<R: Endpoint> Adapter<R> {
            async fn handle(&self) -> Int {
                match self.inner.invoke().await { Absent(n) => n, _ => 0 }
            }
        }
    ").unwrap_err().to_string();
    assert!(err.contains("no declared tag") && err.contains("Absent") && err.contains("First"), "{err}");
}

#[test]
fn awaited_protocol_result_refuses_ambiguous_or_uninstantiated_bounds() {
    for (declaration, bounds, reason) in [
        ("type Unrelated is Good(Int) | None;", "Endpoint + Other<Int>", "ambiguous protocol method"),
        ("type Child is protocol extends Other {};", "Child", "no declared protocol method `invoke`"),
    ] {
        let err = awaited_bound_pattern(&format!(
            "{declaration}
             async fn handle<R: {bounds}>(item: R) -> Int {{
                 match item.invoke().await {{ Good(n) => n, _ => 0 }}
             }}"
        )).unwrap_err().to_string();
        assert!(err.contains(reason), "{bounds}: {err}");
    }
}

#[test]
fn inherited_async_result_keeps_its_declared_parent_argument_through_wire() {
    use verum_vbc::{Instruction, bytecode::decode_instructions};
    let module = awaited_bound_pattern("
        type Child is protocol extends Other<Int> {};
        async fn handle<R: Child>(item: R) -> Int {
            match item.invoke().await { Good(n) => n, _ => 0 }
        }
    ").unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    for module in [module, wire] {
        let function = module.find_function_by_name("service.adapter.handle").unwrap();
        let function = module.get_function(function).unwrap();
        let start = function.bytecode_offset as usize;
        let ops = decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize]).unwrap();
        assert!(ops.iter().any(|op| matches!(op, Instruction::CallM { method_id, .. }
            if module.get_string(verum_vbc::types::StringId(*method_id)) == Some("dyn:service.adapter.Other.invoke"))));
        let tags: verum_common::List<_> = ops.iter().filter_map(|op| match op {
            Instruction::IsVar { tag, .. } => Some(*tag), _ => None,
        }).collect();
        assert_eq!(tags.as_slice(), [0], "the selected Other<Int> returns Second<Int>, not First<Int>");
    }
}

#[test]
fn nested_record_pattern_tests_use_the_declared_field_owner() {
    use verum_vbc::instruction::Instruction;
    let compile = |inner: &str| {
        let ast = source(&format!("module test;
            type Phase is Idle | Busy;
            type Fault is Busy | Foreign | Delayed {{ phase: Phase }};
            type Packet<T> is {{ phase: T }};
            fn variant(x: Fault) -> Int {{ match x {{ Delayed {{ phase: {inner} }} => 1, _ => 0 }} }}
            fn record(x: Packet<Phase>) -> Int {{ match x {{ Packet {{ phase: {inner} }} => 1, _ => 0 }} }}
        "));
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("test"));
        codegen.collect_unit_declarations(&[&ast]).unwrap();
        codegen.compile_unit_items(&[&ast], verum_vbc::codegen::ItemFailurePolicy::Strict)?;
        codegen.finalize_module_from_state()
    };
    let module = compile("Busy").unwrap();
    for (name, expected) in [("test.variant", vec![2, 1]), ("test.record", vec![1])] {
        let function = module.get_function(module.find_function_by_name(name).unwrap()).unwrap();
        let start = function.bytecode_offset as usize;
        let body = &module.bytecode[start..start + function.bytecode_length as usize];
        let tags: Vec<_> = verum_vbc::bytecode::decode_instructions(body).unwrap()
            .into_iter().filter_map(|op| match op {
                Instruction::IsVar { tag, .. } => Some(tag),
                _ => None,
            }).collect();
        assert_eq!(tags, expected, "{name}");
    }
    compile("Idle").expect("member of the nested field only");
    assert!(compile("Foreign").is_err(), "an outer variant cannot belong to Phase");
}

#[test]
fn database_error_retry_policy_executes_against_the_declared_timeout_phase() {
    let mut error_source = include_str!("../../../core/database/common/error.vr").to_owned();
    error_source.push_str("
        fn check_retry_policy() -> Int {
            let statement = DbError.TimedOut { phase: TimeoutPhase.TpStatement };
            let connect = DbError.TimedOut { phase: TimeoutPhase.TpConnect };
            if statement.is_retryable() && !connect.is_retryable() { 42 } else { 0 }
        }
    ");
    let errors = source(&error_source);
    let core = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../core");
    let path = core.join("database/common/error.vr");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("core.database.common"));
    let module = codegen.compile_module_with_mounts(
        &errors, path.to_str().unwrap(), core.to_str().unwrap(),
    ).unwrap();
    let entry = module.find_function_by_name("core.database.common.error.check_retry_policy").unwrap();
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry).unwrap();
    assert_eq!(value.try_as_i64(), Some(42));
}

#[test]
fn module_qualified_patterns_use_the_scrutinees_declaring_sum() {
    use verum_vbc::{Instruction, bytecode::decode_instructions, codegen::ItemFailurePolicy};
    let columns = producer("wire", "
        module wire.columns;
        public type Row is { reserved: Int, value: Int };
        public type Cell is Null | Textual(Row) | Binary(Row) | Marked { reserved: Int, value: Int };
    ");
    let foreign = producer("wire", "
        module wire.another;
        public type Row is { value: Int, reserved: Int };
        public type Cell is Textual(Row) | Marked { value: Int, reserved: Int } | Null;
    ");
    let compile = |pattern: &str, named: &str| {
        let ast = source(&format!("
            module app.reader;
            mount wire.columns.{{Cell}};
            mount wire.another.Cell as OtherCell;
            fn named(cell: &wire.columns.Cell) -> Int {{
                match cell {{ {named} {{ value, .. }} => value, _ => 0 }}
            }}
            fn read(cell: &wire.columns.Cell) -> Int {{
                match cell {{
                    {pattern}(row) | wire.columns.Binary(row) => row.value,
                    _ => 0,
                }}
            }}"
        ));
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        codegen.import_bootstrap_nominal_dependencies(&[&ast], &[&foreign, &columns])?;
        codegen.collect_unit_declarations(&[&ast])?;
        codegen.resolve_pending_imports();
        codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
        codegen.finalize_module_from_state()
    };
    for pattern in ["wire.columns.Textual", "wire.columns.Cell.Textual"] {
        let module = compile(pattern, "wire.columns.Marked").unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
        let named = module.get_function(module.find_function_by_name("app.reader.named").unwrap()).unwrap();
        let start = named.bytecode_offset as usize;
        let instructions = decode_instructions(&module.bytecode[start..start + named.bytecode_length as usize]).unwrap();
        assert!(instructions.iter().any(|op| matches!(op, Instruction::IsVar { tag: 3, .. })), "{instructions:?}");
        assert!(instructions.iter().any(|op| matches!(op, Instruction::GetVariantDataRef { field: 1, .. })), "{instructions:?}");
        let id = module.find_function_by_name("app.reader.read").unwrap();
        let function = module.get_function(id).unwrap();
        let start = function.bytecode_offset as usize;
        let ops = decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize]).unwrap();
        let tags: Vec<_> = ops.iter().filter_map(|op| match op {
            Instruction::IsVar { tag, .. } => Some(*tag),
            _ => None,
        }).collect();
        assert_eq!(tags, [1, 2], "{pattern}: {ops:?}");
        assert!(ops.iter().any(|op| matches!(op, Instruction::GetF { field_idx: 1, .. })), "{pattern}: {ops:?}");
    }
    for path in ["wire.another.Textual", "wire.another.Cell.Textual", "wire.columns.Absent"] {
        let err = compile(path, "wire.columns.Marked").unwrap_err().to_string();
        assert!(err.contains("no declared tag") && err.contains("wire.columns.Cell"), "{path}: {err}");
    }
    let err = compile("wire.columns.Textual", "wire.another.Marked").unwrap_err().to_string();
    assert!(err.contains("no declared tag") && err.contains("Marked"), "{err}");
}

#[test]
fn protocol_marker_implementations_keep_the_foreign_protocol_owner_before_completion() {
    let marker = "public type Marker is protocol {};";
    let provider = producer("sample.contract", &format!("module sample.contract; {marker}"));
    let foreign = producer("sample.foreign", &format!("module sample.foreign; {marker}"));
    let ast = source("module sample.store;
        mount sample.contract.Marker as Persist;
        implement Persist for Int {}
        implement sample.foreign.Marker for Float {}");
    let mut forward = VbcCodegen::with_config(CodegenConfig::new("sample.store"));
    let first = forward.collect_declaration_interface(&[&ast]).unwrap();
    let mut complete = VbcCodegen::with_config(CodegenConfig::new("sample.store"));
    complete.import_bootstrap_nominal_dependencies(&[&ast], &[&foreign, &first, &provider]).unwrap();
    let second = complete.collect_declaration_interface(&[&ast]).unwrap();
    for interface in [&first, &second] {
        let bytes = verum_vbc::serialize::serialize_module(interface).unwrap();
        let exported = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
        for (scalar, owner) in [(TypeId::INT, "sample.contract"), (TypeId::FLOAT, "sample.foreign")] {
            let implementation = exported.get_type(scalar).unwrap();
            assert_eq!(implementation.protocols.len(), 1, "unexpected rows for {scalar:?}");
            let marker = exported.get_type(TypeId(implementation.protocols[0].protocol.0)).unwrap();
            assert_eq!(exported.get_string(marker.name).unwrap().rsplit('.').next(), Some("Marker"));
            assert_eq!(marker.origin_module.and_then(|n| exported.get_string(n)), Some(owner));
        }
    }
}

#[test]
fn a_mounted_record_cannot_supply_a_protocol_implementation_row() {
    let provider = producer("source.schema", "
        module source.schema; public type Marker is { marker: Int };
    ");
    let ast = source("module user.service; mount source.schema.Marker as Persist;
        implement Persist for Int {}");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("user.service"));
    codegen.import_bootstrap_nominal_dependencies(&[&ast], &[&provider]).unwrap();
    let error = codegen.collect_declaration_interface(&[&ast]).unwrap_err();
    assert!(error.to_string().contains("source.schema.Marker` is not a protocol"), "{error}");
}

#[test]
fn completing_a_carrier_preserves_distinct_protocol_instantiations_once() {
    let ast = source("module packet.wire;
        public type Codec<T> is protocol {};
        implement Codec<Int> for Int {}
        implement Codec<Float> for Int {}");
    let mut first = VbcCodegen::with_config(CodegenConfig::new("packet.wire"));
    let prior = first.collect_declaration_interface(&[&ast]).unwrap();
    // Model a prior interface's transitive dependency on this scalar carrier.
    let root = source("module consumer; mount packet.wire.Int as Wire; fn use_wire(x: Wire) -> Int { x }");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("packet.wire"));
    codegen.import_bootstrap_nominal_dependencies(&[&ast, &root], &[&prior]).unwrap();
    let module = codegen.collect_declaration_interface(&[&ast]).unwrap();
    let rows = &module.get_type(TypeId::INT).unwrap().protocols;
    let arguments: Vec<_> = rows.iter().map(|row| {
        assert_eq!(row.protocol_args_text.len(), 1);
        module.get_string(row.protocol_args_text[0]).unwrap()
    }).collect();
    assert_eq!(arguments, ["Int", "Float"]);
}

#[test]
fn importing_open_blanket_protocol_across_remapped_type_ids_preserves_integrity() {
    let provider_ast = source("module base.protocols;
        public type FillerA is { a: Int };
        public type FillerB is { b: Int };
        public type From<T> is protocol {
            fn from(value: T) -> Self;
        };
        implement<T> From<T> for T {
            fn from(value: T) -> T { value }
        }");
    let mut first = VbcCodegen::with_config(CodegenConfig::new("base.protocols"));
    let provider = first.collect_declaration_interface(&[&provider_ast]).unwrap();
    let provider_from_id = provider
        .types
        .iter()
        .find(|ty| provider.get_string(ty.name).is_some_and(|n| n.ends_with("From")))
        .expect("provider From descriptor")
        .id;

    // Consumer imports only `From`, so its local TypeId differs from `provider_from_id`.
    let consumer_ast = source("module user.app;
        mount base.protocols.From;
        public type Wrapper is { x: Int };
        public fn probe<X: From<Int>>(value: X) -> Wrapper {
            Wrapper { x: 0 }
        }");
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("user.app"));
    consumer
        .import_bootstrap_nominal_dependencies(&[&consumer_ast], &[&provider])
        .expect("bootstrap import of protocol with open blanket impl must succeed across remapped IDs");
    let imported = consumer
        .collect_declaration_interface(&[&consumer_ast])
        .expect("consumer declaration interface must validate cleanly");
    let imported_from = imported
        .types
        .iter()
        .find(|ty| imported.get_string(ty.name).is_some_and(|n| n.ends_with("From")))
        .expect("imported From descriptor");
    assert_ne!(imported_from.id, provider_from_id, "test must exercise TypeId remapping");
    assert_eq!(imported_from.blanket_implementations.len(), 1);
    assert_eq!(
        imported_from.blanket_implementations[0].protocol.0,
        imported_from.id.0,
        "remapped open blanket row must reference the protocol's local TypeId"
    );
    verum_vbc::validate::validate_module(&imported).expect("imported module must pass VBC validation");

    // Negative control: a genuinely corrupted archive descriptor where a blanket row
    // points at a different protocol ID in the same archive must still be refused.
    let filler_a_id = provider
        .types
        .iter()
        .find(|ty| provider.get_string(ty.name).is_some_and(|n| n.ends_with("FillerA")))
        .expect("provider FillerA descriptor")
        .id;
    let mut corrupted = provider;
    let corrupt_from = corrupted
        .types
        .iter_mut()
        .find(|ty| ty.id == provider_from_id)
        .unwrap();
    corrupt_from.blanket_implementations[0].protocol.0 = filler_a_id.0;
    let mut rejected = VbcCodegen::with_config(CodegenConfig::new("user.app"));
    let err = rejected
        .import_bootstrap_nominal_dependencies(&[&consumer_ast], &[&corrupted])
        .expect_err("corrupt open blanket protocol ID must be rejected");
    assert!(
        err.to_string()
            .contains("open protocol implementation lacks its declaration, application or unconstrained receiver"),
        "{err}"
    );
}

#[test]
fn importing_structural_fixed_array_protocol_impl_preserves_canonical_array_type_id() {
    let protocols_ast = source("module core.base.protocols;
        public type Clone is protocol {
            fn clone(&self) -> Self;
        };
        implement Clone for Int {
            fn clone(&self) -> Self { *self }
        }
        implement<T: Clone, const N: Int> Clone for [T; N] {
            fn clone(&self) -> Self { *self }
        }");
    let mut first = VbcCodegen::with_config(CodegenConfig::new("core.base.protocols"));
    let protocols_mod = first
        .collect_declaration_interface(&[&protocols_ast])
        .expect("protocols interface with Clone for [T; N]");
    assert!(
        protocols_mod.get_type(TypeId::ARRAY).is_some(),
        "structural Array catalogue must occupy TypeId::ARRAY"
    );

    // Consumer mounts protocols and references `core.base.protocols.Array`, importing
    // the structural Array catalogue and its `Array.clone` method (mirroring root `core`).
    let consumer_ast = source("module core;
        mount core.base.protocols.{Clone, Array};
        public fn dup_pair(xs: [Int; 2]) -> [Int; 2] {
            xs.clone()
        }");
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("core"));
    consumer
        .import_bootstrap_nominal_dependencies(&[&consumer_ast], &[&protocols_mod])
        .expect("importing structural [T; N] protocol impl must preserve TypeId::ARRAY");
    let imported = consumer
        .collect_declaration_interface(&[&consumer_ast])
        .expect("consumer declaration interface must validate cleanly");
    let array_desc = imported
        .get_type(TypeId::ARRAY)
        .expect("structural Array catalogue must retain canonical TypeId::ARRAY after bootstrap import");
    assert_eq!(array_desc.kind, verum_vbc::types::TypeKind::Array);
    assert!(array_desc.source_declaration.is_none());
    verum_vbc::validate::validate_module(&imported).expect("imported module must pass VBC validation");

    // Negative control: a named user record `type Array<T> is { item: T }` must NOT
    // hijack canonical TypeId::ARRAY when imported alongside structural arrays.
    let foreign_ast = source("module user.custom;
        public type Array<T> is { item: T };");
    let mut foreign_cg = VbcCodegen::with_config(CodegenConfig::new("user.custom"));
    let foreign_mod = foreign_cg
        .collect_declaration_interface(&[&foreign_ast])
        .expect("foreign Array record");
    let foreign_desc = foreign_mod
        .types
        .iter()
        .find(|ty| foreign_mod.get_string(ty.name).is_some_and(|n| n.ends_with("Array")))
        .expect("foreign Array descriptor");
    assert_eq!(
        foreign_desc.canonical_structural_type_id("Array"),
        None,
        "named user record Array must never claim canonical structural TypeId::ARRAY"
    );
}

#[test]
fn await_imports_registered_protocol_await_driver_return_types() {
    // Mirror `core.async.waker` + `core.async.executor` compiled before a
    // downstream module (`core.signal`) whose source uses `.await` without
    // explicitly naming `core.async.executor.register_protocol_await`.
    let waker_ast = source(
        "module core.async.waker;
         public type Waker is { raw: Int };
         public type Context is { waker: &Waker };
         public fn noop_waker() -> Waker { Waker { raw: 0 } }
         implement Context {
             public fn from_waker(waker: &Waker) -> Context { Context { waker: waker } }
         }",
    );
    let mut waker_cg = VbcCodegen::with_config(CodegenConfig::new("core.async.waker"));
    let waker_mod = waker_cg.compile_module(&waker_ast).expect("compile waker");

    let exec_ast = source(
        "module core.async.executor;
         mount core.async.waker.{Waker, noop_waker};
         public type NotifySlot is { flag: Int };
         public fn register_protocol_await() -> NotifySlot { NotifySlot { flag: 0 } }
         public fn protocol_await_waker(_slot: &NotifySlot) -> Waker { noop_waker() }
         public fn service_protocol_await(_slot: &NotifySlot) -> Bool { true }",
    );
    let mut exec_cg = VbcCodegen::with_config(CodegenConfig::new("core.async.executor"));
    exec_cg.import_functions(&waker_cg.export_functions());
    exec_cg
        .import_bootstrap_nominal_dependencies(&[&exec_ast], &[&waker_mod])
        .expect("import waker into executor");
    exec_cg.collect_unit_declarations(&[&exec_ast]).expect("collect executor");
    let exec_mod = exec_cg.compile_function_bodies(&exec_ast).expect("compile executor");

    // Simulate `global_function_registry` with nominal return types cleared (pool-local).
    let mut global_fns = waker_cg.export_functions();
    for (k, mut v) in exec_cg.export_functions() {
        v.return_type = None;
        global_fns.insert(k, v);
    }

    let consumer_ast = source(
        "module core.signal;
         type Poll<T> is Ready(T) | Pending;
         type Future is protocol {
             type Output;
             fn poll(&mut self, cx: &mut core.async.waker.Context) -> Poll<Self.Output>;
         };
         type Done is { value: Int };
         implement Future for Done {
             type Output = Int;
             fn poll(&mut self, _cx: &mut core.async.waker.Context) -> Poll<Int> { Poll.Ready(self.value) }
         }
         public async fn run_done() -> Int {
             Done { value: 42 }.await
         }",
    );
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("core.signal"));
    consumer.import_functions(&global_fns);
    consumer
        .import_bootstrap_nominal_dependencies(&[&consumer_ast], &[&waker_mod, &exec_mod])
        .expect("import implicit protocol-await driver types");
    consumer
        .collect_unit_declarations(&[&consumer_ast])
        .expect("collect consumer");
    let compiled = consumer
        .compile_function_bodies(&consumer_ast)
        .expect("compile_protocol_future_await must find remapped notification & waker types");
    assert!(
        compiled
            .types
            .iter()
            .any(|ty| compiled.strings.get(ty.name) == Some("NotifySlot")),
        "consumer pool must import NotifySlot from register_protocol_await return type"
    );
    assert!(
        compiled
            .types
            .iter()
            .any(|ty| compiled.strings.get(ty.name) == Some("Waker")),
        "consumer pool must import Waker from protocol_await_waker return type"
    );
    let run_done = compiled
        .functions
        .iter()
        .find(|f| compiled.strings.get(f.name).is_some_and(|n| n.ends_with("run_done")))
        .expect("run_done compiled");
    assert!(run_done.bytecode_length > 0);
}

#[test]
fn transitive_umbrella_copy_never_shadows_witnessed_declaration_interface_slots() {
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};
    use verum_vbc::module::{FunctionId, qualify_module_name};

    let core_mod = source(
        "module core;
         public module base;
         public module collections;
         public module action;
         public module prelude {
             public mount super.base.maybe.Maybe;
             public mount super.base.iterator.{Iterator, IntoIterator};
             public mount super.collections.list.List;
         }",
    );
    let core_diag = source(
        "module core.diagnostics;
         public type PanicReport is { public items: List<Int> };
         implement PanicReport {
             public fn count(&self) -> Int { self.items.len }
         }",
    );
    let base_maybe = source("module core.base.maybe; public type Maybe<T> is None | Some(T);");
    let base_iter = source(
        "module core.base.iterator;
         mount core.base.maybe.Maybe;
         public type Iterator is protocol {
             type Item;
             fn next(&mut self) -> Maybe<Self.Item>;
         };
         public type IntoIterator is protocol {
             type Item;
             type IntoIter: Iterator<Item = Self.Item>;
             fn into_iter(self) -> Self.IntoIter;
         };
         implement<I: Iterator> IntoIterator for I {
             type Item = I.Item;
             type IntoIter = I;
             fn into_iter(self) -> I { self }
         }",
    );
    let coll_list = source(
        "module core.collections.list;
         public type List<T> is { public len: Int };
         implement<T> List<T> {
             public fn new() -> List<T> { List { len: 0 } }
         }
         public type IntoList<T> is { public remaining: Int };
         implement<T> Iterator for IntoList<T> {
             type Item = T;
             fn next(&mut self) -> Maybe<T> { Maybe.None }
         }
         implement<T> IntoIterator for List<T> {
             type Item = T;
             type IntoIter = IntoList<T>;
             fn into_iter(self) -> IntoList<T> { IntoList { remaining: self.len } }
         }",
    );
    let nondeterm = source(
        "public type Nondeterm<A> is { public candidates: List<A> };
         public fn nondeterm_bind<A, B, F: fn(A) -> Nondeterm<B>>(m: Nondeterm<A>, f: F) -> Int {
             let mut count = 0;
             for a in m.candidates {
                 let _ = f(a);
                 count = count + 1;
             }
             count
         }",
    );

    // Pass 1: declaration interface over all units (module.name == "core").
    let mut decls = VbcCodegen::with_config(CodegenConfig::new("core"));
    let all_sources = [
        ("core", &core_mod),
        ("core", &core_diag),
        ("core.base", &base_maybe),
        ("core.base", &base_iter),
        ("core.collections", &coll_list),
        ("core.action.monads", &nondeterm),
    ];
    let interface = decls
        .collect_owned_declaration_interface(&all_sources)
        .expect("declaration interface");

    let mut global_fns: std::collections::HashMap<String, FunctionInfo> =
        std::collections::HashMap::new();
    let exports = decls.export_function_view();
    let mut next_method = verum_vbc::stub_ranges::STAGE1_BASE;
    for method in &interface.functions {
        if method.parent_type.is_none() || !method.has_source_body {
            continue;
        }
        let Some(owner) = method.origin_module.and_then(|id| interface.strings.get(id)) else {
            continue;
        };
        let Some(leaf) = interface.strings.get(method.name) else {
            continue;
        };
        let key = qualify_module_name(owner, leaf);
        let Some(&src) = exports.get(&verum_common::Text::from(key.as_str())) else {
            continue;
        };
        if !src.has_source_body || global_fns.contains_key(&key) {
            continue;
        }
        let mut forward = src.clone();
        forward.id = FunctionId(next_method);
        forward.callable_signature = None;
        forward.return_type = None;
        forward.yield_type = None;
        global_fns.insert(key, forward);
        next_method -= 1;
    }
    let mut source_exports = verum_vbc::codegen::SourceExports::default();
    decls.publish_source_exports(&mut source_exports);
    let source_exports = std::sync::Arc::new(source_exports);
    let global_protocols = decls.export_protocols();

    let resolver = |written: &str| match written {
        "core.prelude.List" => Some(verum_common::Text::from("core.collections.list.List")),
        "core.prelude.Maybe" => Some(verum_common::Text::from("core.base.maybe.Maybe")),
        "core.prelude.Iterator" => Some(verum_common::Text::from("core.base.iterator.Iterator")),
        "core.prelude.IntoIterator" => Some(verum_common::Text::from("core.base.iterator.IntoIterator")),
        _ => None,
    };

    // Compile `core` (module.name == "core") BEFORE `core.collections`: it imports a
    // transitive copy of `List` whose IntoIterator slot holds a remapped stub ID.
    let mut core_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    core_cg.set_source_exports(source_exports.clone());
    core_cg.import_functions(&global_fns);
    core_cg.import_protocol_declarations(&global_protocols);
    core_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core", &core_mod), ("core.diagnostics", &core_diag)],
            &[&interface],
            resolver,
        )
        .expect("import deps for core");
    core_cg
        .collect_owned_unit_declarations(&[("core", &core_mod), ("core.diagnostics", &core_diag)])
        .expect("collect core");
    core_cg
        .compile_owned_unit_items(
            &[("core", &core_mod), ("core.diagnostics", &core_diag)],
            ItemFailurePolicy::Strict,
        )
        .expect("compile core");
    let compiled_core = core_cg.finalize_module_from_state().expect("finalize core");

    // Both module orderings must select `interface` for `List` (preserving its
    // locally witnessed IntoIterator.into_iter slot) regardless of iteration order.
    for available in [[&compiled_core, &interface], [&interface, &compiled_core]] {
        let mut consumer = VbcCodegen::with_config(CodegenConfig::new("core.action.monads"));
        consumer.set_source_exports(source_exports.clone());
        consumer.import_functions(&global_fns);
        consumer.import_protocol_declarations(&global_protocols);
        consumer
            .import_owned_bootstrap_nominal_dependencies_with_resolver(
                &[("core.action.monads.nondeterm", &nondeterm)],
                &available,
                resolver,
            )
            .expect("import deps for nondeterm");
        consumer
            .collect_owned_unit_declarations(&[("core.action.monads.nondeterm", &nondeterm)])
            .expect("collect nondeterm");
        consumer
            .compile_owned_unit_items(
                &[("core.action.monads.nondeterm", &nondeterm)],
                ItemFailurePolicy::Strict,
            )
            .expect("nondeterm_bind must resolve List's witnessed IntoIterator.into_iter slot");
    }

    // Negative control: if ONLY the transitive copy without locally witnessed method
    // descriptors is supplied, `proven_iteration_conversion` must STILL reject it.
    let mut unwitnessed = VbcCodegen::with_config(CodegenConfig::new("core.action.monads"));
    unwitnessed.set_source_exports(source_exports);
    unwitnessed.import_functions(&global_fns);
    unwitnessed.import_protocol_declarations(&global_protocols);
    unwitnessed
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.action.monads.nondeterm", &nondeterm)],
            &[&compiled_core],
            resolver,
        )
        .expect("import transitive copy");
    unwitnessed
        .collect_owned_unit_declarations(&[("core.action.monads.nondeterm", &nondeterm)])
        .expect("collect unwitnessed");
    let err = unwitnessed
        .compile_owned_unit_items(
            &[("core.action.monads.nondeterm", &nondeterm)],
            ItemFailurePolicy::Strict,
        )
        .expect_err("unwitnessed IntoIterator slot must still be refused");
    assert!(
        err.to_string()
            .contains("selected IntoIterator implementation has no into_iter body"),
        "unexpected error: {err}"
    );
}

#[test]
fn nested_helpers_in_sibling_and_imported_protocol_impls_keep_local_lexical_parents() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let clone_proto = source(
        "module core.base.protocols;
         public type Clone is protocol {
             fn clone(&self) -> Self;
         };",
    );
    let core_diag = source(
        "module core.diagnostics;
         mount core.base.protocols.Clone;
         public type Item is { public v: Int };
         implement Clone for Item {
             fn clone(&self) -> Item { Item { v: self.v } }
         }
         public type PanicReport is { public item: Item };
         implement Clone for PanicReport {
             fn clone(&self) -> PanicReport {
                 fn __verum_clone_field<Member: Clone>(@noescape member: &Member) -> Member {
                     member.clone()
                 }
                 PanicReport { item: __verum_clone_field<Item>(&self.item) }
             }
         }",
    );
    let monads_pure = source(
        "module core.action.monads.pure;
         mount core.base.protocols.Clone;
         public type Pure<A> is { public value: A };
         implement<A: Clone> Clone for Pure<A> {
             fn clone(&self) -> Pure<A> {
                 fn __verum_clone_field<Member: Clone>(@noescape member: &Member) -> Member {
                     member.clone()
                 }
                 Pure { value: __verum_clone_field<A>(&self.value) }
             }
         }",
    );
    let monads_other = source(
        "module core.action.monads.other;
         mount core.base.protocols.Clone;
         mount core.diagnostics.{Item, PanicReport};
         mount core.action.monads.pure.Pure;
         public type Other<A> is { public inner: A };
         implement<A: Clone> Clone for Other<A> {
             fn clone(&self) -> Other<A> {
                 fn __verum_clone_field<Member: Clone>(@noescape member: &Member) -> Member {
                     member.clone()
                 }
                 Other { inner: __verum_clone_field<A>(&self.inner) }
             }
         }
         public fn touch_report(r: &PanicReport) -> Int {
             r.item.v
         }
         public fn run_both() -> Int {
             let p = Pure { value: Item { v: 19 } };
             let o = Other { inner: Item { v: 23 } };
             p.clone().value.v + o.clone().inner.v
         }",
    );

    // Compile `core` first (contains `PanicReport.clone` with nested `__verum_clone_field`).
    let mut core_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    core_cg
        .collect_owned_unit_declarations(&[("core.base", &clone_proto), ("core", &core_diag)])
        .expect("collect core");
    core_cg
        .compile_owned_unit_items(
            &[("core.base", &clone_proto), ("core", &core_diag)],
            ItemFailurePolicy::Strict,
        )
        .expect("compile core");
    let compiled_core = core_cg.finalize_module_from_state().expect("finalize core");
    let global_fns = core_cg.export_functions();
    let global_protocols = core_cg.export_protocols();

    // Compile `core.action.monads` importing `core`'s global functions AND
    // bootstrap nominal dependencies (including `PanicReport`), while declaring
    // TWO sibling `Clone` impls of its own.
    let mut monads_cg = VbcCodegen::with_config(CodegenConfig::new("core.action.monads"));
    monads_cg.import_functions(&global_fns);
    monads_cg.import_protocol_declarations(&global_protocols);
    monads_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[
                ("core.action.monads", &monads_pure),
                ("core.action.monads", &monads_other),
            ],
            &[&compiled_core],
            |_| None,
        )
        .expect("import deps for monads");
    monads_cg
        .collect_owned_unit_declarations(&[
            ("core.action.monads", &monads_pure),
            ("core.action.monads", &monads_other),
        ])
        .expect("collect monads");
    monads_cg
        .compile_owned_unit_items(
            &[
                ("core.action.monads", &monads_pure),
                ("core.action.monads", &monads_other),
            ],
            ItemFailurePolicy::Strict,
        )
        .expect("compile monads");
    let finalized = monads_cg
        .finalize_module_from_state()
        .expect("finalize monads must relocate every nested helper to its own local lexical parent");
    verum_vbc::callable_identity::validate_module(&finalized)
        .expect("callable identity validation must succeed for finalized monads");

    // Verify both nested helpers were emitted with distinct, valid local parents.
    let helpers: Vec<_> = finalized
        .functions
        .iter()
        .filter(|f| {
            f.declaration_identity.as_ref().is_some_and(|id| {
                finalized.strings.get(id.source_name) == Some("__verum_clone_field")
            })
        })
        .collect();
    assert_eq!(helpers.len(), 2, "expected one __verum_clone_field per Clone impl");
    let parents: std::collections::HashSet<_> = helpers
        .iter()
        .map(|f| f.declaration_identity.as_ref().unwrap().lexical_parent.unwrap())
        .collect();
    assert_eq!(parents.len(), 2, "each __verum_clone_field must keep its own distinct Clone parent");
    for parent in &parents {
        assert!(
            finalized.get_function(*parent).is_some(),
            "relocated lexical_parent {} must exist in finalized module",
            parent.0
        );
    }

    // Negative control: corrupting a nested helper's lexical parent to an
    // unrelocated/foreign FunctionId must STILL be rejected by module validation.
    let mut forged = finalized.clone();
    let helper_idx = forged
        .functions
        .iter()
        .position(|f| {
            f.declaration_identity.as_ref().is_some_and(|id| {
                forged.strings.get(id.source_name) == Some("__verum_clone_field")
            })
        })
        .expect("helper index");
    forged.functions[helper_idx]
        .declaration_identity
        .as_mut()
        .unwrap()
        .lexical_parent = Some(verum_vbc::FunctionId(999_999));
    assert!(
        verum_vbc::callable_identity::validate_module(&forged).is_err(),
        "forged unrelocated lexical_parent must be rejected"
    );

    // Also verify runtime execution in a self-contained single module with all
    // three Clone impls (`PanicReport`, `Pure`, `Other`) AND nested-in-nested
    // + closure-capturing-parent-scope calls without clobbering top-level fns!
    let nested_scoping = source(
        "module core.action.monads.scoping;
         public fn helper() -> Int { 100 }
         public fn nested_calls() -> Int {
             fn helper() -> Int { 10 }
             fn mid() -> Int {
                 let f = || helper() + 1;
                 f()
             }
             mid()
         }
         public fn run_scoping() -> Int {
             helper() + nested_calls()
         }",
    );
    let mut single_cg = VbcCodegen::with_config(CodegenConfig::new("single"));
    single_cg
        .collect_owned_unit_declarations(&[
            ("core.base", &clone_proto),
            ("core", &core_diag),
            ("core.action.monads", &monads_pure),
            ("core.action.monads", &monads_other),
            ("core.action.monads", &nested_scoping),
        ])
        .expect("collect single");
    single_cg
        .compile_owned_unit_items(
            &[
                ("core.base", &clone_proto),
                ("core", &core_diag),
                ("core.action.monads", &monads_pure),
                ("core.action.monads", &monads_other),
                ("core.action.monads", &nested_scoping),
            ],
            ItemFailurePolicy::Strict,
        )
        .expect("compile single");
    let single = single_cg.finalize_module_from_state().expect("finalize single");
    verum_vbc::callable_identity::validate_module(&single)
        .expect("callable identity validation must succeed for single module");
    let run_both = single
        .find_function_by_name("core.action.monads.other.run_both")
        .expect("run_both");
    let run_scoping = single
        .find_function_by_name("core.action.monads.scoping.run_scoping")
        .expect("run_scoping");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(single)).expect("vm");
    assert_eq!(vm.execute_function(run_both).unwrap().try_as_i64(), Some(42));
    assert_eq!(vm.execute_function(run_scoping).unwrap().try_as_i64(), Some(111));
}

#[test]
fn protocol_impl_reclaims_stage1_stub_without_clobbering_real_inherent_or_foreign_alias() {
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};
    use verum_vbc::interpreter::Interpreter;

    let clone_proto = source(
        "module core.base.protocols;
         public type Clone is protocol {
             fn clone(&self) -> Self;
         };",
    );
    let prob_src = source(
        "module core.action.monads.probability;
         mount core.base.protocols.Clone;
         public type Item is { public v: Int };
         implement Clone for Item {
             fn clone(&self) -> Item { Item { v: self.v } }
         }
         public type Probability<A> is { public weight: A };
         implement<A: Clone> Clone for Probability<A> {
             fn clone(&self) -> Probability<A> {
                 fn clone_field_Probability_7_1231<Member: Clone>(@noescape member: &Member) -> Member {
                     member.clone()
                 }
                 Probability { weight: clone_field_Probability_7_1231<A>(&self.weight) }
             }
         }
         public fn run_prob() -> Int {
             let p = Probability { weight: Item { v: 42 } };
             p.clone().weight.v
         }",
    );

    // Seed a Stage-1 forward stub for BOTH the owner-qualified key
    // (`core.action.monads.probability.Probability.clone`, mirroring
    // `collect_core_declaration_interfaces` in stdlib_bootstrap.rs) AND a
    // distinct foreign canonical stub on a different bare type key (`List.clone`).
    let stage1_prob_id = verum_vbc::FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - 2957);
    let stage1_foreign_list_id = verum_vbc::FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - 10);
    let make_stub = |id: verum_vbc::FunctionId, parent: &str| FunctionInfo {
        has_source_body: true,
        foreign_declaration: None,
        callable_signature: None,
        type_param_ids: Vec::new(),
        explicit_type_param_ids: Vec::new(),
        id,
        param_count: 1,
        param_names: vec!["self".to_string()],
        param_type_names: Vec::new(),
        is_async: false,
        is_generator: false,
        contexts: Vec::new(),
        return_type: None,
        yield_type: None,
        intrinsic_name: None,
        variant_tag: None,
        parent_type_name: Some(parent.to_string()),
        variant_payload_types: None,
        is_partial_pattern: false,
        takes_self_mut_ref: false,
        return_type_name: Some(parent.to_string()),
        return_type_inner: None,
        is_const: false,
        is_transparent_wrapper: false,
        param_closure_return_type_names: Vec::new(),
    };
    let mut stubs = std::collections::HashMap::new();
    stubs.insert(
        "core.action.monads.probability.Probability.clone".to_string(),
        make_stub(stage1_prob_id, "Probability"),
    );
    stubs.insert(
        "Probability.clone".to_string(),
        make_stub(stage1_prob_id, "Probability"),
    );
    stubs.insert(
        "List.clone".to_string(),
        make_stub(stage1_foreign_list_id, "List"),
    );

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.action.monads"));
    cg.import_functions(&stubs);
    cg.collect_owned_unit_declarations(&[
        ("core.base", &clone_proto),
        ("core.action.monads", &prob_src),
    ])
    .expect("collect prob");
    cg.compile_owned_unit_items(
        &[
            ("core.base", &clone_proto),
            ("core.action.monads", &prob_src),
        ],
        ItemFailurePolicy::Strict,
    )
    .expect("compile prob");
    let finalized = cg
        .finalize_module_from_state()
        .expect("Probability.clone must reclaim Stage-1 stub so nested helper lexical_parent relocates");
    verum_vbc::callable_identity::validate_module(&finalized)
        .expect("callable identity validation must succeed");

    // Verify Probability.clone's nested helper points to a valid local Probability.clone,
    // and neither Probability.clone nor its type.clone_fn retains the Stage-1 stub ID.
    let helper = finalized
        .functions
        .iter()
        .find(|f| {
            f.declaration_identity.as_ref().is_some_and(|id| {
                finalized.strings.get(id.source_name) == Some("clone_field_Probability_7_1231")
            })
        })
        .expect("nested clone helper emitted");
    let parent_id = helper
        .declaration_identity
        .as_ref()
        .unwrap()
        .lexical_parent
        .expect("nested helper lexical parent");
    let parent_fn = finalized
        .get_function(parent_id)
        .expect("relocated lexical parent must exist");
    assert_eq!(
        finalized.strings.get(parent_fn.name),
        Some("core.action.monads.probability.Probability.clone")
    );
    assert!(
        !verum_vbc::stub_ranges::is_stub_id(parent_fn.id.0),
        "relocated parent id must not be a sentinel stub"
    );

    // Execute end-to-end in the interpreter.
    let run_prob = finalized
        .find_function_by_name("core.action.monads.probability.run_prob")
        .expect("run_prob");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(finalized)).expect("vm");
    assert_eq!(vm.execute_function(run_prob).unwrap().try_as_i64(), Some(42));

    // Negative control 1: a REAL inherent method on a type MUST still outrank a
    // subsequent protocol impl method under bare `<Type>.<method>`, AND a foreign
    // module declaring a homonymous `List` MUST NOT overwrite a different module's
    // canonical Stage-1 `List.clone` stub!
    let control_src = source(
        "module user.custom;
         mount core.base.protocols.Clone;
         public type Boxed is { public n: Int };
         implement Boxed {
             public fn clone(&self) -> Boxed { Boxed { n: self.n + 100 } }
         }
         implement Clone for Boxed {
             fn clone(&self) -> Boxed { Boxed { n: self.n + 1 } }
         }
         public type List is { public n: Int };
         implement Clone for List {
             fn clone(&self) -> List { List { n: self.n } }
         }
         public fn run_inherent() -> Int {
             let b = Boxed { n: 5 };
             b.clone().n
         }",
    );
    let mut ctrl_cg = VbcCodegen::with_config(CodegenConfig::new("user.custom"));
    ctrl_cg.import_functions(&stubs);
    ctrl_cg
        .collect_owned_unit_declarations(&[("core.base", &clone_proto), ("user.custom", &control_src)])
        .expect("collect control");
    let exported = ctrl_cg.export_functions();
    assert_eq!(
        exported.get("List.clone").map(|f| f.id),
        Some(stage1_foreign_list_id),
        "homonymous non-canonical List must not steal canonical bare List.clone Stage-1 stub"
    );
    ctrl_cg
        .compile_owned_unit_items(
            &[("core.base", &clone_proto), ("user.custom", &control_src)],
            ItemFailurePolicy::Strict,
        )
        .expect("compile control");
    let ctrl_mod = ctrl_cg.finalize_module_from_state().expect("finalize control");
    let run_inherent = ctrl_mod
        .find_function_by_name("user.custom.run_inherent")
        .expect("run_inherent");
    let mut ctrl_vm = Interpreter::try_new_validated(std::sync::Arc::new(ctrl_mod)).expect("ctrl_vm");
    assert_eq!(
        ctrl_vm.execute_function(run_inherent).unwrap().try_as_i64(),
        Some(105),
        "real inherent Boxed.clone must retain precedence over protocol impl Clone for Boxed"
    );
}

#[test]
fn bootstrap_imports_forward_callable_contracts_for_super_qualified_calls_in_file_and_inline_scopes() {
    use std::collections::HashMap;
    use verum_vbc::FunctionId;
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};

    // Mirrors core/sys/common.vr (`module core.sys.common;` inside directory unit `core.sys`)
    // calling `super.darwin.libsystem.safe_mmap(...)` before `core.sys.darwin` has compiled.
    let callee_src = source(
        "module core.sys.darwin.libsystem;
         public fn safe_mmap(addr: Int, len: Int, prot: Int, flags: Int, fd: Int, offset: Int) -> Int {
             addr + len + prot + flags + fd + offset
         }",
    );
    let decoy_src = source(
        "module core.darwin.libsystem;
         public fn safe_mmap(only_one: Int) -> Int { only_one }",
    );
    let caller_src = source(
        "module core.sys.common;
         public fn os_alloc(size: Int, align: Int) -> Int {
             super.darwin.libsystem.safe_mmap(0, size, 3, 4, -1, align)
         }
         module nested_entry {
             public fn call_parent(size: Int) -> Int {
                 super.super.darwin.libsystem.safe_mmap(1, size, 2, 3, 4, 5)
             }
         }",
    );

    // Build the declaration interface containing both the real sibling subtree and a decoy
    // at directory-parent `core.darwin.libsystem` (where the buggy directory-level `super` landed).
    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let interface = decl_cg
        .collect_owned_declaration_interface(&[
            ("core.sys.darwin", &callee_src),
            ("core.darwin", &decoy_src),
            ("core.sys", &caller_src),
        ])
        .expect("collect declaration interface");

    // Seed forward stubs the same way stdlib_bootstrap::pre_register_all_free_functions does
    // (param_count present, no semantic_fn_params or declared_callable_descriptors yet).
    let make_free_stub = |id: FunctionId, param_count: usize| FunctionInfo {
        has_source_body: true,
        foreign_declaration: None,
        callable_signature: None,
        type_param_ids: Vec::new(),
        explicit_type_param_ids: Vec::new(),
        id,
        param_count,
        param_names: Vec::new(),
        param_type_names: Vec::new(),
        is_async: false,
        is_generator: false,
        contexts: Vec::new(),
        return_type: None,
        yield_type: None,
        intrinsic_name: None,
        variant_tag: None,
        parent_type_name: None,
        variant_payload_types: None,
        is_partial_pattern: false,
        takes_self_mut_ref: false,
        return_type_name: None,
        return_type_inner: None,
        is_const: false,
        is_transparent_wrapper: false,
        param_closure_return_type_names: Vec::new(),
    };
    let mut stubs = HashMap::new();
    stubs.insert(
        "core.sys.darwin.libsystem.safe_mmap".to_string(),
        make_free_stub(FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - 10), 6),
    );
    stubs.insert(
        "core.darwin.libsystem.safe_mmap".to_string(),
        make_free_stub(FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - 11), 1),
    );

    // Compile `core.sys` directory unit containing `core.sys.common`.
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.sys"));
    cg.import_functions(&stubs);
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("core.sys", &caller_src)],
        &[&interface],
        |_| None,
    )
    .expect("import super-qualified bootstrap dependencies");
    cg.collect_owned_unit_declarations(&[("core.sys", &caller_src)])
        .expect("collect core.sys declarations");
    cg.compile_owned_unit_items(&[("core.sys", &caller_src)], ItemFailurePolicy::Strict)
        .expect("os_alloc and nested_entry must receive safe_mmap's 6-param forward contract");
    let compiled = cg
        .finalize_module_from_state()
        .expect("finalize core.sys with super-qualified call");

    // Verify the decoy `core.darwin.libsystem.safe_mmap` was NOT imported as a dependency
    // while `core.sys.darwin.libsystem.safe_mmap` WAS linked cleanly.
    assert!(
        compiled
            .external_function_names
            .iter()
            .any(|(_, sid)| compiled.strings.get(*sid) == Some("core.sys.darwin.libsystem.safe_mmap")),
        "real sibling super.darwin.libsystem.safe_mmap must be referenced"
    );
    assert!(
        !compiled
            .external_function_names
            .iter()
            .any(|(_, sid)| compiled.strings.get(*sid) == Some("core.darwin.libsystem.safe_mmap")),
        "decoy core.darwin.libsystem.safe_mmap must not be resolved by file-scoped super"
    );

    // Negative control: an unimported forward stub whose `super` path points to an unknown
    // module must still be refused rather than silently fabricating parameter ownership.
    let bad_caller = source(
        "module core.sys.common;
         public fn bad() -> Int {
             super.missing.libsystem.safe_mmap(1, 2, 3, 4, 5, 6)
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.sys"));
    bad_cg.import_functions(&stubs);
    bad_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.sys", &bad_caller)],
            &[&interface],
            |_| None,
        )
        .expect("import for bad caller");
    bad_cg
        .collect_owned_unit_declarations(&[("core.sys", &bad_caller)])
        .expect("collect bad caller");
    let err = bad_cg
        .compile_owned_unit_items(&[("core.sys", &bad_caller)], ItemFailurePolicy::Strict)
        .expect_err("missing super target must still fail closed");
    assert!(
        !err.to_string().is_empty(),
        "expected compilation failure for missing super target"
    );
}

#[test]
fn bootstrap_import_remaps_dependent_record_field_projection_after_validation() {
    // Mirrors core/math/hott.vr::NType<N> (`carrier: Type`, `truncation: IsTrunc<carrier, N>`)
    // imported across remapped archive->local TypeIds.
    let provider_src = source(
        "module core.math.hott;
         public type IsTrunc<A, N: meta Int> is { witness: Int };
         public type NType<N: meta Int> is {
             carrier: Type,
             truncation: IsTrunc<carrier, N>,
         };",
    );
    let pad_src = source(
        "module core.pad;
         public type Pad1 is { a: Int };
         public type Pad2 is { b: Int };",
    );
    let consumer_src = source(
        "module core.math.consumer;
         mount core.math.hott.NType;
         public type Holder is { item: NType<0> };",
    );
    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let interface = decl_cg
        .collect_owned_declaration_interface(&[
            ("core.pad", &pad_src),
            ("core.math", &provider_src),
            ("core.math", &consumer_src),
        ])
        .expect("collect declaration interface with NType");

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.math"));
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("core.math", &consumer_src)],
        &[&interface],
        |_| None,
    )
    .expect("importing NType across remapped TypeIds must validate before carrier remap");
}

#[test]
fn primitive_mounts_from_core_base_survive_bare_variant_collisions_and_refuse_lowercase() {
    use std::collections::HashMap;
    use verum_vbc::FunctionId;
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};

    // Mirror core/base/mod.vr (`public module data;`) + core/base/data.vr (`Data.{Bool,Int,Float}`).
    // Also declare `Bogus` and lowercase `fn bool()` in `core.base.data` so the global
    // `source_callable_names` set contains all of them, forcing `source_value_mount` to validate
    // every mount against `core.base`'s real exports.
    let base_src = source(
        "module core.base;
         public module data;
         public module primitives;
         public type Byte is UInt8;",
    );
    let primitives_src = source(
        "module core.base.primitives;
         mount core.base.*;
         public fn encode_byte(b: Byte) -> Int { b as Int }",
    );
    let data_src = source(
        "module core.base.data;
         public type Data is Bool(Int) | Int(Int) | Float(Int) | Bogus(Int);
         public fn bool() -> Int { 0 }",
    );
    let consumer_src = source(
        "module core.consumer;
         mount core.base.{Bool, Int, Float};
         public fn ok(a: Int, b: Bool) -> Int { if b { a + 1 } else { a } }",
    );
    let bad_lowercase_src = source(
        "module core.bad_lowercase;
         mount core.base.bool;
         public fn bad() -> Int { 0 }",
    );
    let bad_non_primitive_src = source(
        "module core.bad_non_primitive;
         mount core.base.Bogus;
         public fn bad() -> Int { 0 }",
    );
    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let interface = decl_cg
        .collect_owned_declaration_interface(&[
            ("core.base", &base_src),
            ("core.base", &primitives_src),
            ("core.base", &data_src),
        ])
        .expect("collect core.base interface including Byte in core.base.primitives");
    let mut exports = verum_vbc::codegen::SourceExports::default();
    decl_cg.publish_source_exports(&mut exports);
    let exports = std::sync::Arc::new(exports);

    // Seed bare colliding variant constructors ("Bool", "Int", "Float", "Bogus", "bool") just like stdlib_bootstrap.
    let mut variant_stubs = HashMap::new();
    for (idx, name) in ["Bool", "Int", "Float", "Bogus", "bool"].iter().enumerate() {
        let mut info = FunctionInfo {
            has_source_body: false,
            foreign_declaration: None,
            callable_signature: None,
            type_param_ids: Vec::new(),
            explicit_type_param_ids: Vec::new(),
            id: FunctionId(verum_vbc::stub_ranges::STAGE2_BASE - idx as u32),
            param_count: 1,
            param_names: vec!["arg0".to_string()],
            param_type_names: Vec::new(),
            is_async: false,
            is_generator: false,
            contexts: Vec::new(),
            return_type: None,
            yield_type: None,
            intrinsic_name: None,
            variant_tag: Some(idx as u32),
            parent_type_name: Some("Data".to_string()),
            variant_payload_types: None,
            is_partial_pattern: false,
            takes_self_mut_ref: false,
            return_type_name: Some("Data".to_string()),
            return_type_inner: None,
            is_const: false,
            is_transparent_wrapper: false,
            param_closure_return_type_names: Vec::new(),
        };
        variant_stubs.insert((*name).to_string(), info.clone());
        info.parent_type_name = Some("Data".to_string());
        variant_stubs.insert(format!("Data.{name}"), info);
    }

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.consumer"));
    cg.set_source_exports(exports.clone());
    cg.import_functions(&variant_stubs);
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("core.consumer", &consumer_src)],
        &[&interface],
        |_| None,
    )
    .expect("import deps");
    cg.collect_owned_unit_declarations(&[("core.consumer", &consumer_src)])
        .expect("collect");
    cg.resolve_pending_imports();
    cg.compile_owned_unit_items(&[("core.consumer", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("canonical core.base.{Bool, Int, Float} mount must succeed despite Data.{Bool,Int,Float}");
    let module = cg.finalize_module_from_state().expect("finalize core.consumer");
    assert!(module.find_function_by_name("core.consumer.ok").is_some());

    // Negative control 1: lowercase `core.base.bool` must fail closed (not treated as builtin primitive).
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.bad_lowercase"));
    bad_cg.set_source_exports(exports.clone());
    bad_cg.import_functions(&variant_stubs);
    bad_cg
        .collect_owned_unit_declarations(&[("core.bad_lowercase", &bad_lowercase_src)])
        .expect("collect bad_lowercase");
    bad_cg.resolve_pending_imports();
    let bad_res = bad_cg
        .compile_owned_unit_items(&[("core.bad_lowercase", &bad_lowercase_src)], ItemFailurePolicy::Strict)
        .and_then(|()| bad_cg.finalize_module_from_state().map(|_| ()));
    let err = bad_res.expect_err("lowercase core.base.bool must fail closed");
    assert!(
        err.to_string().contains("no callable declaration for mount `core.base.bool`"),
        "unexpected error for lowercase core.base.bool: {err}"
    );

    // Negative control 2: uppercase non-primitive `core.base.Bogus` must fail closed.
    let mut bad_cg2 = VbcCodegen::with_config(CodegenConfig::new("core.bad_non_primitive"));
    bad_cg2.set_source_exports(exports);
    bad_cg2.import_functions(&variant_stubs);
    bad_cg2
        .collect_owned_unit_declarations(&[("core.bad_non_primitive", &bad_non_primitive_src)])
        .expect("collect bad_non_primitive");
    bad_cg2.resolve_pending_imports();
    let bad_res2 = bad_cg2
        .compile_owned_unit_items(&[("core.bad_non_primitive", &bad_non_primitive_src)], ItemFailurePolicy::Strict)
        .and_then(|()| bad_cg2.finalize_module_from_state().map(|_| ()));
    let err2 = bad_res2.expect_err("non-primitive core.base.Bogus must fail closed");
    assert!(
        err2.to_string().contains("no callable declaration for mount `core.base.Bogus`"),
        "unexpected error for non-primitive core.base.Bogus: {err2}"
    );
}

#[test]
fn non_scalar_associated_const_dispatches_via_const_fn_and_rejects_missing() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module style_test;
         public type Style is { fg: Int, bg: Int };
         implement Style {
             public const DEFAULT: Style = Style { fg: 7, bg: 2 };
         }
         public fn read_default_fg() -> Int {
             let s = Style.DEFAULT;
             s.fg * 10 + s.bg
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("style_test"));
    cg.collect_owned_unit_declarations(&[("style_test", &src)])
        .expect("collect style_test");
    cg.compile_owned_unit_items(&[("style_test", &src)], ItemFailurePolicy::Strict)
        .expect("non-scalar associated const Style.DEFAULT must compile");
    let module = cg.finalize_module_from_state().expect("finalize");
    let entry = module
        .find_function_by_name("style_test.read_default_fg")
        .expect("read_default_fg");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(72));

    // Negative control: unknown associated member on record type still fails closed.
    let bad_src = source(
        "module style_bad;
         public type Style is { fg: Int };
         public fn bad() -> Int {
             let s = Style.MISSING;
             s.fg
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("style_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("style_bad", &bad_src)])
        .expect("collect style_bad");
    let err = bad_cg
        .compile_owned_unit_items(&[("style_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("Style.MISSING must fail closed");
    assert!(
        err.to_string().contains("Style") || err.to_string().contains("MISSING"),
        "unexpected error for Style.MISSING: {err}"
    );
}

#[test]
fn local_two_arg_round_function_is_not_mistyped_as_float_intrinsic_on_bitxor() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module hash_test;
         fn round(acc: UInt64, x: UInt64) -> UInt64 { acc + x }
         public fn merge_round(acc: UInt64, v: UInt64) -> UInt64 {
             let v2 = round(0_u64, v);
             (acc ^ v2) + 1_u64
         }
         public fn run() -> Int {
             merge_round(10_u64, 3_u64) as Int
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("hash_test"));
    cg.collect_owned_unit_declarations(&[("hash_test", &src)])
        .expect("collect hash_test");
    cg.compile_owned_unit_items(&[("hash_test", &src)], ItemFailurePolicy::Strict)
        .expect("local 2-arg round must not be typed as Float intrinsic");
    let module = cg.finalize_module_from_state().expect("finalize");
    let run = module.find_function_by_name("hash_test.run").expect("run");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    // (10 ^ 3) + 1 = 9 + 1 = 10
    assert_eq!(vm.execute_function(run).unwrap().try_as_i64(), Some(10));
}

#[test]
fn parameterized_sum_nullary_variant_type_expr_compiles_and_rejects_mismatch() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module type_expr_variant;
         public type Boxed<T> is Empty | Full(T);
         public type Item is { id: Int };
         public fn take_same<T>(slot: &mut T, next: T) -> T {
             let _ = slot;
             next
         }
         public fn run() -> Int {
             let mut cur: Boxed<Item> = Boxed.Full(Item { id: 9 });
             match take_same(&mut cur, Boxed<Item>.Empty) {
                 Boxed.Empty => 42,
                 Boxed.Full(it) => it.id,
             }
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("type_expr_variant"));
    cg.collect_owned_unit_declarations(&[("type_expr_variant", &src)])
        .expect("collect type_expr_variant");
    cg.compile_owned_unit_items(&[("type_expr_variant", &src)], ItemFailurePolicy::Strict)
        .expect("Boxed<Item>.Empty must supply owner evidence and emit MakeVariantTyped");
    let module = cg.finalize_module_from_state().expect("finalize");
    let run = module
        .find_function_by_name("type_expr_variant.run")
        .expect("run");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    assert_eq!(vm.execute_function(run).unwrap().try_as_i64(), Some(42));

    // Negative control: mismatched explicit type argument `Boxed<Int>.Empty` for `Boxed<Item>` must fail closed.
    let bad_src = source(
        "module type_expr_bad;
         public type Boxed<T> is Empty | Full(T);
         public type Item is { id: Int };
         public fn take_same<T>(slot: &mut T, next: T) -> T {
             let _ = slot;
             next
         }
         public fn bad() -> Int {
             let mut cur: Boxed<Item> = Boxed.Full(Item { id: 9 });
             let _ = take_same(&mut cur, Boxed<Int>.Empty);
             0
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("type_expr_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("type_expr_bad", &bad_src)])
        .expect("collect type_expr_bad");
    bad_cg
        .compile_owned_unit_items(&[("type_expr_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("Boxed<Int>.Empty passed where Boxed<Item> expected must fail closed");
}

#[test]
fn mounted_static_type_factory_resolves_canonical_owner_inside_borrowed_argument() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let provider_src = source(
        "module proto.defs;
         public type Tag is { raw: Int };
         implement Tag {
             public fn of<E>() -> Tag { Tag { raw: 77 } }
         }",
    );
    let consumer_src = source(
        "module proto.consumer;
         mount proto.defs.Tag;
         public fn check_eq<T>(a: &T, b: &T) -> Bool {
             let _ = a;
             let _ = b;
             true
         }
         public fn run<E>(existing: &Tag) -> Int {
             if check_eq(existing, &Tag.of<E>()) { 1 } else { 0 }
         }
         public fn entry() -> Int {
             let t = Tag { raw: 77 };
             run<Int>(&t)
         }",
    );
    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("proto"));
    let interface = decl_cg
        .collect_owned_declaration_interface(&[
            ("proto", &provider_src),
            ("proto", &consumer_src),
        ])
        .expect("collect proto interface");

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("proto"));
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("proto", &provider_src), ("proto", &consumer_src)],
        &[&interface],
        |_| None,
    )
    .expect("import deps");
    cg.collect_owned_unit_declarations(&[("proto", &provider_src), ("proto", &consumer_src)])
        .expect("collect");
    cg.compile_owned_unit_items(
        &[("proto", &provider_src), ("proto", &consumer_src)],
        ItemFailurePolicy::Strict,
    )
    .expect("borrowed &Tag.of<E>() must resolve canonical proto.defs.Tag.of");
    let module = cg.finalize_module_from_state().expect("finalize");
    let entry = module
        .find_function_by_name("proto.consumer.entry")
        .expect("entry");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1));
}

#[test]
fn non_generic_refined_param_does_not_block_generic_call_while_generic_refined_still_fails() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module refined_call_test;
         public type Oracle<C> is { tag: Int };
         public fn sample_above<C>(oracle: &Oracle<C>, threshold: Float{> 0.0 && <= 1.0}) -> Int {
             let _ = threshold;
             oracle.tag
         }
         public fn run() -> Int {
             let o: Oracle<Int> = Oracle { tag: 55 };
             sample_above(&o, 0.5)
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("refined_call_test"));
    cg.collect_owned_unit_declarations(&[("refined_call_test", &src)])
        .expect("collect refined_call_test");
    cg.compile_owned_unit_items(&[("refined_call_test", &src)], ItemFailurePolicy::Strict)
        .expect("non-generic refined Float param must not block binding generic C from oracle");
    let module = cg.finalize_module_from_state().expect("finalize");
    let run = module
        .find_function_by_name("refined_call_test.run")
        .expect("run");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    assert_eq!(vm.execute_function(run).unwrap().try_as_i64(), Some(55));

    // Negative control: a generic refined parameter `T{> 0}` must NOT silently erase its
    // refinement carrier to bind `T`.
    let bad_src = source(
        "module refined_bad_test;
         public fn take_refined<T>(x: T{> 0}) -> Int {
             let _ = x;
             1
         }
         public fn run() -> Int {
             take_refined(5)
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("refined_bad_test"));
    bad_cg
        .collect_owned_unit_declarations(&[("refined_bad_test", &bad_src)])
        .expect("collect refined_bad_test");
    bad_cg
        .compile_owned_unit_items(&[("refined_bad_test", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("generic refined parameter must still refuse erased binding");
}

#[test]
fn reexported_free_function_resolves_through_facade_and_defers_intra_unit_stage3_stub() {
    use std::collections::HashMap;
    use verum_vbc::FunctionId;
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};
    use verum_vbc::interpreter::Interpreter;

    // Mirror `core/security/x509/mod.vr` (sorted BEFORE sibling `certificate.vr`)
    // re-exporting `parse_cert` while Stage-3 forward stubs are pre-registered.
    let facade_src = source(
        "module pkg.x509;
         public module certificate;
         public mount .certificate.{parse_cert};",
    );
    let impl_src = source(
        "module pkg.x509.certificate;
         public fn parse_cert(code: Int) -> Int { code + 10 }",
    );
    let consumer_src = source(
        "module pkg.tls;
         mount pkg.x509.{parse_cert};
         public fn run() -> Int { parse_cert(32) }",
    );

    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    let interface = decl_cg
        .collect_owned_declaration_interface(&[
            ("pkg.x509", &facade_src),
            ("pkg.x509", &impl_src),
            ("pkg.tls", &consumer_src),
        ])
        .expect("collect declaration interface");
    let mut exports = verum_vbc::codegen::SourceExports::default();
    decl_cg.publish_source_exports(&mut exports);
    let exports = std::sync::Arc::new(exports);

    // Seed Stage-3 forward stub for `pkg.x509.certificate.parse_cert` just like stdlib_bootstrap.
    let mut stage3_stubs = HashMap::new();
    stage3_stubs.insert(
        "pkg.x509.certificate.parse_cert".to_string(),
        FunctionInfo {
            has_source_body: true,
            foreign_declaration: None,
            callable_signature: None,
            type_param_ids: Vec::new(),
            explicit_type_param_ids: Vec::new(),
            id: FunctionId(verum_vbc::stub_ranges::STAGE3_BASE - 1),
            param_count: 1,
            param_names: vec!["code".to_string()],
            param_type_names: Vec::new(),
            is_async: false,
            is_generator: false,
            contexts: Vec::new(),
            return_type: None,
            yield_type: None,
            intrinsic_name: None,
            variant_tag: None,
            parent_type_name: None,
            variant_payload_types: None,
            is_partial_pattern: false,
            takes_self_mut_ref: false,
            return_type_name: None,
            return_type_inner: None,
            is_const: false,
            is_transparent_wrapper: false,
            param_closure_return_type_names: Vec::new(),
        },
    );

    // Step 1: Compile `pkg.x509` with facade BEFORE sibling `certificate.vr`.
    let mut x509_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.x509"));
    x509_cg.set_source_exports(exports.clone());
    x509_cg.import_functions(&stage3_stubs);
    x509_cg
        .collect_owned_unit_declarations(&[("pkg.x509", &facade_src), ("pkg.x509", &impl_src)])
        .expect("collect x509");
    x509_cg.resolve_pending_imports();
    x509_cg
        .compile_owned_unit_items(
            &[("pkg.x509", &facade_src), ("pkg.x509", &impl_src)],
            ItemFailurePolicy::Strict,
        )
        .expect("compile x509");
    let x509_exports = x509_cg.export_functions();
    let real_id = x509_exports["pkg.x509.certificate.parse_cert"].id;
    assert!(
        !verum_vbc::stub_ranges::is_stub_id(real_id.0),
        "real definition must have a non-stub ID"
    );
    assert_eq!(
        x509_exports["pkg.x509.parse_cert"].id, real_id,
        "facade re-export must bind to the real sibling FunctionId, not stale Stage-3 stub"
    );
    let _x509_mod = x509_cg.finalize_module_from_state().expect("finalize x509");

    // Step 2: Compile consumer `pkg.tls` mounting the facade re-export `pkg.x509.parse_cert`.
    let mut tls_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.tls"));
    tls_cg.set_source_exports(exports);
    tls_cg.import_functions(&x509_exports);
    tls_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("pkg.tls", &consumer_src)],
            &[&interface],
            |_| None,
        )
        .expect("import re-exported free function via SourceExports");
    tls_cg
        .collect_owned_unit_declarations(&[("pkg.tls", &consumer_src)])
        .expect("collect tls");
    tls_cg.resolve_pending_imports();
    tls_cg
        .compile_owned_unit_items(&[("pkg.tls", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("calling facade-re-exported parse_cert must have complete owned-param inventory");
    let tls_mod = tls_cg.finalize_module_from_state().expect("finalize tls");
    assert!(tls_mod.find_function_by_name("pkg.tls.run").is_some());
    // Also verify direct standalone execution works when both units compile together.
    let mut combined = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    combined
        .collect_owned_unit_declarations(&[
            ("pkg.x509", &facade_src),
            ("pkg.x509", &impl_src),
            ("pkg.tls", &consumer_src),
        ])
        .expect("collect combined");
    combined.resolve_pending_imports();
    combined
        .compile_owned_unit_items(
            &[
                ("pkg.x509", &facade_src),
                ("pkg.x509", &impl_src),
                ("pkg.tls", &consumer_src),
            ],
            ItemFailurePolicy::Strict,
        )
        .expect("compile combined");
    let combined_mod = combined.finalize_module_from_state().expect("finalize combined");
    let run = combined_mod.find_function_by_name("pkg.tls.run").expect("run");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(combined_mod)).expect("vm");
    assert_eq!(vm.execute_function(run).unwrap().try_as_i64(), Some(42));
}

#[test]
fn retiring_match_transfers_affine_field_across_if_block_and_mut_binding() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module affine_match_test;
         public type affine Handle is { val: Int };
         public type Node is
             | Empty
             | Wrap { tag: Int, inner: Handle };
         public type OptHandle is None | Some(Handle);

         public fn rewrite(n: Node, keep: Bool) -> Node {
             match n {
                 Node.Empty => Node.Empty,
                 Node.Wrap { tag, inner } => {
                     if keep {
                         Node.Wrap { tag: tag, inner: inner }
                     } else {
                         Node.Wrap { tag: tag + 1, inner: inner }
                     }
                 }
             }
         }
         fn make_opt(v: Int) -> OptHandle {
             OptHandle.Some(Handle { val: v })
         }
         fn bump(h: &mut Handle) {
             h.val = h.val + 5;
         }
         fn consume(h: Handle) -> Int {
             h.val
         }
         public fn run_rewrite() -> Int {
             let res = rewrite(Node.Wrap { tag: 10, inner: Handle { val: 7 } }, false);
             match res {
                 Node.Empty => 0,
                 Node.Wrap { tag, inner } => tag + consume(inner),
             }
         }
         public fn run_mut_pattern() -> Int {
             match make_opt(37) {
                 OptHandle.Some(mut h) => {
                     bump(&mut h);
                     consume(h)
                 }
                 OptHandle.None => 0,
             }
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("affine_match_test"));
    cg.collect_owned_unit_declarations(&[("affine_match_test", &src)])
        .expect("collect affine_match_test");
    cg.compile_owned_unit_items(&[("affine_match_test", &src)], ItemFailurePolicy::Strict)
        .expect("returning_owner if-block and temporary mut-pattern affine transfers must compile");
    let module = std::sync::Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let f1 = module
        .find_function_by_name("affine_match_test.run_rewrite")
        .expect("run_rewrite");
    let f2 = module
        .find_function_by_name("affine_match_test.run_mut_pattern")
        .expect("run_mut_pattern");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(f1).unwrap().try_as_i64(), Some(18));
    assert_eq!(vm.execute_function(f2).unwrap().try_as_i64(), Some(42));

    // Negative control: if the arm body ALSO observes the match subject `n`, transferring
    // the affine field `inner` must still fail closed.
    let bad_src = source(
        "module affine_match_bad;
         public type affine Handle is { val: Int };
         public type Node is Empty | Wrap { tag: Int, inner: Handle };
         fn peek(n: &Node) -> Int { let _ = n; 1 }
         public fn bad(n: Node) -> Node {
             match n {
                 Node.Empty => Node.Empty,
                 Node.Wrap { tag, inner } => {
                     let _ = peek(&n);
                     Node.Wrap { tag: tag, inner: inner }
                 }
             }
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("affine_match_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("affine_match_bad", &bad_src)])
        .expect("collect affine_match_bad");
    bad_cg
        .compile_owned_unit_items(&[("affine_match_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("observing match subject `n` inside arm must forbid transferring affine field");
}

#[test]
fn contextual_receiver_propagates_generic_record_owner_into_method_argument() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module generic_record_arg;
         public type Edge<V, L> is { src: V, tgt: V, label: L };
         public type Bag<T> is { count: Int };
         implement<T> Bag<T> {
             public fn new() -> Bag<T> { Bag { count: 0 } }
             public fn add(&mut self, item: T) {
                 let _ = item;
                 self.count = self.count + 1;
             }
         }
         public fn run() -> Int {
             let mut out: Bag<Edge<Int, Bool>> = Bag.new();
             out.add(Edge { src: 1, tgt: 2, label: true });
             out.count
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("generic_record_arg"));
    cg.collect_owned_unit_declarations(&[("generic_record_arg", &src)])
        .expect("collect generic_record_arg");
    cg.compile_owned_unit_items(&[("generic_record_arg", &src)], ItemFailurePolicy::Strict)
        .expect("receiver Bag<Edge<Int, Bool>> must supply Edge<Int, Bool> to record literal arg");
    let module = cg.finalize_module_from_state().expect("finalize");
    let run = module
        .find_function_by_name("generic_record_arg.run")
        .expect("run");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    assert_eq!(vm.execute_function(run).unwrap().try_as_i64(), Some(1));
}

#[test]
fn contextual_arithmetic_and_if_literal_narrowing_preserves_uint32_and_rejects_overflow() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module http2_stream_id;
         public type Opt<T> is None | Some(T);
         public fn next_id(current: UInt32) -> Opt<UInt32> {
             let candidate = if current == 0_u32 { 1 } else { current + 2 };
             if candidate > 100_u32 { Opt.None } else { Opt.Some(candidate) }
         }
         public fn run() -> Int {
             let a = match next_id(0_u32) { Opt.Some(v) => v as Int, Opt.None => -1 };
             let b = match next_id(5_u32) { Opt.Some(v) => v as Int, Opt.None => -1 };
             a * 10 + b
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("http2_stream_id"));
    cg.collect_owned_unit_declarations(&[("http2_stream_id", &src)])
        .expect("collect http2_stream_id");
    cg.compile_owned_unit_items(&[("http2_stream_id", &src)], ItemFailurePolicy::Strict)
        .expect("contextual arithmetic + if literal narrowing must keep candidate typed as UInt32");
    let module = cg.finalize_module_from_state().expect("finalize");
    let run = module
        .find_function_by_name("http2_stream_id.run")
        .expect("run");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    assert_eq!(vm.execute_function(run).unwrap().try_as_i64(), Some(17));

    // Negative control: out-of-range unsuffixed literal on UInt8 must not narrow.
    let bad_src = source(
        "module http2_overflow;
         public type Opt<T> is None | Some(T);
         public fn bad(current: UInt8) -> Opt<UInt8> {
             let candidate = if current == 0_u8 { 999 } else { current + 1 };
             Opt.Some(candidate)
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("http2_overflow"));
    bad_cg
        .collect_owned_unit_declarations(&[("http2_overflow", &bad_src)])
        .expect("collect http2_overflow");
    bad_cg
        .compile_owned_unit_items(&[("http2_overflow", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("out-of-range unsuffixed literal 999 for UInt8 must refuse narrowing");
}

#[test]
fn glob_mounted_free_function_and_nominal_const_remap_via_declaration_interface() {
    use std::collections::HashMap;
    use verum_vbc::FunctionId;
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};

    let pad_src = source(
        "module pkg.pad;
         public type PadA is { x: Int };
         public type PadB is { y: Int };",
    );
    let common_src = source(
        "module pkg.common;
         public type State is { code: Int };
         public const DEFAULT_STATE: State = State { code: 99 };
         public fn make_state(code: Int) -> State { State { code } }",
    );
    let consumer_src = source(
        "module pkg.consumer;
         mount pkg.common.*;
         public type Wrap is { state: State };
         fn consume_state(s: State) -> Wrap { Wrap { state: s } }
         public fn eval_from_glob(flag: Bool) -> Wrap {
             let st = if flag { make_state(7) } else { DEFAULT_STATE };
             consume_state(st)
         }",
    );

    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    let interface = decl_cg
        .collect_owned_declaration_interface(&[
            ("pkg.pad", &pad_src),
            ("pkg.common", &common_src),
            ("pkg.consumer", &consumer_src),
        ])
        .expect("collect declaration interface including nominal const DEFAULT_STATE");
    let mut exports = verum_vbc::codegen::SourceExports::default();
    decl_cg.publish_source_exports(&mut exports);
    let exports = std::sync::Arc::new(exports);

    // Seed Stage-3/Stage-4 stubs (with return_type = None on nominal const, just like stdlib_bootstrap).
    let make_stub = |id: u32, param_count: usize, is_const: bool| FunctionInfo {
        has_source_body: !is_const,
        foreign_declaration: None,
        callable_signature: None,
        type_param_ids: Vec::new(),
        explicit_type_param_ids: Vec::new(),
        id: FunctionId(id),
        param_count,
        param_names: if param_count == 1 { vec!["code".to_string()] } else { Vec::new() },
        param_type_names: Vec::new(),
        is_async: false,
        is_generator: false,
        contexts: Vec::new(),
        return_type: None,
        yield_type: None,
        intrinsic_name: None,
        variant_tag: None,
        parent_type_name: None,
        variant_payload_types: None,
        is_partial_pattern: false,
        takes_self_mut_ref: false,
        return_type_name: Some("State".to_string()),
        return_type_inner: None,
        is_const,
        is_transparent_wrapper: false,
        param_closure_return_type_names: Vec::new(),
    };
    let mut stubs = HashMap::new();
    stubs.insert(
        "pkg.common.make_state".to_string(),
        make_stub(verum_vbc::stub_ranges::STAGE3_BASE - 1, 1, false),
    );
    stubs.insert(
        "pkg.common.DEFAULT_STATE".to_string(),
        make_stub(verum_vbc::stub_ranges::STAGE4_BASE - 1, 0, true),
    );

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.consumer"));
    cg.set_source_exports(exports);
    cg.import_functions(&stubs);
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("pkg.consumer", &consumer_src)],
        &[&interface],
        |_| None,
    )
    .expect("import glob-mounted free function and nominal const from declaration interface");
    cg.collect_owned_unit_declarations(&[("pkg.consumer", &consumer_src)])
        .expect("collect consumer");
    cg.resolve_pending_imports();
    cg.compile_owned_unit_items(&[("pkg.consumer", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("glob-mounted make_state and nominal const DEFAULT_STATE must retain State type");
    let compiled = cg.finalize_module_from_state().expect("finalize consumer");
    assert!(compiled.find_function_by_name("pkg.consumer.eval_from_glob").is_some());
}

#[test]
fn protocol_default_method_type_bindings_keep_pass1_and_pass2_source_definition_identical() {
    use verum_vbc::codegen::ItemFailurePolicy;

    // Mirrors `core/cli/types.vr`: local `ArgKind`, protocol `FromArg` with
    // default `fn arg_kind() -> ArgKind`, and `implement FromArg for Int`.
    // Pass 1 (`declaration_interface`) and Pass 2 (compiled module) must agree
    // on `source_definition` when both are imported into a downstream module.
    let cli_types = source(
        "module core.cli.types;
         public type ArgKind is Generic | IntKind;
         public type ParseErr is BadInt;
         public type ParseRes<T, E> is Ok(T) | Err(E);
         public type FromArg is protocol {
             fn from_arg(s: &Text) -> ParseRes<Int, ParseErr>;
             fn arg_kind() -> ArgKind { ArgKind.Generic }
         };
         implement FromArg for Int {
             fn from_arg(s: &Text) -> ParseRes<Int, ParseErr> { ParseRes.Ok(1) }
             fn arg_kind() -> ArgKind { ArgKind.IntKind }
         }",
    );
    let consumer_src = source(
        "module core.encoding;
         mount core.cli.types.{ArgKind, FromArg};
         public fn probe() -> Int { 1 }",
    );

    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let interface = iface_cg
        .collect_owned_declaration_interface(&[
            ("core.cli", &cli_types),
            ("core.encoding", &consumer_src),
        ])
        .expect("collect declaration interface");

    let mut cli_cg = VbcCodegen::with_config(CodegenConfig::new("core.cli"));
    cli_cg
        .collect_owned_unit_declarations(&[("core.cli", &cli_types)])
        .expect("collect cli");
    cli_cg
        .compile_owned_unit_items(&[("core.cli", &cli_types)], ItemFailurePolicy::Strict)
        .expect("compile cli");
    let cli_mod = cli_cg.finalize_module_from_state().expect("finalize cli");
    let cli_exports = cli_cg.export_functions();

    // Downstream module receives BOTH declaration interface and compiled core.cli.
    let mut enc_cg = VbcCodegen::with_config(CodegenConfig::new("core.encoding"));
    enc_cg.import_functions(&cli_exports);
    enc_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.encoding", &consumer_src)],
            &[&interface, &cli_mod],
            |_| None,
        )
        .expect("core.cli.types.Int.arg_kind must have identical source_definition across Pass 1 and Pass 2");
    assert!(
        cli_mod
            .declaration_type_bindings
            .get(&verum_common::Text::from("core.cli.types"))
            .and_then(|scope| scope.get(&verum_common::Text::from("ArgKind")))
            .is_some_and(|target| target.as_deref() == Some("core.cli.types.ArgKind")),
        "default-method local type ArgKind must still publish in declaration_type_bindings for foreign implementors"
    );
}

#[test]
fn refined_intrinsic_return_preserves_concrete_float_storage_for_downstream_copy() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        "module refined_math_test;
         @intrinsic(\"llvm.sqrt.f64\")
         public fn my_sqrt(x: Float{>= 0.0}) -> Float{>= 0.0};
         public fn take_pos(x: Float{> 0.0}) -> Float { x + 1.0 }
         public fn compute(d: Float) -> Float {
             let c = 1.0 / my_sqrt(9.0 * d);
             let v = 1.0 + c;
             let v3 = v * v * v;
             take_pos(v3)
         }
         public fn run() -> Int {
             (compute(1.0) * 100.0) as Int
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("refined_math_test"));
    cg.collect_owned_unit_declarations(&[("refined_math_test", &src)])
        .expect("collect refined_math_test");
    cg.compile_owned_unit_items(&[("refined_math_test", &src)], ItemFailurePolicy::Strict)
        .expect("inlined refined-return sqrt must preserve Float storage across arithmetic into take_pos");
    let module = cg.finalize_module_from_state().expect("finalize");
    let run = module
        .find_function_by_name("refined_math_test.run")
        .expect("run");
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).expect("vm");
    // d=1 => sqrt(9)=3 => c=1/3 => v=4/3 => v3=64/27=2.37037 => +1=3.37037 => *100=337
    assert_eq!(vm.execute_function(run).unwrap().try_as_i64(), Some(337));
}

#[test]
fn variant_field_propagates_rank2_and_rank1_closure_context_and_rejects_untyped() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let ok_src = source(
        "module variant_closure_ok;
         public type StepRes<R> is Cont(R) | Done(R);
         public type Body<A, B, S> is
             Step(fn<R>(R, A, &mut S, fn(R, B) -> StepRes<R>) -> StepRes<R>);
         public type Boxed<A, B, S> is {
             init: S,
             body: Body<A, B, S>,
         };
         public type UnaryWrap is Fn(fn(Int) -> Int);
         public fn take<A>(n: Int) -> Boxed<A, A, Int> {
             Boxed {
                 init: n,
                 body: Body.Step(|acc, x, remaining, sink| {
                     if *remaining <= 0 {
                         StepRes.Done(acc)
                     } else {
                         *remaining = *remaining - 1;
                         sink(acc, x)
                     }
                 }),
             }
         }
         public fn make_unary() -> UnaryWrap {
             UnaryWrap.Fn(|x| x + 1)
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("variant_closure_ok"));
    cg.collect_owned_unit_declarations(&[("variant_closure_ok", &ok_src)])
        .expect("collect variant_closure_ok");
    cg.compile_owned_unit_items(&[("variant_closure_ok", &ok_src)], ItemFailurePolicy::Strict)
        .expect("variant payload must propagate rank-2 and rank-1 closure signatures");
    cg.finalize_module_from_state().expect("finalize");

    // Negative control: untyped closure outside any typed function context still fails.
    let bad_src = source(
        "module variant_closure_bad;
         public fn loose() -> Int {
             let f = |x| x + 1;
             f(1)
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("variant_closure_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("variant_closure_bad", &bad_src)])
        .expect("collect bad");
    let err = bad_cg
        .compile_owned_unit_items(&[("variant_closure_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("unannotated closure without expected function type must still fail");
    assert!(
        err.to_string().contains("owned closure parameter requires a complete declaration"),
        "unexpected error: {err}"
    );
}

#[test]
fn retiring_match_transfers_affine_field_across_while_let_and_rejects_subject_use() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let ok_src = source(
        "module retiring_while_ok;
         public type affine Handle is { fd: Int };
         public type Opt<T> is None | Some(T);
         public fn next_handle(flag: Int) -> Opt<Handle> {
             if flag > 0 { Opt.Some(Handle { fd: flag }) } else { Opt.None }
         }
         public fn take_last(n: Int) -> Opt<Handle> {
             let first = next_handle(n);
             match first {
                 Opt.None => Opt.None,
                 Opt.Some(val) => {
                     let mut cur = val;
                     let mut k = n - 1;
                     while let Opt.Some(item) = next_handle(k) {
                         cur = item;
                         k = k - 1;
                     }
                     Opt.Some(cur)
                 }
             }
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("retiring_while_ok"));
    cg.collect_owned_unit_declarations(&[("retiring_while_ok", &ok_src)])
        .expect("collect retiring_while_ok");
    cg.compile_owned_unit_items(&[("retiring_while_ok", &ok_src)], ItemFailurePolicy::Strict)
        .expect("while let that never references `first` must allow retiring transfer of `val`");
    cg.finalize_module_from_state().expect("finalize");

    // Negative control: if the while body references the match subject `first`,
    // `val` MUST NOT transfer exclusively out of `first`.
    let bad_src = source(
        "module retiring_while_bad;
         public type affine Handle is { fd: Int };
         public type Opt<T> is None | Some(T);
         public fn observe(x: &Opt<Handle>) -> Int { 0 }
         public fn next_handle(flag: Int) -> Opt<Handle> {
             if flag > 0 { Opt.Some(Handle { fd: flag }) } else { Opt.None }
         }
         public fn misuse(n: Int) -> Opt<Handle> {
             let first = next_handle(n);
             match first {
                 Opt.None => Opt.None,
                 Opt.Some(val) => {
                     let mut cur = val;
                     let mut k = 1;
                     while k > 0 {
                         let _ = observe(&first);
                         k = 0;
                     }
                     Opt.Some(cur)
                 }
             }
         }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("retiring_while_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("retiring_while_bad", &bad_src)])
        .expect("collect bad");
    let err = bad_cg
        .compile_owned_unit_items(&[("retiring_while_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("referencing `first` inside while loop must block exclusive transfer of `val`");
    assert!(
        err.to_string().contains("cannot transfer an exclusive value still owned by the scrutinee"),
        "unexpected error: {err}"
    );
}

#[test]
fn refined_primitive_operand_arithmetic_types_call_argument_while_bare_refined_generic_fails() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let ok_src = source(
        "module refined_arith_ok;
         public type Graph<V> is { count: Int };
         implement<V> Graph<V> {
             public fn add_edge(&mut self, src: &V, dst: &V) {
                 self.count = self.count + 1;
             }
         }
         public fn cycle(n: Int{>= 1}) -> Graph<Int> {
             let mut g: Graph<Int> = Graph { count: 0 };
             g.add_edge(n - 1, 0);
             g
         }",
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("refined_arith_ok"));
    cg.collect_owned_unit_declarations(&[("refined_arith_ok", &ok_src)])
        .expect("collect refined_arith_ok");
    cg.compile_owned_unit_items(&[("refined_arith_ok", &ok_src)], ItemFailurePolicy::Strict)
        .expect("`n - 1` on refined `n: Int{>= 1}` must carry unrefined Int type for &Int arg");
    cg.finalize_module_from_state().expect("finalize");

    // Negative control: passing a bare refined param to an unbound generic param
    // must still refuse rather than silently erasing the refinement.
    let bad_src = source(
        "module refined_arith_bad;
         public fn id<T>(x: T) -> T { x }
         public fn forward(n: Int{>= 1}) -> Int { id(n) }",
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("refined_arith_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("refined_arith_bad", &bad_src)])
        .expect("collect bad");
    let err = bad_cg
        .compile_owned_unit_items(&[("refined_arith_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("bare refined param forwarded into generic T must still be rejected");
    assert!(
        err.to_string().contains("missing source argument evidence"),
        "unexpected error: {err}"
    );
}

#[test]
fn contextual_using_callable_preserves_semantic_return_and_isolates_intra_unit_stage3_stubs() {
    use std::collections::HashMap;
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};
    use verum_vbc::module::FunctionId;

    let result_src = source(
        "module core.base.result;
         public type Result<T, E> is Ok(T) | Err(E);",
    );
    let logger_src = source(
        "module pkg.log;
         public context Logger { fn log(&self, msg: &Text); }",
    );
    let client_src = source(
        "module pkg.redis.client;
         mount core.base.result.{Result};
         mount pkg.log.{Logger};
         public type Conn is { fd: Int };
         public type RedisErr is Fail;
         public fn open() -> Result<Conn, RedisErr> { Result.Ok(Conn { fd: 3 }) }
         public async fn connect(url: &Text) -> Result<Conn, RedisErr> using [Logger] {
             let c = open()?;
             Result.Ok(c)
         }",
    );
    let facade_src = source(
        "module pkg.redis;
         public mount .client.{Conn, RedisErr, connect};",
    );
    let adapter_src = source(
        "module pkg.adapter;
         mount core.base.result.{Result};
         mount pkg.log.{Logger};
         mount pkg.redis.{Conn, RedisErr};
         public type WrapErr is Wrapped;
         fn to_wrap(_e: RedisErr) -> WrapErr { WrapErr.Wrapped }
         public async fn connect_wrapped(url: &Text) -> Result<Conn, WrapErr> using [Logger] {
             let res = pkg.redis.connect(url).await;
             match res {
                 Result.Ok(c) => Result.Ok(c),
                 Result.Err(e) => Result.Err(to_wrap(e)),
             }
         }",
    );

    let all_sources = [
        ("core.base", &result_src),
        ("pkg.log", &logger_src),
        ("pkg.redis", &client_src),
        ("pkg.redis", &facade_src),
        ("pkg.adapter", &adapter_src),
    ];
    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    let interface = iface_cg
        .collect_owned_declaration_interface(&all_sources)
        .expect("collect interface");
    let mut exports = verum_vbc::codegen::SourceExports::default();
    iface_cg.publish_source_exports(&mut exports);
    let exports = std::sync::Arc::new(exports);

    // Negative control: contextual `connect` keeps `semantic_return = Some(...)`
    // while intentionally withholding context-free `semantic_callable_signature()`.
    let connect_desc = interface
        .functions
        .iter()
        .find(|f| {
            let name = interface.get_string(f.name).unwrap_or("");
            let owner = f
                .origin_module
                .and_then(|id| interface.get_string(id))
                .unwrap_or(&interface.name);
            verum_vbc::module::qualify_module_name(owner, name) == "pkg.redis.client.connect"
        })
        .expect("connect descriptor in interface");
    assert!(
        connect_desc.semantic_return.is_some(),
        "contextual using [...] callable must retain semantic_return"
    );
    assert!(
        connect_desc.semantic_callable_signature().is_none(),
        "contextual using [...] callable must not expose a context-free first-class callable signature"
    );

    // Simulate Stage-3 stub present in global_function_registry for pkg.redis.client.connect.
    let mut stubs = HashMap::new();
    stubs.insert(
        "pkg.redis.client.connect".to_string(),
        FunctionInfo {
            id: FunctionId(verum_vbc::stub_ranges::STAGE3_BASE - 7),
            param_count: 1,
            param_names: vec!["_arg0".to_string()],
            param_type_names: vec![String::new()],
            is_async: true,
            is_generator: false,
            contexts: vec!["Logger".to_string()],
            return_type: None,
            yield_type: None,
            intrinsic_name: None,
            variant_tag: None,
            parent_type_name: None,
            variant_payload_types: None,
            is_partial_pattern: false,
            takes_self_mut_ref: false,
            return_type_name: None,
            return_type_inner: None,
            is_const: false,
            is_transparent_wrapper: false,
            param_closure_return_type_names: vec![],
            type_param_ids: vec![],
            explicit_type_param_ids: vec![],
            callable_signature: None,
            foreign_declaration: None,
            has_source_body: true,
        },
    );

    // Step 1: compile pkg.redis (both facade + client) with Stage-3 stub in registry.
    let redis_unit = [("pkg.redis", &facade_src), ("pkg.redis", &client_src)];
    let mut redis_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.redis"));
    redis_cg.set_source_exports(exports.clone());
    redis_cg.import_functions(&stubs);
    redis_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(&redis_unit, &[&interface], |_| None)
        .expect("import deps for pkg.redis without intra-unit Stage-3 stub pollution");
    redis_cg
        .collect_owned_unit_declarations(&redis_unit)
        .expect("collect pkg.redis");
    redis_cg.resolve_pending_imports();
    redis_cg
        .compile_owned_unit_items(&redis_unit, ItemFailurePolicy::Strict)
        .expect("pkg.redis.client.connect `?` must see its Result<Conn, Err> semantic_return");
    let redis_mod = redis_cg.finalize_module_from_state().expect("finalize pkg.redis");
    let redis_connect = redis_mod
        .functions
        .iter()
        .find(|f| {
            let name = redis_mod.get_string(f.name).unwrap_or("");
            let owner = f
                .origin_module
                .and_then(|id| redis_mod.get_string(id))
                .unwrap_or(&redis_mod.name);
            verum_vbc::module::qualify_module_name(owner, name) == "pkg.redis.client.connect"
        })
        .expect("compiled connect");
    assert!(
        !verum_vbc::stub_ranges::is_stub_id(redis_connect.id.0),
        "compiled local connect must never retain a Stage-3 stub ID"
    );

    // Step 2: compile pkg.adapter against interface alone (simulating order independence).
    let mut adapter_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.adapter"));
    adapter_cg.set_source_exports(exports);
    adapter_cg.import_functions(&stubs);
    adapter_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("pkg.adapter", &adapter_src)],
            &[&interface],
            |_| None,
        )
        .expect("import deps for pkg.adapter");
    adapter_cg
        .collect_owned_unit_declarations(&[("pkg.adapter", &adapter_src)])
        .expect("collect pkg.adapter");
    adapter_cg.resolve_pending_imports();
    adapter_cg
        .compile_owned_unit_items(&[("pkg.adapter", &adapter_src)], ItemFailurePolicy::Strict)
        .expect("direct .await on contextual pkg.redis.connect(url) must preserve Result<Conn, Err>");
    adapter_cg.finalize_module_from_state().expect("finalize pkg.adapter");
}

#[test]
fn bootstrap_imports_nominal_constructor_and_pass1_direct_inherited_default() {
    use std::collections::HashMap;
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};
    use verum_vbc::module::FunctionId;

    let proto_src = source(
        "module pkg.iter;
         public type Opt<T> is None | Some(T);
         public type Pair<T> is { item: T };
         public type Iter is protocol {
             type Item;
             fn next(&mut self) -> Opt<Self.Item>;
             fn pair_up(self, fallback: Self.Item) -> Pair<Self.Item> {
                 Pair { item: fallback }
             }
         };",
    );
    let sys_src = source(
        "module pkg.sys;
         public type FileDesc is (Int);
         public type FdIter is { fd: Int };
         mount pkg.iter.{Iter, Opt};
         implement Iter for FdIter {
             type Item = Int;
             fn next(&mut self) -> Opt<Int> { Opt.Some(self.fd) }
         }",
    );
    let consumer_src = source(
        "module pkg.darwin;
         mount pkg.sys.{FileDesc, FdIter};
         mount pkg.iter.{Iter};
         public fn open_fd(raw: Int) -> FileDesc { FileDesc(raw) }
         public fn pair_fd(it: FdIter) -> Int {
             let p = it.pair_up(7);
             p.item
         }",
    );
    let all = [
        ("pkg.iter", &proto_src),
        ("pkg.sys", &sys_src),
        ("pkg.darwin", &consumer_src),
    ];
    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    let interface = iface_cg
        .collect_owned_declaration_interface(&all)
        .expect("collect interface including direct inherited defaults");
    let mut exports = verum_vbc::codegen::SourceExports::default();
    iface_cg.publish_source_exports(&mut exports);
    let exports = std::sync::Arc::new(exports);

    // Verify direct inherited default `pkg.sys.FdIter.pair_up` was published in Pass 1!
    let pair_up = interface
        .functions
        .iter()
        .find(|f| {
            let name = interface.get_string(f.name).unwrap_or("");
            let owner = f
                .origin_module
                .and_then(|id| interface.get_string(id))
                .unwrap_or(&interface.name);
            verum_vbc::module::qualify_module_name(owner, name) == "pkg.sys.FdIter.pair_up"
        })
        .expect("Pass-1 declaration interface must publish direct inherited default FdIter.pair_up");
    let mut stubs = HashMap::new();
    stubs.insert(
        "pkg.sys.FdIter.pair_up".to_string(),
        FunctionInfo {
            id: FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - 1),
            param_count: pair_up.params.len(),
            param_names: vec!["_arg0".to_string(), "_arg1".to_string()],
            param_type_names: vec![String::new(), String::new()],
            is_async: false,
            is_generator: false,
            contexts: vec![],
            return_type: None,
            yield_type: None,
            intrinsic_name: None,
            variant_tag: None,
            parent_type_name: None,
            variant_payload_types: None,
            is_partial_pattern: false,
            takes_self_mut_ref: false,
            return_type_name: None,
            return_type_inner: None,
            is_const: false,
            is_transparent_wrapper: false,
            param_closure_return_type_names: vec![],
            type_param_ids: vec![],
            explicit_type_param_ids: vec![],
            callable_signature: None,
            foreign_declaration: None,
            has_source_body: true,
        },
    );

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.darwin"));
    cg.set_source_exports(exports);
    cg.import_functions(&stubs);
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("pkg.darwin", &consumer_src)],
        &[&interface],
        |_| None,
    )
    .expect("import FileDesc nominal constructor and Pass-1 FdIter.pair_up");
    cg.collect_owned_unit_declarations(&[("pkg.darwin", &consumer_src)])
        .expect("collect pkg.darwin");
    cg.resolve_pending_imports();
    cg.compile_owned_unit_items(&[("pkg.darwin", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("FileDesc(raw) and it.pair_up() must compile cleanly against declaration interface");
    cg.finalize_module_from_state().expect("finalize pkg.darwin");
}

#[test]
fn imported_structural_inherited_default_recovers_exact_array_and_tuple_owner_rosters() {
    use std::collections::HashMap;
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};
    use verum_vbc::module::FunctionId;

    let proto_src = source(
        "module pkg.protocols;
         public type Eq is protocol {
             fn eq(&self, other: &Self) -> Bool;
             fn ne(&self, other: &Self) -> Bool { !self.eq(other) }
         };
         implement<T: Eq, N: meta USize> Eq for [T; N] {
             fn eq(&self, _other: &[T; N]) -> Bool { true }
         }
         implement<A: Eq, B: Eq> Eq for (A, B) {
             fn eq(&self, _other: &(A, B)) -> Bool { true }
         }
         implement<A: Eq, B: Eq, C: Eq> Eq for (A, B, C) {
             fn eq(&self, _other: &(A, B, C)) -> Bool { true }
         }",
    );
    let consumer_src = source(
        "module pkg.consumer;
         mount pkg.protocols.{Eq};
         public fn use_structural(arr: [Int; 4], pair: (Int, Bool), triple: (Int, Bool, Int)) -> Int {
             let _ = (arr, pair, triple);
             1
         }",
    );
    let all = [("pkg.protocols", &proto_src), ("pkg.consumer", &consumer_src)];
    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    let interface = iface_cg
        .collect_owned_declaration_interface(&all)
        .expect("collect interface with structural Array.ne and Tuple.ne defaults");

    // Seed Stage-1 stubs for every function in `interface`, mirroring
    // `stdlib_bootstrap::collect_core_declaration_interfaces`, so bootstrap
    // import exercises `imported_callable_generic_roster` on `Array.ne` and `(_, _).ne`.
    let mut stubs = HashMap::new();
    for (idx, func) in interface.functions.iter().enumerate() {
        let name = interface.get_string(func.name).unwrap_or("");
        let owner = func
            .origin_module
            .and_then(|id| interface.get_string(id))
            .unwrap_or(&interface.name);
        let key = verum_vbc::module::qualify_module_name(owner, name);
        stubs.insert(
            key,
            FunctionInfo {
                id: FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - idx as u32),
                param_count: func.params.len(),
                param_names: (0..func.params.len()).map(|i| format!("_arg{i}")).collect(),
                param_type_names: vec![String::new(); func.params.len()],
                is_async: false,
                is_generator: false,
                contexts: vec![],
                return_type: None,
                yield_type: None,
                intrinsic_name: None,
                variant_tag: None,
                parent_type_name: None,
                variant_payload_types: None,
                is_partial_pattern: false,
                takes_self_mut_ref: false,
                return_type_name: None,
                return_type_inner: None,
                is_const: false,
                is_transparent_wrapper: false,
                param_closure_return_type_names: vec![],
                type_param_ids: vec![],
                explicit_type_param_ids: vec![],
                callable_signature: None,
                foreign_declaration: None,
                has_source_body: true,
            },
        );
    }

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.consumer"));
    cg.import_functions(&stubs);
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("pkg.consumer", &consumer_src)],
        &[&interface],
        |_| None,
    )
    .expect("import structural inherited defaults [T; N].ne, (A, B).ne, (A, B, C).ne");
    cg.collect_owned_unit_declarations(&[("pkg.consumer", &consumer_src)])
        .expect("collect consumer declarations");
    cg.compile_owned_unit_items(&[("pkg.consumer", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("compile consumer");
    cg.finalize_module_from_state().expect("finalize consumer");

    // Negative control: clearing the bound slot in the archive breaks ownership
    // authority and must still reject rather than guessing an implementation.
    let mut corrupted = interface.clone();
    for ty in &mut corrupted.types {
        for row in &mut ty.protocols {
            for slot in &mut row.methods {
                *slot = u32::MAX;
            }
        }
    }
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.consumer"));
    bad_cg.import_functions(&stubs);
    let err = bad_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("pkg.consumer", &consumer_src)],
            &[&corrupted],
            |_| None,
        )
        .and_then(|_| bad_cg.collect_owned_unit_declarations(&[("pkg.consumer", &consumer_src)]))
        .expect_err("unbound structural default slot must fail owner-roster verification");
    assert!(
        err.to_string().contains("selected method requires one exact retained implementation"),
        "unexpected error: {err}"
    );
}

fn stage1_stubs_for(modules: &[&VbcModule]) -> std::collections::HashMap<String, verum_vbc::codegen::FunctionInfo> {
    use std::collections::HashMap;
    use verum_vbc::codegen::FunctionInfo;
    use verum_vbc::module::FunctionId;

    let mut stubs = HashMap::new();
    let mut idx = 0u32;
    for module in modules {
        for func in &module.functions {
            let name = module.get_string(func.name).unwrap_or("");
            let owner = func
                .origin_module
                .and_then(|id| module.get_string(id))
                .unwrap_or(&module.name);
            let key = verum_vbc::module::qualify_module_name(owner, name);
            stubs.insert(
                key,
                FunctionInfo {
                    id: FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - idx),
                    param_count: func.params.len(),
                    param_names: (0..func.params.len()).map(|i| format!("_arg{i}")).collect(),
                    param_type_names: vec![String::new(); func.params.len()],
                    is_async: false,
                    is_generator: false,
                    contexts: vec![],
                    return_type: None,
                    yield_type: None,
                    intrinsic_name: None,
                    variant_tag: None,
                    parent_type_name: None,
                    variant_payload_types: None,
                    is_partial_pattern: false,
                    takes_self_mut_ref: false,
                    return_type_name: None,
                    return_type_inner: None,
                    is_const: false,
                    is_transparent_wrapper: false,
                    param_closure_return_type_names: vec![],
                    type_param_ids: vec![],
                    explicit_type_param_ids: vec![],
                    callable_signature: None,
                    foreign_declaration: None,
                    has_source_body: true,
                },
            );
            idx += 1;
        }
    }
    stubs
}

#[test]
fn block_local_mount_imports_bootstrap_function_and_rejects_unmounted_sibling() {
    use std::sync::Arc;
    use verum_vbc::codegen::{ItemFailurePolicy, SourceExports};

    let provider_src = source(
        r#"
module pkg.driver;

public fn make_driver() -> Int { 42 }
public fn other_driver() -> Int { 99 }
"#,
    );
    let mut prov_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.driver"));
    prov_cg
        .collect_owned_unit_declarations(&[("pkg.driver", &provider_src)])
        .expect("collect provider");
    let mut exports = SourceExports::default();
    prov_cg.publish_source_exports(&mut exports);
    prov_cg
        .compile_owned_unit_items(&[("pkg.driver", &provider_src)], ItemFailurePolicy::Strict)
        .expect("compile provider");
    let provider = prov_cg.finalize_module_from_state().expect("finalize provider");
    let exports = Arc::new(exports);
    let stubs = stage1_stubs_for(&[&provider]);

    let consumer_src = source(
        r#"
module pkg.consumer;

public fn create() -> Int {
    mount pkg.driver.{make_driver};
    make_driver()
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.consumer"));
    cg.import_functions(&stubs);
    cg.set_source_exports(Arc::clone(&exports));
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("pkg.consumer", &consumer_src)],
        &[&provider],
        |_| None,
    )
    .expect("bootstrap body-local mount");
    cg.collect_owned_unit_declarations(&[("pkg.consumer", &consumer_src)])
        .expect("collect declarations");
    cg.compile_owned_unit_items(&[("pkg.consumer", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("compile body-local mount call");
    let compiled = cg.finalize_module_from_state().expect("finalize");
    assert!(compiled.find_function_by_name("pkg.consumer.create").is_some());

    // Negative control: body-local mount of `make_driver` must not leak `other_driver`
    // into a sibling function that did not mount it.
    let bad_consumer = source(
        r#"
module pkg.bad_consumer;

public fn first() -> Int {
    mount pkg.driver.{make_driver};
    make_driver()
}

public fn second() -> Int {
    other_driver()
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.bad_consumer"));
    bad_cg.import_functions(&stubs);
    bad_cg.set_source_exports(Arc::clone(&exports));
    bad_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("pkg.bad_consumer", &bad_consumer)],
            &[&provider],
            |_| None,
        )
        .expect("bootstrap bad consumer");
    bad_cg
        .collect_owned_unit_declarations(&[("pkg.bad_consumer", &bad_consumer)])
        .expect("collect bad consumer");
    let err = bad_cg
        .compile_owned_unit_items(&[("pkg.bad_consumer", &bad_consumer)], ItemFailurePolicy::Strict)
        .expect_err("unmounted sibling function must fail");
    assert!(
        err.to_string().contains("undefined function"),
        "unexpected error: {err}"
    );
}

#[test]
fn submodule_and_same_named_reexported_callable_preserve_both_bindings() {
    use std::sync::Arc;
    use verum_vbc::codegen::{ItemFailurePolicy, SourceExports};

    let sub_mod = source(
        r#"
module pkg.sql.compile;

public fn compile(x: Int) -> Int { x + 1 }
"#,
    );
    let parent_mod = source(
        r#"
module pkg.sql;

public module compile;
public mount .compile.{compile};
"#,
    );
    let mut sql_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.sql"));
    let sql_files = [("pkg.sql", &parent_mod), ("pkg.sql.compile", &sub_mod)];
    sql_cg
        .collect_owned_unit_declarations(&sql_files)
        .expect("collect pkg.sql");
    let mut exports = SourceExports::default();
    sql_cg.publish_source_exports(&mut exports);
    sql_cg
        .compile_owned_unit_items(&sql_files, ItemFailurePolicy::Strict)
        .expect("compile pkg.sql");
    let sql = sql_cg.finalize_module_from_state().expect("finalize pkg.sql");
    let exports = Arc::new(exports);
    let stubs = stage1_stubs_for(&[&sql]);

    let consumer_src = source(
        r#"
module pkg.session;

mount pkg.sql.{compile};

public fn prepare(n: Int) -> Int {
    compile(n)
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.session"));
    cg.import_functions(&stubs);
    cg.set_source_exports(Arc::clone(&exports));
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("pkg.session", &consumer_src)],
        &[&sql],
        |_| None,
    )
    .expect("bootstrap pkg.session");
    cg.collect_owned_unit_declarations(&[("pkg.session", &consumer_src)])
        .expect("collect pkg.session");
    cg.compile_owned_unit_items(&[("pkg.session", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("compile pkg.session");
    let compiled = cg.finalize_module_from_state().expect("finalize pkg.session");
    assert!(compiled.find_function_by_name("pkg.session.prepare").is_some());
}

#[test]
fn bare_record_variant_resolves_unique_sum_and_rejects_unknown_field() {
    let good_src = source(
        r#"
module pkg.tuf;

public type TufError is
    | Expired { role: Int }
    | Rollback { expected: Int, actual: Int };

public fn check_ver(e: Int, a: Int) -> TufError {
    Rollback { expected: e, actual: a }
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.tuf"));
    let compiled = cg.compile_module(&good_src).expect("compile bare record variant");
    assert!(compiled.find_function_by_name("pkg.tuf.check_ver").is_some());

    // Negative control: undeclared field on a bare record variant must be rejected.
    let bad_src = source(
        r#"
module pkg.tuf_bad;

public type TufError is
    | Rollback { expected: Int, actual: Int };

public fn check_bad(e: Int) -> TufError {
    Rollback { expected: e, nonexistent: 0 }
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.tuf_bad"));
    let err = bad_cg
        .compile_module(&bad_src)
        .expect_err("undeclared field on bare record variant must be rejected");
    assert!(
        err.to_string().contains("undeclared field") || err.to_string().contains("field"),
        "unexpected error: {err}"
    );
}

#[test]
fn imported_overloaded_binary_operator_selects_rhs_sibling_by_declaration() {
    use std::sync::Arc;
    use verum_vbc::codegen::{ItemFailurePolicy, SourceExports};

    let time_src = source(
        r#"
module pkg.time;

public type Sub<Rhs> is protocol {
    type Output;
    fn sub(self, rhs: Rhs) -> Self.Output;
};

public type Duration is { nanos: Int };
public type Instant is { nanos: Int };

implement Sub<Duration> for Instant {
    type Output = Instant;
    fn sub(self, rhs: Duration) -> Instant {
        Instant { nanos: self.nanos - rhs.nanos }
    }
}

implement Sub<Instant> for Instant {
    type Output = Duration;
    fn sub(self, rhs: Instant) -> Duration {
        Duration { nanos: self.nanos - rhs.nanos }
    }
}
"#,
    );
    let mut time_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.time"));
    time_cg
        .collect_owned_unit_declarations(&[("pkg.time", &time_src)])
        .expect("collect pkg.time");
    let mut exports = SourceExports::default();
    time_cg.publish_source_exports(&mut exports);
    time_cg
        .compile_owned_unit_items(&[("pkg.time", &time_src)], ItemFailurePolicy::Strict)
        .expect("compile pkg.time");
    let time_mod = time_cg.finalize_module_from_state().expect("finalize pkg.time");
    let exports = Arc::new(exports);
    let stubs = stage1_stubs_for(&[&time_mod]);

    let net_src = source(
        r#"
module pkg.net;

mount pkg.time.{Instant, Duration};

fn take_dur(d: Duration) -> Int { d.nanos }
fn take_inst(i: Instant) -> Int { i.nanos }

public fn diff() -> Int {
    let a = Instant { nanos: 100 };
    let b = Instant { nanos: 35 };
    let remaining = a - b;
    let chosen = if remaining.nanos < 50 { remaining } else { Duration { nanos: 50 } };
    let shifted = a - chosen;
    take_dur(chosen) + take_inst(shifted)
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.net"));
    cg.import_functions(&stubs);
    cg.set_source_exports(Arc::clone(&exports));
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("pkg.net", &net_src)],
        &[&time_mod],
        |_| None,
    )
    .expect("bootstrap pkg.net");
    cg.collect_owned_unit_declarations(&[("pkg.net", &net_src)])
        .expect("collect pkg.net");
    cg.compile_owned_unit_items(&[("pkg.net", &net_src)], ItemFailurePolicy::Strict)
        .expect("compile pkg.net with imported overloaded Instant.sub");
    cg.finalize_module_from_state().expect("finalize pkg.net");
}

#[test]
fn reference_formal_preprobe_and_uninstantiated_generic_record_bind_contextually() {
    use std::sync::Arc;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        r#"
module pkg.ctx_bind;

public type Inner<W> is { val: W };
implement<W> Inner<W> {
    public fn get_ref(&self) -> &W { &self.val }
}

public type Outer<W> is { inner: Inner<W> };
implement<W> Outer<W> {
    public fn get_ref(&self) -> &W { self.inner.get_ref() }
}

public type Edge<N, E> is { from: N, to: N, label: E };
public type World is { id: Int };

fn accept_edge(e: Edge<World, ()>) -> Int { e.from.id }

public fn build() -> Int {
    let w = World { id: 7 };
    let o = Outer { inner: Inner { val: w } };
    let _r = o.get_ref();
    accept_edge(pkg.ctx_bind.Edge { from: World { id: 1 }, to: World { id: 2 }, label: () })
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.ctx_bind"));
    let compiled = cg.compile_module(&src).expect("compile contextual generic record and ref formal");
    let fid = compiled.find_function_by_name("pkg.ctx_bind.build").expect("build fn");
    let value = Interpreter::new(Arc::new(compiled))
        .execute_function(fid)
        .expect("execute");
    assert_eq!(value.as_i64(), 1);
}

#[test]
fn retiring_pattern_field_allows_shadowed_scrutinee_and_rejects_live_outer_use() {
    use std::sync::Arc;
    use verum_vbc::interpreter::Interpreter;

    let ok_src = source(
        r#"
module pkg.shadow_match;

public type affine Token is { id: Int };
public type Opt<T> is None | Some(T);
public type Pol<T> is Pending | Ready(T);

fn consume(t: Token) -> Int { t.id }

public fn poll_once(flag: Bool) -> Int {
    let message = if flag { Pol.Ready(Opt.Some(Token { id: 11 })) } else { Pol.Pending };
    match message {
        Pol.Ready(Opt.Some(message)) => consume(message),
        _ => 0,
    }
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.shadow_match"));
    let compiled = cg
        .compile_module(&ok_src)
        .expect("shadowed scrutinee binding should transfer retiring payload");
    let fid = compiled
        .find_function_by_name("pkg.shadow_match.poll_once")
        .expect("poll_once");
    let value = Interpreter::new(Arc::new(compiled))
        .execute_function_with_args(fid, &[verum_vbc::Value::from_bool(true)])
        .expect("execute");
    assert_eq!(value.as_i64(), 11);

    // Negative control: observing the outer affine scrutinee inside the arm must still
    // prevent transferring its exclusive payload out of the live shell.
    let bad_src = source(
        r#"
module pkg.shadow_bad;

public type affine Token is { id: Int };
public type Opt<T> is None | Some(T);

fn consume(t: Token) -> Int { t.id }
fn peek(_x: &Opt<Token>) -> Int { 1 }

public fn poll_bad() -> Int {
    let message = Opt.Some(Token { id: 5 });
    match message {
        Opt.Some(inner) => {
            let _p = peek(&message);
            consume(inner)
        }
        Opt.None => 0,
    }
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.shadow_bad"));
    let err = bad_cg
        .compile_module(&bad_src)
        .expect_err("observing live scrutinee must block exclusive payload transfer");
    assert!(
        err.to_string().contains("exclusive value still owned by the scrutinee"),
        "unexpected error: {err}"
    );
}

#[test]
fn shared_rwlock_field_deref_read_compiles_cleanly() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let proto_src = source(
        r#"
module core.base.protocols;

public type Deref is protocol {
    type Target;
    fn deref(&self) -> &Self.Target;
};
"#,
    );
    let format_src = source(
        r#"
module core.configuration.format;

mount core.base.protocols.Deref;

public type ConfigFormat is protocol {
    fn id(&self) -> Int;
};

public type Shared<T> is { inner: T };
implement<T> Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.inner }
}

public type RwLock<T> is { val: T };
public type RwLockReadGuard<T> is { val: T };
implement<T> Deref for RwLockReadGuard<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.val }
}
implement<T> RwLock<T> {
    public fn read(&self) -> RwLockReadGuard<T> { RwLockReadGuard { val: self.val } }
}

public type Map<K, V> is { count: Int };
implement<K, V> Map<K, V> {
    public fn is_empty(&self) -> Bool { self.count == 0 }
}

public type FormatId is Int where |x| x >= 0;

public type FormatRegistry is {
    pub(in core.configuration) formats: Shared<RwLock<Map<FormatId, Shared<dyn ConfigFormat>>>>,
};
"#,
    );
    let mod_src = source(
        r#"
module core.configuration;

public module format;
mount core.base.protocols.Deref;
mount core.configuration.format.{FormatRegistry};

public fn initialize_builtin_registry(registry: &FormatRegistry) -> Bool {
    let guard = registry.formats.read();
    guard.is_empty()
}
"#,
    );
    let files = [
        ("core.base.protocols", &proto_src),
        ("core.configuration.format", &format_src),
        ("core.configuration", &mod_src),
    ];
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.configuration"));
    cg.collect_owned_unit_declarations(&files)
        .expect("collect core.configuration");
    cg.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)
        .expect("deref-projected pub(in core.configuration) field method should supply self argument evidence");
}

#[test]
fn impl_where_callable_bound_and_bare_self_constructor_compile_cleanly() {
    use std::sync::Arc;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        r#"
module pkg.weft_self;

public type Boxed<T> is { val: T };
implement<T> Boxed<T> {
    public fn wrap(v: T) -> Boxed<T> { Boxed { val: v } }
}

public type Handler is protocol {
    fn handle(&self, req: Int) -> Int;
};

public type ClosureHandler<F> is { f: F };

implement<F> Handler for ClosureHandler<F>
    where F: fn(Int) -> Int
{
    fn handle(&self, req: Int) -> Int {
        (self.f)(req)
    }
}

public type ChildState is { count: Int };
implement ChildState {
    public fn make(n: Int) -> Boxed<Self> {
        Boxed.wrap(Self { count: n })
    }
}

public fn run_check() -> Int {
    let h: ClosureHandler<fn(Int) -> Int> = ClosureHandler { f: |x: Int| -> Int { x * 3 } };
    let c = ChildState.make(4);
    h.handle(c.val.count)
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.weft_self"));
    let compiled = cg
        .compile_module(&src)
        .expect("where-clause callable bound and Self record literal must compile");
    let fid = compiled
        .find_function_by_name("pkg.weft_self.run_check")
        .expect("run_check");
    let value = Interpreter::new(Arc::new(compiled))
        .execute_function(fid)
        .expect("execute");
    assert_eq!(value.as_i64(), 12);
}

#[test]
fn refined_if_storage_propagates_to_refined_callee_and_still_rejects_generic_erasure() {
    use std::sync::Arc;
    use verum_vbc::interpreter::Interpreter;

    let ok_src = source(
        r#"
module pkg.kernel_level;

fn accept_level(level: Int{>= 0}) -> Int { level + 1 }

public fn pi_level(n: Int{>= 0}, m: Int{>= 0}) -> Int {
    let max_level = if n >= m { n } else { m };
    accept_level(max_level)
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.kernel_level"));
    let compiled = cg
        .compile_module(&ok_src)
        .expect("refined if-branch local must propagate storage carrier to refined callee");
    let fid = compiled
        .find_function_by_name("pkg.kernel_level.pi_level")
        .expect("pi_level");
    let value = Interpreter::new(Arc::new(compiled))
        .execute_function_with_args(
            fid,
            &[verum_vbc::Value::from_i64(2), verum_vbc::Value::from_i64(5)],
        )
        .expect("execute");
    assert_eq!(value.as_i64(), 6);

    // Negative control: refined storage must NOT silently satisfy an unbound generic `T`.
    let bad_src = source(
        r#"
module pkg.kernel_bad;

fn erase<T>(x: T) -> T { x }

public fn bad_level(n: Int{>= 0}, m: Int{>= 0}) -> Int {
    let max_level = if n >= m { n } else { m };
    erase(max_level)
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.kernel_bad"));
    let err = bad_cg
        .compile_module(&bad_src)
        .expect_err("refined if-branch local must not silently erase refinement into generic T");
    assert!(
        err.to_string().contains("missing source argument evidence"),
        "unexpected error: {err}"
    );
}

#[test]
fn retiring_tuple_whole_ident_and_typed_let_transfer_affine_values_cleanly() {
    use std::sync::Arc;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        r#"
module pkg.retire_sweep6;

public type affine Token is { id: Int };
public type PairTerm is Leaf(Token) | Both { a: Token, b: Token };
public type Pol<T> is Pending | Ready(T);

fn consume(t: Token) -> Int { t.id }

fn consume_term(t: PairTerm) -> Int {
    match t {
        PairTerm.Leaf(tok) => consume(tok),
        PairTerm.Both { a, b } => consume(a) + consume(b),
    }
}

public fn identity_or_extract(t: PairTerm) -> PairTerm {
    match t {
        PairTerm.Both { a, b } => PairTerm.Both { a, b },
        other => other,
    }
}

public fn compare_pair(a: PairTerm, b: PairTerm) -> Int {
    match (a, b) {
        (PairTerm.Leaf(ta), PairTerm.Leaf(tb)) => consume(ta) + consume(tb),
        (other, _) => consume_term(identity_or_extract(other)),
    }
}

public fn typed_let_retire(flag: Bool) -> Int {
    let msg: Pol<Token> = if flag { Pol.Ready(Token { id: 19 }) } else { Pol.Pending };
    match msg {
        Pol.Ready(msg) => consume(msg),
        Pol.Pending => 0,
    }
}

public fn run_all() -> Int {
    let r1 = compare_pair(
        PairTerm.Leaf(Token { id: 3 }),
        PairTerm.Leaf(Token { id: 4 }),
    );
    let r2 = typed_let_retire(true);
    r1 + r2
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.retire_sweep6"));
    let compiled = cg
        .compile_module(&src)
        .expect("tuple retiring pattern, whole-subject ident, and typed let must compile");
    let fid = compiled
        .find_function_by_name("pkg.retire_sweep6.run_all")
        .expect("run_all");
    let value = Interpreter::new(Arc::new(compiled))
        .execute_function(fid)
        .expect("execute");
    assert_eq!(value.as_i64(), 26);
}

#[test]
fn pure_submodule_mount_stays_namespace_without_unresolved_callable_error() {
    use std::sync::Arc;
    use verum_vbc::codegen::{ItemFailurePolicy, SourceExports};

    let child_src = source(
        r#"
module pkg.monads.io;
public type IoTag is { id: Int };
"#,
    );
    let parent_src = source(
        r#"
module pkg.monads;
public module io;
public mount .io;
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.monads"));
    let files = [("pkg.monads", &parent_src), ("pkg.monads.io", &child_src)];
    cg.collect_owned_unit_declarations(&files)
        .expect("collect pkg.monads");
    let mut exports = SourceExports::default();
    cg.publish_source_exports(&mut exports);
    let _ = Arc::new(exports);
    cg.resolve_pending_imports();
    cg.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)
        .expect("compile pkg.monads");
    cg.finalize_module_from_state()
        .expect("pure submodule mount must not defer as an unresolved callable re-export");
}

#[test]
fn while_let_retiring_match_transfers_affine_payload_and_rejects_outer_or_observed() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let ok_src = source(
        r#"
module pkg.while_retire_ok;

public type affine Handle is { fd: Int };
public type Opt<T> is None | Some(T);
public type Res<T, E> is Ok(T) | Err(E);

fn next_res(k: Int) -> Opt<Res<Handle, Int>> {
    if k <= 0 {
        Opt.None
    } else if k == 2 {
        Opt.Some(Res.Err(99))
    } else {
        Opt.Some(Res.Ok(Handle { fd: k * 10 }))
    }
}

fn consume(h: Handle) -> Int { h.fd }

public fn collect_sum(start: Int) -> Int {
    let mut total = 0;
    let mut k = start;
    while let Opt.Some(item) = next_res(k) {
        k = k - 1;
        match item {
            Res.Ok(h) => { total = total + consume(h); }
            Res.Err(e) => { return -e; }
        }
    }
    total
}

public fn run_ok() -> Int {
    let a = collect_sum(1);
    let b = collect_sum(3);
    a * 1000 + b
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.while_retire_ok"));
    cg.collect_owned_unit_declarations(&[("pkg.while_retire_ok", &ok_src)])
        .expect("collect ok");
    cg.compile_owned_unit_items(&[("pkg.while_retire_ok", &ok_src)], ItemFailurePolicy::Strict)
        .expect("exiting match inside while let must retire iteration-scoped affine binding");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let fid = module.find_function_by_name("pkg.while_retire_ok.run_ok").expect("run_ok");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    // collect_sum(1) = 10; collect_sum(3) => k=3 (+30), k=2 (returns -99); 10*1000 + (-99) = 9901
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(9901));

    // Negative control A: matching an OUTER binding inside while let must NOT retire it
    // because the outer binding outlives the loop iteration.
    let bad_outer_src = source(
        r#"
module pkg.while_retire_outer_bad;

public type affine Handle is { fd: Int };
public type Opt<T> is None | Some(T);
public type Res<T, E> is Ok(T) | Err(E);

fn next_flag(k: Int) -> Opt<Int> {
    if k > 0 { Opt.Some(k) } else { Opt.None }
}
fn consume(h: Handle) -> Int { h.fd }

public fn bad_outer() -> Int {
    let outer: Res<Handle, Int> = Res.Ok(Handle { fd: 7 });
    let mut k = 1;
    let mut total = 0;
    while let Opt.Some(_) = next_flag(k) {
        k = k - 1;
        match outer {
            Res.Ok(h) => { total = total + consume(h); }
            Res.Err(_) => {}
        }
    }
    total
}
"#,
    );
    let mut bad_outer_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.while_retire_outer_bad"));
    bad_outer_cg
        .collect_owned_unit_declarations(&[("pkg.while_retire_outer_bad", &bad_outer_src)])
        .expect("collect bad_outer");
    let err = bad_outer_cg
        .compile_owned_unit_items(&[("pkg.while_retire_outer_bad", &bad_outer_src)], ItemFailurePolicy::Strict)
        .expect_err("outer binding matched inside while let must still refuse exclusive transfer");
    assert!(
        err.to_string().contains("exclusive value still owned by the scrutinee"),
        "unexpected error: {err}"
    );

    // Negative control B: observing `item` before the exiting match inside while let must refuse.
    let bad_obs_src = source(
        r#"
module pkg.while_retire_obs_bad;

public type affine Handle is { fd: Int };
public type Opt<T> is None | Some(T);
public type Res<T, E> is Ok(T) | Err(E);

fn next_res(k: Int) -> Opt<Res<Handle, Int>> {
    if k > 0 { Opt.Some(Res.Ok(Handle { fd: k })) } else { Opt.None }
}
fn peek(_r: &Res<Handle, Int>) -> Int { 1 }
fn consume(h: Handle) -> Int { h.fd }

public fn bad_observed() -> Int {
    let mut k = 1;
    let mut total = 0;
    while let Opt.Some(item) = next_res(k) {
        k = k - 1;
        let _ = peek(&item);
        match item {
            Res.Ok(h) => { total = total + consume(h); }
            Res.Err(_) => {}
        }
    }
    total
}
"#,
    );
    let mut bad_obs_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.while_retire_obs_bad"));
    bad_obs_cg
        .collect_owned_unit_declarations(&[("pkg.while_retire_obs_bad", &bad_obs_src)])
        .expect("collect bad_obs");
    let err = bad_obs_cg
        .compile_owned_unit_items(&[("pkg.while_retire_obs_bad", &bad_obs_src)], ItemFailurePolicy::Strict)
        .expect_err("observing while-let binding before exiting match must still refuse exclusive transfer");
    assert!(
        err.to_string().contains("exclusive value still owned by the scrutinee"),
        "unexpected error: {err}"
    );
}

#[test]
fn qualified_core_foreign_call_resolves_and_rejects_unknown_foreign_path() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let raw_src = source(
        r#"
module core.sys.raw;

ffi RawApi {
    @extern("C")
    fn probe_fd(fd: Int32) -> Int32;
}
"#,
    );
    let io_src = source(
        r#"
module core.sys.io;

public fn probe(fd: Int32) -> Int32 {
    unsafe { core.sys.raw.probe_fd(fd) }
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.sys"));
    let files = [("core.sys.raw", &raw_src), ("core.sys.io", &io_src)];
    cg.collect_owned_unit_declarations(&files)
        .expect("collect core.sys");
    cg.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)
        .expect("qualified core.sys.raw.probe_fd foreign declaration must resolve");
    let module = cg.finalize_module_from_state().expect("finalize");
    assert!(module.find_function_by_name("core.sys.io.probe").is_some());

    // Negative control: calling a non-existent qualified foreign function must still fail.
    let bad_io_src = source(
        r#"
module core.sys.io_bad;

public fn probe_missing(fd: Int32) -> Int32 {
    unsafe { core.sys.raw.nonexistent_fd(fd) }
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.sys"));
    let bad_files = [("core.sys.raw", &raw_src), ("core.sys.io_bad", &bad_io_src)];
    bad_cg
        .collect_owned_unit_declarations(&bad_files)
        .expect("collect bad");
    bad_cg
        .compile_owned_unit_items(&bad_files, ItemFailurePolicy::Strict)
        .expect_err("unknown qualified foreign function must still be rejected");
}

#[test]
fn conditional_negation_protocol_proves_bounds_and_rejects_unsatisfied_operand() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let ok_src = source(
        r#"
module pkg.complex_neg;

public type Add<Rhs = Self> is protocol {
    type Output;
    fn add(self, rhs: Rhs) -> Self.Output;
};

public type Neg is protocol {
    type Output;
    fn neg(self) -> Self.Output;
};

implement Add<Float> for Float {
    type Output = Float;
    fn add(self, rhs: Float) -> Float { self + rhs }
}

implement Neg for Float {
    type Output = Float;
    fn neg(self) -> Float { -self }
}

public type Complex<T> is { re: T, im: T };

implement<T: Add<Output = T>> Add<Complex<T>> for Complex<T> {
    type Output = Complex<T>;
    fn add(self, rhs: Complex<T>) -> Complex<T> {
        Complex { re: self.re + rhs.re, im: self.im + rhs.im }
    }
}

implement<T: Neg<Output = T>> Neg for Complex<T> {
    type Output = Complex<T>;
    fn neg(self) -> Complex<T> {
        Complex { re: -self.re, im: -self.im }
    }
}

public fn add_inverse_re(r: Float, i: Float) -> Int {
    let z: Complex<Float> = Complex { re: r, im: i };
    let sum = z + (-z);
    sum.re as Int
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.complex_neg"));
    cg.collect_owned_unit_declarations(&[("pkg.complex_neg", &ok_src)])
        .expect("collect complex_neg");
    cg.compile_owned_unit_items(&[("pkg.complex_neg", &ok_src)], ItemFailurePolicy::Strict)
        .expect("conditional Neg impl on Complex<Float> must resolve and type `-z` inside `z + (-z)`");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let fid = module
        .find_function_by_name("pkg.complex_neg.add_inverse_re")
        .expect("add_inverse_re");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    let out = vm
        .execute_function_with_args(
            fid,
            &[verum_vbc::Value::from_f64(3.5), verum_vbc::Value::from_f64(-2.0)],
        )
        .expect("execute");
    assert_eq!(out.try_as_i64(), Some(0));

    // Negative control: `Complex<NoNeg>` does NOT satisfy `T: Neg<Output = T>`, so `-z` must fail
    // when used as a typed Complex<NoNeg> argument.
    let bad_src = source(
        r#"
module pkg.complex_neg_bad;

public type Neg is protocol {
    type Output;
    fn neg(self) -> Self.Output;
};
public type NoNeg is { raw: Int };
public type Complex<T> is { re: T, im: T };
implement<T: Neg<Output = T>> Neg for Complex<T> {
    type Output = Complex<T>;
    fn neg(self) -> Complex<T> {
        Complex { re: -self.re, im: -self.im }
    }
}
fn id<T>(c: T) -> T { c }
public fn bad_neg() -> Complex<NoNeg> {
    let z: Complex<NoNeg> = Complex { re: NoNeg { raw: 1 }, im: NoNeg { raw: 2 } };
    id(-z)
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.complex_neg_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("pkg.complex_neg_bad", &bad_src)])
        .expect("collect bad");
    let err = bad_cg
        .compile_owned_unit_items(&[("pkg.complex_neg_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("unsatisfied conditional Neg bound on Complex<NoNeg> must not type `-z`");
    assert!(
        err.to_string().contains("missing source argument evidence"),
        "unexpected error: {err}"
    );
}

#[test]
fn reexported_nominal_associated_constant_resolves_across_facade_module() {
    use std::sync::Arc;
    use verum_vbc::codegen::{ItemFailurePolicy, SourceExports};
    use verum_vbc::interpreter::Interpreter;

    let frame_src = source(
        r#"
module pkg.http2.frame;

public type SettingId is ();
implement SettingId {
    public const MAX_CONCURRENT_STREAMS: UInt16 = 3;
}
"#,
    );
    let facade_src = source(
        r#"
module pkg.http2;

public mount .frame.SettingId;
"#,
    );
    let weft_src = source(
        r#"
module pkg.weft;

mount pkg.http2.SettingId;

fn take_pair(p: (UInt16, UInt32)) -> Int {
    (p.0 as Int) * 100 + (p.1 as Int)
}

public fn build_setting() -> Int {
    take_pair((SettingId.MAX_CONCURRENT_STREAMS, 42_u32))
}
"#,
    );
    let all_files = [
        ("pkg.http2.frame", &frame_src),
        ("pkg.http2", &facade_src),
        ("pkg.weft", &weft_src),
    ];
    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    let _iface = iface_cg
        .collect_owned_declaration_interface(&all_files)
        .expect("collect interface");
    let mut exports = SourceExports::default();
    iface_cg.publish_source_exports(&mut exports);
    let exports = Arc::new(exports);

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    cg.set_source_exports(exports);
    cg.collect_owned_unit_declarations(&all_files)
        .expect("collect all");
    cg.resolve_pending_imports();
    cg.compile_owned_unit_items(&all_files, ItemFailurePolicy::Strict)
        .expect("re-exported SettingId.MAX_CONCURRENT_STREAMS must resolve as UInt16");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let fid = module
        .find_function_by_name("pkg.weft.build_setting")
        .expect("build_setting");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(342));
}

#[test]
fn bare_non_generic_tuple_variant_and_borrowed_qualified_call_preserve_declared_types() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let hash_src = source(
        r#"
module pkg.hash;

public fn digest(n: Byte) -> [Byte; 4] { [n, n + 1, n + 2, n + 3] }
"#,
    );
    let app_src = source(
        r#"
module pkg.app;

mount pkg.hash;

public type Opt<T> is None | Some(T);
public type Payload is { count: Int };
public type OldTuple is
    | Full(Payload)
    | KeyOnly(Payload);

fn unwrap_old(x: Opt<OldTuple>) -> Int {
    match x {
        Opt.Some(OldTuple.KeyOnly(p)) => p.count,
        Opt.Some(OldTuple.Full(p)) => p.count + 100,
        Opt.None => 0,
    }
}

fn read_digest(bytes: &[Byte]) -> Int {
    bytes.len()
}

public fn run_app(flag: Bool) -> Int {
    let lifted = if flag {
        Opt.Some(KeyOnly(Payload { count: 11 }))
    } else {
        Opt.None
    };
    let a = unwrap_old(lifted);
    let b = read_digest(&pkg.hash.digest(30_u8));
    a * 100 + b
}
"#,
    );
    let files = [("pkg.hash", &hash_src), ("pkg.app", &app_src)];
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    cg.collect_owned_unit_declarations(&files)
        .expect("collect pkg");
    cg.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)
        .expect("bare non-generic tuple variant KeyOnly(...) and &pkg.hash.digest(...) must preserve exact types");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let fid = module.find_function_by_name("pkg.app.run_app").expect("run_app");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    let out = vm
        .execute_function_with_args(fid, &[verum_vbc::Value::from_bool(true)])
        .expect("execute");
    assert_eq!(out.try_as_i64(), Some(1104));

    // Negative control: passing unborrowed `pkg.hash.digest(30_u8)` ([Byte; 4]) where
    // `bytes: &[Byte]` is required must fail rather than conflating value and reference.
    let bad_app_src = source(
        r#"
module pkg.app_bad;

mount pkg.hash;

fn read_digest(bytes: &[Byte]) -> Int { bytes.len() }
public fn bad_borrow() -> Int {
    read_digest(pkg.hash.digest(30_u8))
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    let bad_files = [("pkg.hash", &hash_src), ("pkg.app_bad", &bad_app_src)];
    bad_cg
        .collect_owned_unit_declarations(&bad_files)
        .expect("collect bad");
    bad_cg
        .compile_owned_unit_items(&bad_files, ItemFailurePolicy::Strict)
        .expect_err("unborrowed qualified call result [Byte; 4] must not satisfy &[Byte] parameter");
}

#[test]
fn byte_alias_inherited_default_ne_resolves_and_executes() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        r#"
module core.base.byte_eq_test;

public type Byte is UInt8;

public type PartialEq is protocol {
    fn eq(&self, other: &Self) -> Bool;
    fn ne(&self, other: &Self) -> Bool {
        !self.eq(other)
    }
};

implement PartialEq for Byte {
    fn eq(&self, other: &Byte) -> Bool {
        *self == *other
    }
}

public fn check_ne(a: Byte, b: Byte) -> Int {
    if a.ne(&b) { 1 } else { 0 }
}

public fn run_byte_ne() -> Int {
    let diff = check_ne(3_u8, 4_u8);
    let same = check_ne(5_u8, 5_u8);
    diff * 10 + same
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.base"));
    cg.collect_owned_unit_declarations(&[("core.base.byte_eq_test", &src)])
        .expect("collect byte_eq_test");
    cg.compile_owned_unit_items(&[("core.base.byte_eq_test", &src)], ItemFailurePolicy::Strict)
        .expect("compile byte_eq_test items");
    cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .expect("inherited default Byte.ne must resolve Byte.eq cleanly");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let fid = module
        .find_function_by_name("core.base.byte_eq_test.run_byte_ne")
        .expect("run_byte_ne");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(10));
}

#[test]
fn owned_generic_array_for_loop_preserves_item_type_even_with_array_protocol_impl() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let proto_src = source(
        r#"
module core.base.protocols;

public type PartialEq is protocol {
    fn eq(&self, other: &Self) -> Bool;
};

implement<T: PartialEq, const N: Int> PartialEq for [T; N] {
    fn eq(&self, other: &[T; N]) -> Bool {
        let _ = other;
        true
    }
}
"#,
    );
    let list_src = source(
        r#"
module core.collections.list_from_test;

public type Sink<T> is { count: Int };
implement<T> Sink<T> {
    public fn new() -> Sink<T> { Sink { count: 0 } }
    public fn push(&mut self, item: T) {
        let _ = item;
        self.count = self.count + 1;
    }
    public fn from(array: [T; _]) -> Sink<T> {
        let mut out: Sink<T> = Sink.new();
        for item in array {
            out.push(item);
        }
        out
    }
}
"#,
    );
    let files = [
        ("core.base.protocols", &proto_src),
        ("core.collections.list_from_test", &list_src),
    ];
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.collections"));
    cg.collect_owned_unit_declarations(&files)
        .expect("collect array for-loop test");
    cg.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)
        .expect("for item in [T; _] must route to owned array iteration even when PartialEq for [T; N] exists");
    cg.finalize_module_from_state().expect("finalize");

    // Negative control: iterating an unconstrained generic `T` must still fail closed.
    let bad_src = source(
        r#"
module core.collections.bad_for;

public fn bad_iter<T>(xs: T) -> Int {
    let mut n = 0;
    for _x in xs {
        n = n + 1;
    }
    n
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.collections"));
    bad_cg
        .collect_owned_unit_declarations(&[("core.collections.bad_for", &bad_src)])
        .expect("collect bad_for");
    let err = bad_cg
        .compile_owned_unit_items(&[("core.collections.bad_for", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("unbounded generic for-loop operand must still be rejected");
    assert!(
        err.to_string().contains("generic for-loop operand requires its declared Iterator or IntoIterator protocol"),
        "unexpected error: {err}"
    );
}

#[test]
fn blanket_into_future_output_projection_agrees_with_future_and_rejects_true_conflict() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let ok_src = source(
        r#"
module pkg.sem_future_ok;

public type Pol<T> is Pending | Ready(T);
public type Res<T, E> is Ok(T) | Err(E);
public type SemErr is Closed;

public type Future is protocol {
    type Output;
    fn poll(&mut self) -> Pol<Self.Output>;
};

public type IntoFuture is protocol {
    type Output;
    type IntoFut: Future<Output = Self.Output>;
    fn into_future(self) -> Self.IntoFut;
};

implement<F: Future> IntoFuture for F {
    type Output = F.Output;
    type IntoFut = F;
    fn into_future(self) -> F { self }
}

public type PermitWait is { fail: Bool };
implement Future for PermitWait {
    type Output = Res<(), SemErr>;
    fn poll(&mut self) -> Pol<Self.Output> {
        if self.fail { Pol.Ready(Res.Err(SemErr.Closed)) } else { Pol.Ready(Res.Ok(())) }
    }
}

public type SemaphoreFuture is { wait: PermitWait };
implement Future for SemaphoreFuture {
    type Output = Res<Int, SemErr>;
    fn poll(&mut self) -> Pol<Self.Output> {
        match self.wait.poll() {
            Pol.Pending => Pol.Pending,
            Pol.Ready(Res.Err(error)) => Pol.Ready(Res.Err(error)),
            Pol.Ready(Res.Ok(())) => Pol.Ready(Res.Ok(42)),
        }
    }
}

public fn run_poll() -> Int {
    let mut ok_fut = SemaphoreFuture { wait: PermitWait { fail: false } };
    let mut err_fut = SemaphoreFuture { wait: PermitWait { fail: true } };
    let a = match ok_fut.poll() {
        Pol.Ready(Res.Ok(v)) => v,
        _ => 0,
    };
    let b = match err_fut.poll() {
        Pol.Ready(Res.Err(SemErr.Closed)) => 1,
        _ => 0,
    };
    a * 10 + b
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.sem_future_ok"));
    cg.collect_owned_unit_declarations(&[("pkg.sem_future_ok", &ok_src)])
        .expect("collect sem_future_ok");
    cg.compile_owned_unit_items(&[("pkg.sem_future_ok", &ok_src)], ItemFailurePolicy::Strict)
        .expect("blanket IntoFuture self-projection must not conflict with concrete Future::Output");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let fid = module
        .find_function_by_name("pkg.sem_future_ok.run_poll")
        .expect("run_poll");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(421));

    // Negative control: two protocols with genuinely conflicting concrete `Output` types
    // must still refuse unqualified `Self.Output` resolution.
    let bad_src = source(
        r#"
module pkg.sem_future_conflict;

public type Pol<T> is Pending | Ready(T);
public type Res<T, E> is Ok(T) | Err(E);
public type ErrA is A;
public type ErrB is B;

public type ProtoA is protocol {
    type Output;
    fn step_a(&mut self) -> Pol<Self.Output>;
};
public type ProtoB is protocol {
    type Output;
    fn step_b(&mut self) -> Pol<Self.Output>;
};

public type Dual is { tag: Int };
implement ProtoA for Dual {
    type Output = Res<(), ErrA>;
    fn step_a(&mut self) -> Pol<Res<(), ErrA>> { Pol.Ready(Res.Err(ErrA.A)) }
}
implement ProtoB for Dual {
    type Output = Res<(), ErrB>;
    fn step_b(&mut self) -> Pol<Res<(), ErrB>> { Pol.Ready(Res.Err(ErrB.B)) }
}
implement Dual {
    pub fn ambig(&mut self) -> Pol<Self.Output> { self.step_a() }
}
public fn probe_conflict(d: &mut Dual) -> Int {
    match d.ambig() {
        Pol.Ready(Res.Err(e)) => {
            let copied = e;
            let _ = copied;
            1
        }
        _ => 0,
    }
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.sem_future_conflict"));
    bad_cg
        .collect_owned_unit_declarations(&[("pkg.sem_future_conflict", &bad_src)])
        .expect("collect conflict");
    bad_cg
        .compile_owned_unit_items(&[("pkg.sem_future_conflict", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("genuinely conflicting Output associated types across ProtoA and ProtoB must fail closed");
}

#[test]
fn transducer_compose_fold_binds_closure_accumulator_from_expected_return() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let base_src = source(
        r#"
module core.base.iterator;

mount core.collections.list.List;

public type Maybe<T> is None | Some(T);

public type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
    fn fold<B, F: fn(B, Self.Item) -> B>(mut self, init: B, f: F) -> B {
        let mut acc = init;
        while let Maybe.Some(item) = self.next() {
            acc = f(acc, item);
        }
        acc
    }
};

public type IntoIterator is protocol {
    type Item;
    type IntoIter: Iterator<Item = Self.Item>;
    fn into_iter(self) -> Self.IntoIter;
};

public type Boxed<A, B> is {
    tag: Int,
};

public module Boxed {
    public fn identity<A>() -> Boxed<A, A> {
        Boxed { tag: 1 }
    }

    public fn compose2<A, B, C>(first: Boxed<A, B>, second: Boxed<B, C>) -> Boxed<A, C> {
        Boxed { tag: first.tag + second.tag }
    }

    public fn compose<A>(items: List<Boxed<A, A>>) -> Boxed<A, A> {
        items.into_iter().fold(
            identity(),
            |acc, t| compose2(acc, t)
        )
    }
}
"#,
    );
    let list_src = source(
        r#"
module core.collections.list;

mount core.base.iterator.{Maybe, Iterator, IntoIterator, Boxed};

public type List<T> is {
    first: T,
    second: T,
};

public type IntoList<T> is {
    idx: Int,
    first: T,
    second: T,
};

implement<T> IntoIterator for List<T> {
    type Item = T;
    type IntoIter = IntoList<T>;

    fn into_iter(self) -> IntoList<T> {
        IntoList { idx: 0, first: self.first, second: self.second }
    }
}

implement<T> Iterator for IntoList<T> {
    type Item = T;

    fn next(&mut self) -> Maybe<T> {
        if self.idx == 0 {
            self.idx = 1;
            Maybe.Some(self.first)
        } else if self.idx == 1 {
            self.idx = 2;
            Maybe.Some(self.second)
        } else {
            Maybe.None
        }
    }
}

public fn run_compose() -> Int {
    let items: List<Boxed<Int, Int>> = List {
        first: Boxed { tag: 10 },
        second: Boxed { tag: 20 },
    };
    Boxed.compose(items).tag
}
"#,
    );

    let all_sources = [
        ("core.base.iterator", &base_src),
        ("core.collections.list", &list_src),
    ];
    let mut iface_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let iface = iface_cg
        .collect_owned_declaration_interface(&all_sources)
        .expect("collect interface");
    let exports = iface_cg.export_function_view();

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.base"));
    // Seed forward stubs for methods in declaration_interface just like stdlib_bootstrap.
    let mut stubs = std::collections::HashMap::new();
    let mut next_stub = verum_vbc::stub_ranges::STAGE1_BASE;
    for method in &iface.functions {
        if method.parent_type.is_none() || !method.has_source_body {
            continue;
        }
        let Some(owner) = method.origin_module.and_then(|id| iface.strings.get(id)) else {
            continue;
        };
        let Some(leaf) = iface.strings.get(method.name) else {
            continue;
        };
        let key = verum_vbc::module::qualify_module_name(owner, leaf);
        if let Some(&source_info) = exports.get(&verum_common::Text::from(key.as_str())) {
            let mut forward = source_info.clone();
            forward.id = verum_vbc::module::FunctionId(next_stub);
            forward.callable_signature = None;
            forward.return_type = None;
            forward.yield_type = None;
            stubs.insert(key, forward);
            next_stub -= 1;
        }
    }
    cg.import_functions(&stubs);
    cg.import_owned_bootstrap_nominal_dependencies_with_resolver(
        &[("core.base.iterator", &base_src)],
        &[&iface],
        |_| None,
    )
    .expect("import bootstrap deps");
    cg.collect_owned_unit_declarations(&[("core.base.iterator", &base_src)])
        .expect("collect core.base");
    cg.resolve_pending_imports();
    cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .expect("compile default methods");
    cg.compile_owned_unit_items(&[("core.base.iterator", &base_src)], ItemFailurePolicy::Strict)
        .expect("compose should infer closure accumulator type from fold expected return");
    cg.finalize_module_from_state().expect("finalize");

    // Combined execution check: compile a real 2-element iterable and execute `Boxed.compose`.
    let exec_src = source(
        r#"
module pkg.compose_exec;

public type Maybe<T> is None | Some(T);

public type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
    fn fold<B, F: fn(B, Self.Item) -> B>(mut self, init: B, f: F) -> B {
        let mut acc = init;
        while let Maybe.Some(item) = self.next() {
            acc = f(acc, item);
        }
        acc
    }
};

public type IntoIterator is protocol {
    type Item;
    type IntoIter: Iterator<Item = Self.Item>;
    fn into_iter(self) -> Self.IntoIter;
};

public type PairSeq<T> is { first: T, second: T };
public type PairIter<T> is { idx: Int, first: T, second: T };

implement<T> IntoIterator for PairSeq<T> {
    type Item = T;
    type IntoIter = PairIter<T>;
    fn into_iter(self) -> PairIter<T> {
        PairIter { idx: 0, first: self.first, second: self.second }
    }
}

implement<T> Iterator for PairIter<T> {
    type Item = T;
    fn next(&mut self) -> Maybe<T> {
        if self.idx == 0 {
            self.idx = 1;
            Maybe.Some(self.first)
        } else if self.idx == 1 {
            self.idx = 2;
            Maybe.Some(self.second)
        } else {
            Maybe.None
        }
    }
}

public type Boxed<A, B> is { tag: Int };

public module Boxed {
    public fn identity<A>() -> Boxed<A, A> {
        Boxed { tag: 1 }
    }

    public fn compose2<A, B, C>(first: Boxed<A, B>, second: Boxed<B, C>) -> Boxed<A, C> {
        Boxed { tag: first.tag + second.tag }
    }

    public fn compose<A>(items: PairSeq<Boxed<A, A>>) -> Boxed<A, A> {
        items.into_iter().fold(
            identity(),
            |acc, t| compose2(acc, t)
        )
    }
}
"#,
    );
    let user_src = source(
        r#"
module pkg.compose_user;

mount pkg.compose_exec.{PairSeq, Boxed};

public fn run_compose() -> Int {
    let items: PairSeq<Boxed<Int, Int>> = PairSeq {
        first: Boxed { tag: 10 },
        second: Boxed { tag: 20 },
    };
    Boxed.compose(items).tag
}
"#,
    );
    let exec_files = [
        ("pkg.compose_exec", &exec_src),
        ("pkg.compose_user", &user_src),
    ];
    let mut exec_cg = VbcCodegen::with_config(CodegenConfig::new("pkg"));
    exec_cg
        .collect_owned_unit_declarations(&exec_files)
        .expect("collect exec");
    exec_cg.resolve_pending_imports();
    exec_cg
        .compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .expect("compile exec defaults");
    exec_cg
        .compile_owned_unit_items(&exec_files, ItemFailurePolicy::Strict)
        .expect("compile exec items");
    let module = Arc::new(exec_cg.finalize_module_from_state().expect("finalize exec"));
    let fid = module
        .find_function_by_name("pkg.compose_user.run_compose")
        .expect("run_compose");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(31));

    // Negative control 1: with no expected return type and unconstrained `identity()`,
    // the closure accumulator type must remain unknown and fail closed.
    let unconstrained_src = source(
        r#"
module core.base.bad_compose_unconstrained;

public type Maybe<T> is None | Some(T);
public type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
    fn fold<B, F: fn(B, Self.Item) -> B>(mut self, init: B, f: F) -> B {
        let mut acc = init;
        while let Maybe.Some(item) = self.next() {
            acc = f(acc, item);
        }
        acc
    }
};
public type Boxed<A, B> is { tag: Int };
public type Single<T> is { item: T, done: Bool };
implement<T> Iterator for Single<T> {
    type Item = T;
    fn next(&mut self) -> Maybe<T> {
        if self.done { Maybe.None } else { self.done = true; Maybe.Some(self.item) }
    }
}
fn identity<A>() -> Boxed<A, A> { Boxed { tag: 1 } }
fn compose2<A, B, C>(first: Boxed<A, B>, second: Boxed<B, C>) -> Boxed<A, C> {
    Boxed { tag: first.tag + second.tag }
}
public fn bad_discard<A>(iter: Single<Boxed<A, A>>) -> Int {
    let _ = iter.fold(identity(), |acc, t| compose2(acc, t));
    0
}
"#,
    );
    let mut bad1 = VbcCodegen::with_config(CodegenConfig::new("core.base"));
    bad1.collect_owned_unit_declarations(&[("core.base.bad_compose_unconstrained", &unconstrained_src)])
        .expect("collect bad1");
    bad1.compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .expect("defaults bad1");
    bad1.compile_owned_unit_items(
        &[("core.base.bad_compose_unconstrained", &unconstrained_src)],
        ItemFailurePolicy::Strict,
    )
    .expect_err("unconstrained fold(identity(), |acc, t| ...) without expected return must fail closed");

    // Negative control 2: when sibling `init` conflicts with the expected return type,
    // binding must reject the contradiction rather than silently accepting a mismatched closure.
    let conflict_src = source(
        r#"
module core.base.bad_compose_conflict;

public type Maybe<T> is None | Some(T);
public type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
    fn fold<B, F: fn(B, Self.Item) -> B>(mut self, init: B, f: F) -> B {
        let mut acc = init;
        while let Maybe.Some(item) = self.next() {
            acc = f(acc, item);
        }
        acc
    }
};
public type Boxed<A, B> is { tag: Int };
public type Single<T> is { item: T, done: Bool };
implement<T> Iterator for Single<T> {
    type Item = T;
    fn next(&mut self) -> Maybe<T> {
        if self.done { Maybe.None } else { self.done = true; Maybe.Some(self.item) }
    }
}
fn compose2<A, B, C>(first: Boxed<A, B>, second: Boxed<B, C>) -> Boxed<A, C> {
    Boxed { tag: first.tag + second.tag }
}
public fn bad_conflict<A>(iter: Single<Boxed<A, A>>) -> Boxed<A, A> {
    iter.fold(42, |acc, t| compose2(acc, t))
}
"#,
    );
    let mut bad2 = VbcCodegen::with_config(CodegenConfig::new("core.base"));
    bad2.collect_owned_unit_declarations(&[("core.base.bad_compose_conflict", &conflict_src)])
        .expect("collect bad2");
    bad2.compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .expect("defaults bad2");
    bad2.compile_owned_unit_items(
        &[("core.base.bad_compose_conflict", &conflict_src)],
        ItemFailurePolicy::Strict,
    )
    .expect_err("sibling init conflicting with expected return type must fail closed");
}

#[test]
fn protocol_associated_projection_bound_resolves_splice_and_merged_stream() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let src = source(
        r#"
module pkg.assoc_bounds;

public type Maybe<T> is None | Some(T);
public type Poll<T> is Pending | Ready(T);

public type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
};

public type IntoIterator is protocol {
    type Item;
    type IntoIter: Iterator<Item = Self.Item>;
    fn into_iter(self) -> Self.IntoIter;
};

public type BoxBag<T> is { count: Int, last: Maybe<T> };
implement<T> BoxBag<T> {
    public fn new() -> BoxBag<T> { BoxBag { count: 0, last: Maybe.None } }

    fn collect_iter<I: Iterator<Item = T>>(mut iter: I) -> BoxBag<T> {
        let mut out: BoxBag<T> = BoxBag.new();
        while let Maybe.Some(item) = iter.next() {
            out.count = out.count + 1;
            out.last = Maybe.Some(item);
        }
        out
    }

    public fn splice<I: IntoIterator<Item = T>>(&mut self, replacement: I) -> Int {
        let collected = BoxBag<T>.collect_iter(replacement.into_iter());
        self.count = self.count + collected.count;
        self.count
    }
}

public type OneShot<T> is { item: Maybe<T> };
implement<T> Iterator for OneShot<T> {
    type Item = T;
    fn next(&mut self) -> Maybe<T> {
        let out = self.item;
        self.item = Maybe.None;
        out
    }
}
implement<T> IntoIterator for OneShot<T> {
    type Item = T;
    type IntoIter = OneShot<T>;
    fn into_iter(self) -> OneShot<T> { self }
}

public type Stream is protocol {
    type Item;
    fn poll_next(&mut self) -> Poll<Maybe<Self.Item>>;
};

fn poll_merged_pair<A, Fst: Stream<Item = A>, Snd: Stream<Item = A>>(
    first: &mut Fst,
    second: &mut Snd,
) -> Poll<Maybe<A>> {
    match first.poll_next() {
        Poll.Ready(Maybe.Some(v)) => Poll.Ready(Maybe.Some(v)),
        _ => second.poll_next(),
    }
}

public type MergedStream<S1: Stream, S2: Stream<Item = S1.Item>> is {
    stream1: S1,
    stream2: S2,
    prefer_first: Bool,
};

implement<S1: Stream, S2: Stream<Item = S1.Item>> Stream for MergedStream<S1, S2> {
    type Item = S1.Item;

    fn poll_next(&mut self) -> Poll<Maybe<S1.Item>> {
        let prefer = self.prefer_first;
        self.prefer_first = !prefer;
        if prefer {
            poll_merged_pair<S1.Item, S1, S2>(&mut self.stream1, &mut self.stream2)
        } else {
            poll_merged_pair<S1.Item, S2, S1>(&mut self.stream2, &mut self.stream1)
        }
    }
}

public type ConstStream is { val: Int, done: Bool };
implement Stream for ConstStream {
    type Item = Int;
    fn poll_next(&mut self) -> Poll<Maybe<Int>> {
        if self.done {
            Poll.Ready(Maybe.None)
        } else {
            self.done = true;
            Poll.Ready(Maybe.Some(self.val))
        }
    }
}

public fn run_both() -> Int {
    let mut bag: BoxBag<Int> = BoxBag.new();
    let n = bag.splice(OneShot { item: Maybe.Some(7) });
    let mut merged: MergedStream<ConstStream, ConstStream> = MergedStream {
        stream1: ConstStream { val: 10, done: false },
        stream2: ConstStream { val: 20, done: false },
        prefer_first: true,
    };
    let a = match merged.poll_next() {
        Poll.Ready(Maybe.Some(v)) => v,
        _ => 0,
    };
    let b = match merged.poll_next() {
        Poll.Ready(Maybe.Some(v)) => v,
        _ => 0,
    };
    n * 100 + a + b
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("pkg.assoc_bounds"));
    cg.collect_owned_unit_declarations(&[("pkg.assoc_bounds", &src)])
        .expect("collect assoc_bounds");
    cg.compile_owned_unit_items(&[("pkg.assoc_bounds", &src)], ItemFailurePolicy::Strict)
        .expect("associated projection I.IntoIter and symbolic Stream.Item bounds must resolve cleanly");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize"));
    let fid = module
        .find_function_by_name("pkg.assoc_bounds.run_both")
        .expect("run_both");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(130));

    // Negative control: mismatched Stream.Item types (Int vs Bool) must still fail closed.
    let bad_src = source(
        r#"
module pkg.assoc_bounds_bad;

public type Maybe<T> is None | Some(T);
public type Poll<T> is Pending | Ready(T);
public type Stream is protocol {
    type Item;
    fn poll_next(&mut self) -> Poll<Maybe<Self.Item>>;
};
fn poll_pair<A, Fst: Stream<Item = A>, Snd: Stream<Item = A>>(
    first: &mut Fst,
    second: &mut Snd,
) -> Poll<Maybe<A>> {
    let _ = second;
    first.poll_next()
}
public fn bad_merge<S1: Stream<Item = Int>, S2: Stream<Item = Bool>>(
    a: &mut S1,
    b: &mut S2,
) -> Poll<Maybe<Int>> {
    poll_pair<Int, S1, S2>(a, b)
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("pkg.assoc_bounds_bad"));
    bad_cg
        .collect_owned_unit_declarations(&[("pkg.assoc_bounds_bad", &bad_src)])
        .expect("collect bad");
    bad_cg
        .compile_owned_unit_items(&[("pkg.assoc_bounds_bad", &bad_src)], ItemFailurePolicy::Strict)
        .expect_err("mismatched Stream.Item (Int vs Bool) must fail closed");
}

#[test]
fn representation_preserving_cast_argument_preserves_call_result_declaration() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let tensor_src = source(
        r#"
module core.math.tensor;

public type RealField is protocol {};
implement RealField for Int {}
public type DynTensor<T> is { tag: Int };
public fn unsqueeze<T: RealField>(x: &DynTensor<T>, dim: ISize) -> DynTensor<T> {
    DynTensor { tag: x.tag + (dim as Int) }
}
"#,
    );
    let simple_src = source(
        r#"
module core.math.simple;

public type SimpleTensor is { tag: Int };
public fn unsqueeze(a: &SimpleTensor, dim: ISize) -> SimpleTensor {
    SimpleTensor { tag: a.tag + (dim as Int) }
}
"#,
    );
    let nn_src = source(
        r#"
module core.math.nn;

mount super.tensor.DynTensor;

fn unsqueeze(x: &DynTensor<Float>, axis: USize) -> DynTensor<Float> {
    let _ = axis;
    DynTensor { tag: x.tag }
}
"#,
    );
    let autodiff_src = source(
        r#"
module core.math.autodiff;

mount super.tensor.{DynTensor, RealField, unsqueeze};

fn broadcast_to<T: RealField>(x: &DynTensor<T>, factor: Int) -> DynTensor<T> {
    DynTensor { tag: x.tag * factor }
}

public fn sum_axis_vjp<T: RealField>(
    axis: USize,
    grad_out: &DynTensor<T>,
) -> DynTensor<T> {
    let expanded = unsqueeze(grad_out, axis as ISize);
    broadcast_to(&expanded, 10)
}

public fn run_vjp() -> Int {
    let g: DynTensor<Int> = DynTensor { tag: 5 };
    sum_axis_vjp(3_usize, &g).tag
}
"#,
    );
    let files = [
        ("core.math.autodiff", &autodiff_src),
        ("core.math.nn", &nn_src),
        ("core.math.simple", &simple_src),
        ("core.math.tensor", &tensor_src),
    ];
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.math"));
    cg.collect_owned_unit_declarations(&files)
        .expect("collect math");
    cg.resolve_pending_imports();
    cg.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)
        .expect("sum_axis_vjp should keep DynTensor<T> after representation-preserving cast argument");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize math"));
    let fid = module
        .find_function_by_name("core.math.autodiff.run_vjp")
        .expect("run_vjp");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(80));

    // Negative control: casting `axis as Float` where `dim: ISize` is expected must
    // still fail closed rather than recovering `DynTensor<T>` from a mismatched call.
    let bad_autodiff_src = source(
        r#"
module core.math.bad_autodiff;

mount super.tensor.{DynTensor, RealField, unsqueeze};

fn broadcast_to<T: RealField>(x: &DynTensor<T>, factor: Int) -> DynTensor<T> {
    DynTensor { tag: x.tag * factor }
}

public fn bad_vjp<T: RealField>(
    axis: USize,
    grad_out: &DynTensor<T>,
) -> DynTensor<T> {
    let expanded = unsqueeze(grad_out, axis as Float);
    broadcast_to(&expanded, 10)
}
"#,
    );
    let bad_files = [
        ("core.math.bad_autodiff", &bad_autodiff_src),
        ("core.math.tensor", &tensor_src),
    ];
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.math"));
    bad_cg
        .collect_owned_unit_declarations(&bad_files)
        .expect("collect bad math");
    bad_cg.resolve_pending_imports();
    bad_cg
        .compile_owned_unit_items(&bad_files, ItemFailurePolicy::Strict)
        .expect_err("mismatched cast `axis as Float` for `ISize` param must fail closed");
}

#[test]
fn unimported_blanket_impl_does_not_poison_unrelated_protocol_obligations() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let async_src = source(
        r#"
module other.async_mod;

public type Future is protocol {
    type Output;
    fn poll(&mut self) -> Self.Output;
};

public type FutureExt is protocol extends Future {
    fn tag(&self) -> Int { 7 }
};

implement<F: Future> FutureExt for F {}
"#,
    );
    let mut async_cg = VbcCodegen::with_config(CodegenConfig::new("other.async_mod"));
    async_cg
        .collect_owned_unit_declarations(&[("other.async_mod", &async_src)])
        .expect("collect other.async_mod");
    let imported_blankets = async_cg.blanket_impls().to_vec();
    assert!(!imported_blankets.is_empty(), "expected blanket impl from other.async_mod");

    let client_src = source(
        r#"
module client.render;

public type Widget is protocol {
    fn measure(&self) -> Int;
};

public type Paragraph is { width: Int };

implement Widget for Paragraph {
    fn measure(&self) -> Int { self.width }
}

fn render_widget(widget: &(dyn Widget)) -> Int {
    widget.measure()
}

public fn run_draw() -> Int {
    let p = Paragraph { width: 42 };
    render_widget(&p)
}
"#,
    );

    // Path 1: `import_blanket_impls` (stdlib bootstrap path) with an unimported
    // module's blanket impl must not break unrelated `dyn Widget` proof obligations.
    let mut client_cg = VbcCodegen::with_config(CodegenConfig::new("client.render"));
    client_cg.import_blanket_impls(&imported_blankets);
    client_cg
        .collect_owned_unit_declarations(&[("client.render", &client_src)])
        .expect("collect client.render");
    client_cg
        .compile_owned_unit_items(&[("client.render", &client_src)], ItemFailurePolicy::Strict)
        .expect("unimported blanket must not poison unrelated dyn Widget obligation");
    let module = Arc::new(client_cg.finalize_module_from_state().expect("finalize client"));
    let fid = module
        .find_function_by_name("client.render.run_draw")
        .expect("run_draw");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(42));

    // Path 2: `collect_seeded_blanket_impls` (user-program stdlib blanket seeding path)
    // must likewise leave unimported blankets out of local obligation headers.
    let mut seeded_cg = VbcCodegen::with_config(CodegenConfig::new("client.render"));
    seeded_cg
        .collect_seeded_blanket_impls(&async_src)
        .expect("seed blankets");
    seeded_cg
        .collect_owned_unit_declarations(&[("client.render", &client_src)])
        .expect("collect seeded client.render");
    seeded_cg
        .compile_owned_unit_items(&[("client.render", &client_src)], ItemFailurePolicy::Strict)
        .expect("seeded unimported blanket must not poison unrelated dyn Widget obligation");
    seeded_cg
        .finalize_module_from_state()
        .expect("finalize seeded client");

    // Negative control: a LOCAL broken blanket inside `client.render` itself
    // must still fail with `unresolved protocol obligation`.
    let broken_local_src = source(
        r#"
module client.broken;

public type Widget is protocol {
    fn measure(&self) -> Int;
};

public type Paragraph is { width: Int };

implement Widget for Paragraph {
    fn measure(&self) -> Int { self.width }
}

implement<F: MissingBase> MissingDerived for F {}

fn render_widget(widget: &(dyn Widget)) -> Int {
    widget.measure()
}

public fn run_draw() -> Int {
    let p = Paragraph { width: 42 };
    render_widget(&p)
}
"#,
    );
    let mut broken_cg = VbcCodegen::with_config(CodegenConfig::new("client.broken"));
    broken_cg
        .collect_owned_unit_declarations(&[("client.broken", &broken_local_src)])
        .expect("collect broken_local");
    let err = broken_cg
        .compile_owned_unit_items(&[("client.broken", &broken_local_src)], ItemFailurePolicy::Strict)
        .expect_err("local unresolved blanket must still fail closed");
    assert!(
        err.to_string().contains("unresolved protocol obligation"),
        "unexpected error for broken local blanket: {err}"
    );
}

#[test]
fn imported_blanket_default_method_with_bound_only_owner_param_recovers_trigger_roles() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let provider_src = source(
        r#"
module core.async_sim;

public type Future is protocol {
    type Output;
    fn poll(&mut self) -> Self.Output;
};

public type ReadyFuture<T> is { value: T };

implement<T> Future for ReadyFuture<T> {
    type Output = T;
    fn poll(&mut self) -> T { self.value }
}

public type AndThenFuture<Fut1, F, Fut2> is {
    first: Fut1,
    next: F,
    second: Maybe<Fut2>,
};

implement<A, Fut1: Future<Output = A>, F: fn(A) -> Fut2, Fut2: Future> Future for AndThenFuture<Fut1, F, Fut2> {
    type Output = Fut2.Output;
    fn poll(&mut self) -> Self.Output {
        let v = self.first.poll();
        let mut fut2 = (self.next)(v);
        fut2.poll()
    }
}

public type FutureExt is protocol extends Future {
    fn and_then<Fut2: Future, F: fn(Self.Output) -> Fut2>(self, f: F) -> AndThenFuture<Self, F, Fut2> {
        AndThenFuture { first: self, next: f, second: Maybe.None }
    }
};

implement<F: Future> FutureExt for F {}
"#,
    );
    let mut provider_cg = VbcCodegen::with_config(CodegenConfig::new("core.async_sim"));
    provider_cg
        .collect_owned_unit_declarations(&[("core.async_sim", &provider_src)])
        .expect("collect provider");
    provider_cg
        .compile_owned_unit_items(&[("core.async_sim", &provider_src)], ItemFailurePolicy::Strict)
        .expect("compile provider items");
    provider_cg
        .compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .expect("compile provider default methods");
    let provider_exports = provider_cg.export_function_view().into_iter()
        .map(|(k, v)| (k.into_string(), v.clone()))
        .collect::<std::collections::HashMap<_, _>>();
    let provider_protocols = provider_cg.export_protocols();
    let provider_mod = provider_cg.finalize_module_from_state().expect("finalize provider");
    let and_then_id = provider_mod
        .find_function_by_name("core.async_sim.AndThenFuture.and_then")
        .expect("expected materialized blanket default AndThenFuture.and_then in provider");
    let and_then_desc = provider_mod.get_function(and_then_id).expect("and_then descriptor");
    let param_names: Vec<_> = and_then_desc
        .type_params
        .iter()
        .filter_map(|p| provider_mod.strings.get(p.name))
        .collect();
    assert!(
        param_names.contains(&"A") && param_names.contains(&"Fut1"),
        "expected bound-only impl param A on AndThenFuture.and_then, got: {param_names:?}"
    );

    let consumer_src = source(
        r#"
module consumer.ctx;

mount core.async_sim.{Future, FutureExt, ReadyFuture, AndThenFuture};

public fn touch(x: ReadyFuture<Int>) -> ReadyFuture<Int> {
    x
}
"#,
    );
    let run_consumer = |available: &VbcModule| -> CodegenResult<VbcModule> {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer.ctx"));
        cg.import_functions(&provider_exports);
        cg.import_protocol_declarations(&provider_protocols);
        cg.import_bootstrap_nominal_dependencies(&[&consumer_src], &[available])?;
        cg.collect_owned_unit_declarations(&[("consumer.ctx", &consumer_src)])?;
        cg.compile_owned_unit_items(&[("consumer.ctx", &consumer_src)], ItemFailurePolicy::Strict)?;
        cg.finalize_module_from_state()
    };

    // Positive: importing `core.async_sim` (carrying materialized blanket default
    // `AndThenFuture.and_then` whose owner param `A` is bound-only on the
    // triggering `Future for AndThenFuture<Fut1, F, Fut2>` impl) must succeed.
    let _consumer_mod = run_consumer(&provider_mod)
        .expect("importing materialized blanket default with bound-only owner param must succeed");

    // Negative control: corrupting the triggering `Future` row's cryptographic
    // `application.scope` on `AndThenFuture` must cause the consumer to reject
    // the tampered import rather than accepting an unproved owner implementation.
    let mut tampered = provider_mod.clone();
    let future_proto = tampered
        .types
        .iter()
        .find(|ty| tampered.strings.get(ty.name) == Some("Future"))
        .expect("Future descriptor")
        .id;
    let target_ty = tampered
        .types
        .iter_mut()
        .find(|ty| tampered.strings.get(ty.name) == Some("AndThenFuture"))
        .expect("AndThenFuture descriptor");
    let mut corrupted = false;
    for row in &mut target_ty.protocols {
        if row.protocol.0 == future_proto.0 {
            if let Some(app) = row.application.as_mut() {
                app.scope[0] ^= 0xFF;
                corrupted = true;
            }
        }
    }
    assert!(corrupted, "expected Future ProtocolImpl application scope on AndThenFuture");
    let err = run_consumer(&tampered)
        .expect_err("tampered blanket trigger scope must fail closed on import");
    assert!(
        matches!(err.kind, CodegenErrorKind::InvalidSourceSignature(_)),
        "expected InvalidSourceSignature on tampered trigger scope, got: {err}"
    );
}

// The runtime archive carries protocol headers. The source companion is
// the only place to recover executable defaults for a new client receiver.
const BLANKET_COMPANION: &str = r#"
module core.flow;
public type Flow is protocol {
    fn value(&self) -> Int;
    fn hint(&self) -> Int { 3 }
};
public type FlowExt is protocol extends Flow {
    fn score(&self) -> Int { 73 }
};
public type Unrelated is protocol {
    fn other(&self) -> Int { 99 }
};
implement<S: Flow> FlowExt for S {}
"#;

fn flow_companion(text: &str) -> verum_ast::Module {
    verum_fast_parser::FastParser::new()
        .parse_module_str(text, verum_ast::FileId::new(41))
        .unwrap()
}

fn flow_archive_consumer(provider: &verum_ast::Module) -> VbcCodegen {
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.flow"));
    let module = producer.compile_module(provider).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let archive = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let mut client = VbcCodegen::with_config(CodegenConfig::new("client.flow"));
    client.initialize();
    client.import_archive_module_types(&archive);
    client.check_source_declaration_error().unwrap();
    client
}

const DIRECT_GENERIC_PROTOCOL: &str = r#"
module core.flow;
public type Stage<A, B> is protocol {
    fn forward(&self, input: A) -> B;
    fn score(&self) -> Int { 73 }
};
public type Unrelated<T> is protocol { fn label(&self) -> Int { 11 } };
"#;

const DIRECT_GENERIC_CLIENT: &str = r#"
module client.flow;
mount core.flow.Stage;
type Probe is { sample: Int };
implement Stage<Int, Int> for Probe {
    fn forward(&self, input: Int) -> Int { input }
}
fn run() -> Int {
    let layer = Probe { sample: 11 };
    layer.score()
}
"#;

fn stage_source(
    owner: &str,
    file_id: verum_ast::FileId,
) -> CodegenResult<Option<verum_ast::Module>> {
    assert_eq!(owner, "core.flow");
    assert_eq!(file_id, verum_ast::FileId::new(41));
    Ok(Some(flow_companion(DIRECT_GENERIC_PROTOCOL)))
}

#[test]
fn archived_generic_protocol_restores_only_the_selected_header_and_default() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let mut client = flow_archive_consumer(&flow_companion(DIRECT_GENERIC_PROTOCOL));
    client.collect_protocol_definitions(&source(
        "module core.peer; public type Stage<T> is protocol { fn score(&self) -> Int { 19 } };",
    ));
    client.set_archive_protocol_loader(stage_source);
    let ast = source(DIRECT_GENERIC_CLIENT);
    let files = [("client.flow", &ast)];
    client.collect_owned_unit_declarations(&files).unwrap();
    client
        .compile_owned_unit_items(&files, ItemFailurePolicy::Strict)
        .unwrap();
    let protocols = client.export_protocols();
    assert_eq!(protocols["core.flow.Stage"].generics.len(), 2);
    assert!(
        protocols["core.flow.Stage"].default_methods["score"]
            .body
            .is_some()
    );
    assert_eq!(protocols["Stage"].source_module, "core.peer");
    assert!(!protocols.contains_key("core.flow.Unrelated"));
    let module = client.finalize_module_from_state().unwrap();
    let entry = module.find_function_by_name("client.flow.run").unwrap();
    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
}

#[test]
fn archived_generic_protocol_rejects_wrong_owner_file_header_and_arity() {
    use verum_vbc::codegen::ItemFailurePolicy;
    type Loader = fn(&str, verum_ast::FileId) -> CodegenResult<Option<verum_ast::Module>>;

    let reject = |load: Option<Loader>, text: &str, detail: &str| {
        let mut client = flow_archive_consumer(&flow_companion(DIRECT_GENERIC_PROTOCOL));
        if let Some(load) = load {
            client.set_archive_protocol_loader(load);
        }
        let ast = source(text);
        let files = [("client.flow", &ast)];
        let error = client
            .collect_owned_unit_declarations(&files)
            .and_then(|()| client.compile_owned_unit_items(&files, ItemFailurePolicy::Strict))
            .expect_err("an unproven protocol application must fail");
        assert!(
            matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(msg)
            if msg.contains(detail)),
            "{error}"
        );
    };

    let mismatch = "unmatched archived protocol companion for 'core.flow.Stage'";
    reject(
        None,
        DIRECT_GENERIC_CLIENT,
        "lacks its declaration-owned parameter header",
    );
    reject(
        Some(|_, _| {
            Ok(Some(flow_companion(
                &DIRECT_GENERIC_PROTOCOL.replace("core.flow", "core.peer"),
            )))
        }),
        DIRECT_GENERIC_CLIENT,
        mismatch,
    );
    reject(
        Some(|_, _| Ok(Some(source(DIRECT_GENERIC_PROTOCOL)))),
        DIRECT_GENERIC_CLIENT,
        mismatch,
    );
    reject(
        Some(|_, _| {
            Ok(Some(flow_companion(
                &DIRECT_GENERIC_PROTOCOL.replace("input: A", "input: B"),
            )))
        }),
        DIRECT_GENERIC_CLIENT,
        mismatch,
    );
    reject(
        Some(stage_source),
        &DIRECT_GENERIC_CLIENT.replace("Stage<Int, Int>", "Stage<Int>"),
        "missing a type argument",
    );
}

#[test]
fn archived_generic_protocol_without_defaults_uses_the_published_header_alone() {
    let provider = flow_companion(
        "module core.flow; public type Stage<A, B> is protocol { fn forward(&self, input: A) -> B; };",
    );
    let mut client = flow_archive_consumer(&provider);
    let ast = source(&DIRECT_GENERIC_CLIENT.replace("layer.score()", "layer.forward(73)"));
    let files = [("client.flow", &ast)];
    client.collect_owned_unit_declarations(&files).unwrap();
    client
        .compile_owned_unit_items(&files, verum_vbc::codegen::ItemFailurePolicy::Strict)
        .unwrap();
    let protocols = client.export_protocols();
    assert_eq!(protocols["core.flow.Stage"].generics.len(), 2);
    assert!(protocols["core.flow.Stage"].default_methods.is_empty());
}

#[test]
fn archived_blanket_defaults_bind_only_to_a_proven_client_receiver() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let compile = |implementation: &str| -> CodegenResult<VbcModule> {
        let mut client = flow_archive_consumer(&flow_companion(BLANKET_COMPANION));
        let peer = source(
            "module core.peer; public type FlowExt is protocol { fn label(&self) -> Int { 23 } };",
        );
        client.collect_protocol_definitions(&peer);
        let file = client.selected_protocol_source_file("core.flow.FlowExt").unwrap();
        assert_eq!(file, verum_ast::FileId::new(41));
        let companion = verum_fast_parser::FastParser::new()
            .parse_module_str(BLANKET_COMPANION, file)
            .unwrap();
        client.collect_seeded_blanket_impls(&companion)?;
        assert_eq!(client.blanket_impls().len(), 1);
        assert_eq!(client.blanket_impls()[0].source_module.as_deref(), Some("core.flow"));
        assert_eq!(client.blanket_impls()[0].declaration.span.file_id, file);
        let protocols = client.export_protocols();
        assert!(protocols["core.flow.FlowExt"].default_methods["score"].body.is_some());
        assert!(protocols["core.flow.Flow"].default_methods["hint"].body.is_some());
        assert_eq!(protocols["FlowExt"].source_module, "core.peer");
        assert!(protocols["core.peer.FlowExt"].default_methods.contains_key("label"));
        assert_eq!(protocols["core.flow.FlowExt"].source_module, "core.flow");
        assert!(!protocols.contains_key("core.flow.Unrelated"));

        let ast = source(&format!(r#"
module client.flow;
mount core.flow.{{Flow, FlowExt}};
type Probe is {{ sample: Int }};
{implementation}
fn run() -> Int {{
    let stream = Probe {{ sample: 11 }};
    stream.score()
}}
"#));
        let files = [("client.flow", &ast)];
        client.collect_owned_unit_declarations(&files)?;
        client.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)?;
        client.finalize_module_from_state()
    };

    let base = "implement Flow for Probe { fn value(&self) -> Int { self.sample } }";
    let explicit = "implement Probe { fn score(&self) -> Int { 29 } }";
    for (implementation, expected) in [(base.to_owned(), 73), (format!("{base} {explicit}"), 29)] {
        let module = compile(&implementation).unwrap();
        let entry = module.find_function_by_name("client.flow.run").unwrap();
        let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(expected));
    }
    let error = compile("").expect_err("without Flow there is no FlowExt witness");
    assert!(
        matches!(&error.kind, CodegenErrorKind::UndefinedFunction(name) if name.ends_with("Probe.score")),
        "{error}"
    );
}

#[test]
fn archived_blanket_replays_checked_predicates_without_replacing_the_written_signature() {
    use verum_ast::{ItemKind, TypeDeclBody, decl::ProtocolItemKind, source_signature};

    let text = BLANKET_COMPANION.replace("fn score(&self) -> Int { 73 }", "fn forward(self) -> Self { self }");
    let mut checked = flow_companion(&text);
    // The same annotations produced by semantic admission for a consuming
    // protocol default, before VBC publication strips its executable body.
    for item in &mut checked.items {
        let ItemKind::Type(ty) = &mut item.kind else { continue };
        let TypeDeclBody::Protocol(body) = &mut ty.body else { continue };
        for item in &mut body.items {
            let ProtocolItemKind::Function { decl, .. } = &mut item.kind else { continue };
            if source_signature::needs_checked_consumed_default(decl) {
                source_signature::set_checked_consumed_results(decl, &[]);
                source_signature::set_checked_consumed_applications(decl, &[]);
            }
        }
    }
    let mut client = flow_archive_consumer(&checked);
    client.collect_seeded_blanket_impls(&flow_companion(&text)).unwrap();
    let protocols = client.export_protocols();
    let method = &protocols["core.flow.FlowExt"].default_methods["forward"];
    assert!(method.body.is_some());
    assert!(source_signature::checked_consumed_results(method).is_some());
    assert!(source_signature::checked_consumed_applications(method).is_some());
    assert!(source_signature::has_checked_consumed_receiver_borrows(method));

    let mut client = flow_archive_consumer(&checked);
    let changed = text.replace(" -> Self { self }", " -> Mask { self }");
    let error = client.collect_seeded_blanket_impls(&flow_companion(&changed))
        .expect_err("checked predicates cannot authorize a different source return type");
    assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(_)), "{error}");
    assert!(!client.export_protocols().contains_key("core.flow.FlowExt"));
}

#[test]
fn archived_blanket_calls_resolve_in_the_companions_lexical_scope() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let helper = source("module core.helpers; public fn pick_score() -> Int { 73 }");
    let client = source(r#"
module client.flow;
mount core.flow.{Flow, FlowExt};
fn pick_score() -> Int { 91 }
fn selected_score() -> Int { 92 }
type Probe is { sample: Int };
implement Flow for Probe { fn value(&self) -> Int { self.sample } }
fn run() -> Int { let stream = Probe { sample: 11 }; stream.score() }
"#);
    for (mount, call) in [
        ("mount super.helpers.*;", "pick_score()"),
        ("mount super.helpers.pick_score as selected_score;", "selected_score()"),
    ] {
        let text = BLANKET_COMPANION
            .replace("module core.flow;", &format!("module core.flow; {mount}"))
            .replace("fn score(&self) -> Int { 73 }", &format!("fn score(&self) -> Int {{ {call} }}"));
        let companion = flow_companion(&text);
        let provider_files = [("core.helpers", &helper), ("core.flow", &companion)];
        let mut producer = VbcCodegen::with_config(CodegenConfig::new("core"));
        producer.collect_owned_unit_declarations(&provider_files).unwrap();
        producer.compile_owned_unit_items(&provider_files, ItemFailurePolicy::Strict).unwrap();
        let provider = producer.finalize_module_from_state().unwrap();
        let compile = |helpers: &verum_ast::Module| -> CodegenResult<VbcModule> {
            let mut codegen = VbcCodegen::with_config(CodegenConfig::new("client.flow"));
            codegen.initialize();
            codegen.import_archive_module_types(&provider);
            codegen.collect_seeded_blanket_impls(&companion)?;
            let files = [("core.helpers", helpers), ("client.flow", &client)];
            codegen.collect_owned_unit_declarations(&files)?;
            codegen.compile_owned_unit_items(&files, ItemFailurePolicy::Strict)?;
            codegen.finalize_module_from_state()
        };
        let module = compile(&helper).expect("resolve companion mount");
        let entry = module.find_function_by_name("client.flow.run").unwrap();
        let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(module)).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        for bad in ["module core.helpers;", "module core.helpers; fn pick_score() -> Int { 74 }"] {
            let error = compile(&source(bad)).expect_err("a client homonym cannot supply the import");
            assert!(matches!(&error.kind, CodegenErrorKind::UndefinedFunction(_)
                | CodegenErrorKind::InvalidSourceMount(_)), "{error}");
        }
    }
}

#[test]
fn archived_blanket_companion_rejects_foreign_or_conflicting_headers() {
    let mut client = flow_archive_consumer(&flow_companion(BLANKET_COMPANION));
    let parse = |text: &str| verum_fast_parser::FastParser::new()
        .parse_module_str(text, verum_ast::FileId::new(41))
        .unwrap();
    // A companion alone imports no nominal identity or executable method.
    let mut unmounted = VbcCodegen::with_config(CodegenConfig::new("client.local"));
    unmounted.collect_seeded_blanket_impls(&parse(BLANKET_COMPANION)).unwrap();
    assert!(unmounted.export_protocols().is_empty());
    assert!(unmounted.selected_protocol_source_file("core.flow.FlowExt").is_none());

    let foreign = parse(&BLANKET_COMPANION.replace("core.flow", "core.peer"));
    client.collect_seeded_blanket_impls(&foreign).unwrap();
    assert!(client.export_protocols().is_empty());

    // Keep the owner, name and source coordinates, change only the result.
    let changed = parse(&BLANKET_COMPANION.replace("score(&self) -> Int", "score(&self) -> U32"));
    let error = client.collect_seeded_blanket_impls(&changed)
        .expect_err("an executable companion cannot change the archived signature");
    assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(_)), "{error}");
    assert!(!client.export_protocols().contains_key("core.flow.FlowExt"));
}

#[test]
fn unimported_blanket_derived_protocol_skips_conditional_default_materialization() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let provider_src = source(
        r#"
module core.async_stream_sim;

public type Marker is protocol {};

public type Stream is protocol {
    type Item;
    fn poll_next(&mut self) -> Maybe<Self.Item>;
};

public type StreamExt is protocol extends Stream {
    fn tag_marked(&self) -> Int
    where Self.Item: Marker
    {
        1
    }
};

implement<S: Stream> StreamExt for S {}
"#,
    );
    let mut provider_cg = VbcCodegen::with_config(CodegenConfig::new("core.async_stream_sim"));
    provider_cg
        .collect_owned_unit_declarations(&[("core.async_stream_sim", &provider_src)])
        .expect("collect stream provider");
    provider_cg
        .compile_owned_unit_items(&[("core.async_stream_sim", &provider_src)], ItemFailurePolicy::Strict)
        .expect("compile stream provider");
    let provider_protocols = provider_cg.export_protocols();
    let provider_blankets = provider_cg.blanket_impls().to_vec();
    let provider_mod = provider_cg
        .finalize_module_from_state()
        .expect("finalize stream provider");

    // Consumer imports `Stream` ONLY (omitting `StreamExt`), while global
    // protocol declarations and blankets carry `StreamExt` from `core.async_stream_sim`.
    let consumer_src = source(
        r#"
module core.term_event_sim;

mount core.async_stream_sim.Stream;

public type EventStream is { done: Bool };

implement Stream for EventStream {
    type Item = Int;
    fn poll_next(&mut self) -> Maybe<Int> {
        Maybe.None
    }
}

public fn check() -> Int { 7 }
"#,
    );
    let mut consumer_cg = VbcCodegen::with_config(CodegenConfig::new("core.term_event_sim"));
    consumer_cg.import_protocol_declarations(&provider_protocols);
    consumer_cg.import_blanket_impls(&provider_blankets);
    consumer_cg
        .import_bootstrap_nominal_dependencies(&[&consumer_src], &[&provider_mod])
        .expect("import Stream");
    consumer_cg
        .collect_owned_unit_declarations(&[("core.term_event_sim", &consumer_src)])
        .expect("unimported blanket derived protocol StreamExt must not fail conditional default materialization");
    consumer_cg
        .compile_owned_unit_items(&[("core.term_event_sim", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("compile consumer");
    consumer_cg
        .compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .expect("compile consumer defaults");
    consumer_cg.finalize_module_from_state().expect("finalize consumer");
}

#[test]
fn generic_into_receiver_preserves_protocol_dispatch_instead_of_hijacking_target_from() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let base_src = source(
        r#"
module core.base_into_sim;

public type From<T> is protocol {
    fn from(value: T) -> Self;
};

public type Into<T> is protocol {
    fn into(self) -> T;
};

public type Opt<T> is Empty | Present(T);

implement<T> From<T> for Opt<T> {
    fn from(value: T) -> Opt<T> {
        Opt.Present(value)
    }
}
"#,
    );
    let mut base_cg = VbcCodegen::with_config(CodegenConfig::new("core.base_into_sim"));
    base_cg
        .collect_owned_unit_declarations(&[("core.base_into_sim", &base_src)])
        .expect("collect base_into_sim");
    base_cg
        .compile_owned_unit_items(&[("core.base_into_sim", &base_src)], ItemFailurePolicy::Strict)
        .expect("compile base_into_sim");
    let base_exports = base_cg
        .export_function_view()
        .into_iter()
        .map(|(k, v)| (k.into_string(), v.clone()))
        .collect::<std::collections::HashMap<_, _>>();
    let base_protocols = base_cg.export_protocols();
    let base_mod = base_cg
        .finalize_module_from_state()
        .expect("finalize base_into_sim");

    let runtime_src = source(
        r#"
module core.runtime_sim;

mount core.base_into_sim.{Into, Opt};

public type Config is { label: Opt<Int> };

implement Config {
    public fn new() -> Self {
        Self { label: Opt.Empty }
    }

    public fn with_label<N: Into<Int>>(mut self, value: N) -> Self {
        self.label = Opt.Present(value.into());
        self
    }
}

public type Code is { raw: Int };

implement Into<Int> for Code {
    fn into(self) -> Int {
        self.raw + 10
    }
}

public fn run_generic_into() -> Int {
    let cfg = Config.new().with_label(Code { raw: 32 });
    match cfg.label {
        Opt.Present(v) => v,
        Opt.Empty => -1,
    }
}
"#,
    );
    let mut runtime_cg = VbcCodegen::with_config(CodegenConfig::new("core.runtime_sim"));
    runtime_cg.import_functions(&base_exports);
    runtime_cg.import_protocol_declarations(&base_protocols);
    runtime_cg
        .import_bootstrap_nominal_dependencies(&[&runtime_src], &[&base_mod])
        .expect("import base_into_sim");
    runtime_cg
        .collect_owned_unit_declarations(&[("core.runtime_sim", &runtime_src)])
        .expect("collect runtime_sim");
    runtime_cg
        .compile_owned_unit_items(&[("core.runtime_sim", &runtime_src)], ItemFailurePolicy::Strict)
        .expect("generic N: Into<Int> receiver must dispatch via Into.into rather than hijacking Opt.from");
    let runtime_mod = runtime_cg
        .finalize_module_from_state()
        .expect("finalize runtime_sim");
    // Opt still carries its provider's From slot even though the call uses Into.
    // A relocatable consumer alone must fail executable validation on that import.
    let error = verum_vbc::validate::validate_module(&runtime_mod)
        .expect_err("unlinked protocol method must not be executable");
    assert!(
        matches!(error, verum_vbc::VbcError::InvalidFunctionId(id)
            if runtime_mod.external_function_names.iter().any(|(symbol, _)| symbol.0 == id)),
        "unexpected validation error: {error}"
    );
    let mut linker = verum_vbc::linker::VbcLinker::new("aarch64-apple-darwin");
    linker.add_user_module(base_mod).expect("link base_into_sim");
    linker.add_user_module(runtime_mod).expect("link runtime_sim");
    let module = Arc::new(linker.finalize());
    let fid = module
        .find_function_by_name("core.runtime_sim.run_generic_into")
        .expect("run_generic_into");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(42));
}

#[test]
fn conditional_protocol_associated_output_proves_satisfied_premise_and_rejects_unsatisfied() {
    use std::sync::Arc;
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::interpreter::Interpreter;

    let ok_src = source(
        r#"
module core.shell_sim;

public type Future is protocol {
    type Output;
    fn poll(&mut self) -> Self.Output;
};

public type ProcessCancellation is protocol {
    fn code(&self) -> Int;
};

public type JobCancellation is { tag: Int };

implement ProcessCancellation for JobCancellation {
    fn code(&self) -> Int { self.tag }
}

public type ProcessFuture<C> is { cancel: C };

implement<C: ProcessCancellation> Future for ProcessFuture<C> {
    type Output = Int;
    fn poll(&mut self) -> Int { self.cancel.code() }
}

public fn drive<T, F: Future<Output = T>>(mut future: F) -> T {
    future.poll()
}

public fn run_spawn() -> Int {
    let p = ProcessFuture { cancel: JobCancellation { tag: 99 } };
    drive<Int, ProcessFuture<JobCancellation>>(p)
}
"#,
    );
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.shell_sim"));
    cg.collect_owned_unit_declarations(&[("core.shell_sim", &ok_src)])
        .expect("collect shell_sim");
    cg.compile_owned_unit_items(&[("core.shell_sim", &ok_src)], ItemFailurePolicy::Strict)
        .expect("satisfied conditional premise JobCancellation: ProcessCancellation must prove ProcessFuture.Output = Int");
    let module = Arc::new(cg.finalize_module_from_state().expect("finalize shell_sim"));
    let fid = module
        .find_function_by_name("core.shell_sim.run_spawn")
        .expect("run_spawn");
    let mut vm = Interpreter::try_new_validated(module).expect("vm");
    assert_eq!(vm.execute_function(fid).unwrap().try_as_i64(), Some(99));

    // Negative control 1: FakeCancel does NOT implement ProcessCancellation -> must fail closed.
    let bad_premise_src = source(
        r#"
module core.shell_bad_premise;

public type Future is protocol {
    type Output;
    fn poll(&mut self) -> Self.Output;
};

public type ProcessCancellation is protocol {
    fn code(&self) -> Int;
};

public type FakeCancel is { tag: Int };

public type ProcessFuture<C> is { cancel: C };

implement<C: ProcessCancellation> Future for ProcessFuture<C> {
    type Output = Int;
    fn poll(&mut self) -> Int { self.cancel.code() }
}

public fn drive<T, F: Future<Output = T>>(mut future: F) -> T {
    future.poll()
}

public fn bad_spawn() -> Int {
    let p = ProcessFuture { cancel: FakeCancel { tag: 1 } };
    drive<Int, ProcessFuture<FakeCancel>>(p)
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.shell_bad_premise"));
    bad_cg
        .collect_owned_unit_declarations(&[("core.shell_bad_premise", &bad_premise_src)])
        .expect("collect bad_premise");
    bad_cg
        .compile_owned_unit_items(&[("core.shell_bad_premise", &bad_premise_src)], ItemFailurePolicy::Strict)
        .expect_err("unsatisfied conditional premise FakeCancel: ProcessCancellation must fail closed");

    // Negative control 2: wrong explicit Output type `Bool` vs declared `Output = Int` must fail closed.
    let bad_output_src = source(
        r#"
module core.shell_bad_output;

public type Future is protocol {
    type Output;
    fn poll(&mut self) -> Self.Output;
};

public type ProcessCancellation is protocol {
    fn code(&self) -> Int;
};

public type JobCancellation is { tag: Int };

implement ProcessCancellation for JobCancellation {
    fn code(&self) -> Int { self.tag }
}

public type ProcessFuture<C> is { cancel: C };

implement<C: ProcessCancellation> Future for ProcessFuture<C> {
    type Output = Int;
    fn poll(&mut self) -> Int { self.cancel.code() }
}

public fn drive<T, F: Future<Output = T>>(mut future: F) -> T {
    future.poll()
}

public fn bad_spawn() -> Bool {
    let p = ProcessFuture { cancel: JobCancellation { tag: 1 } };
    drive<Bool, ProcessFuture<JobCancellation>>(p)
}
"#,
    );
    let mut bad_out_cg = VbcCodegen::with_config(CodegenConfig::new("core.shell_bad_output"));
    bad_out_cg
        .collect_owned_unit_declarations(&[("core.shell_bad_output", &bad_output_src)])
        .expect("collect bad_output");
    bad_out_cg
        .compile_owned_unit_items(&[("core.shell_bad_output", &bad_output_src)], ItemFailurePolicy::Strict)
        .expect_err("conflicting associated output Bool vs Int must fail closed");
}

#[test]
fn bootstrap_omitted_return_method_does_not_leak_foreign_pool_callable_signature() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::types::TypeRef;

    let pad_src = source(
        r#"
module core.pad;
public type PadA is { a: Int };
public type PadB is { b: Int };
public type PadC is { c: Int };
public type Marker is protocol {
    fn mark(&self) -> Int { 1 }
};
"#,
    );
    let coll_src = source(
        r#"
module core.collections.bucket;

mount core.pad.Marker;

public type Bucket<T> is { count: Int };

implement<T> Marker for Bucket<T> {}

implement<T> Bucket<T> {
    public fn new() -> Bucket<T> {
        Bucket { count: 0 }
    }
    public fn push(&mut self, value: T) {
        let _ = value;
        self.count = self.count + 1;
    }
}
"#,
    );

    // Pass 1: umbrella declaration interface (`core`) where Bucket gets one TypeId
    // and `Bucket.push` (omitted return type, non-empty body) has `semantic_return: None`.
    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let decl_iface = decl_cg
        .collect_owned_declaration_interface(&[
            ("core.pad", &pad_src),
            ("core.collections.bucket", &coll_src),
        ])
        .expect("declaration interface");
    let decl_bucket_id = decl_iface
        .types
        .iter()
        .find(|t| decl_iface.strings.get(t.name) == Some("Bucket"))
        .expect("decl Bucket")
        .id;

    // Pass 2: compile `core.collections` in an independent TypeId pool with extra
    // local padding types so `Bucket` gets a DIFFERENT numeric TypeId, and compiling
    // `Bucket.push`'s body populates `info.callable_signature` with that Pass-2 TypeId.
    let extra_pad = source(
        r#"
module core.collections.extra;
public type E1 is { x: Int };
public type E2 is { x: Int };
public type E3 is { x: Int };
public type E4 is { x: Int };
public type E5 is { x: Int };
"#,
    );
    let mut pass2_cg = VbcCodegen::with_config(CodegenConfig::new("core.collections"));
    pass2_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[
                ("core.collections.extra", &extra_pad),
                ("core.collections.bucket", &coll_src),
            ],
            &[&decl_iface],
            |name| Some(verum_common::Text::from(name)),
        )
        .expect("pass2 bootstrap");
    pass2_cg
        .collect_owned_unit_declarations(&[
            ("core.collections.extra", &extra_pad),
            ("core.collections.bucket", &coll_src),
        ])
        .expect("pass2 collect");
    pass2_cg
        .compile_owned_unit_items(
            &[
                ("core.collections.extra", &extra_pad),
                ("core.collections.bucket", &coll_src),
            ],
            ItemFailurePolicy::Strict,
        )
        .expect("pass2 compile");
    let pass2_mod = pass2_cg.finalize_module_from_state().expect("pass2 finalize");
    let pass2_bucket_id = pass2_mod
        .types
        .iter()
        .find(|t| pass2_mod.strings.get(t.name) == Some("Bucket"))
        .expect("pass2 Bucket")
        .id;
    assert_ne!(
        decl_bucket_id, pass2_bucket_id,
        "fixture must place Bucket at distinct TypeIds across declaration interface and Pass-2 module"
    );

    // Pass-2 export naturally carries `pass2_bucket_id` in `callable_signature`
    // after body compilation infers `Bucket.push`'s Unit return type.
    let seeded = pass2_cg.export_functions();
    let push_sig = seeded
        .get("core.collections.bucket.Bucket.push")
        .expect("Bucket.push export")
        .callable_signature
        .as_ref()
        .expect("Pass-2 Bucket.push must carry its Pass-2 callable_signature");
    assert!(
        matches!(
            push_sig,
            TypeRef::Function { params, .. }
                if matches!(
                    params.first(),
                    Some(TypeRef::Reference { inner, .. })
                        if matches!(inner.as_ref(), TypeRef::Instantiated { base, .. } if *base == pass2_bucket_id)
                )
        ),
        "expected Pass-2 callable_signature to carry pass2_bucket_id {pass2_bucket_id:?}, got {push_sig:?}"
    );

    // Positive control: consumer imports Bucket from `decl_iface` (omitted return type)
    // while `seeded` carries Pass-2's foreign-pool `callable_signature`. Calling
    // `b.push(42)` must bind against consumer's remapped `Bucket<Int>`, NOT `pass2_bucket_id`.
    let consumer_src = source(
        r#"
module core.consumer;
mount core.collections.bucket.Bucket;

public fn use_bucket() -> Int {
    let mut b: Bucket<Int> = Bucket.new();
    b.push(42);
    b.count
}
"#,
    );
    let mut consumer_cg = VbcCodegen::with_config(CodegenConfig::new("core.consumer"));
    consumer_cg.import_functions(&seeded);
    consumer_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.consumer", &consumer_src)],
            &[&decl_iface],
            |name| Some(verum_common::Text::from(name)),
        )
        .expect("consumer bootstrap");
    consumer_cg
        .collect_owned_unit_declarations(&[("core.consumer", &consumer_src)])
        .expect("consumer collect");
    consumer_cg
        .compile_owned_unit_items(&[("core.consumer", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("Bucket.push must not leak Pass-2 TypeId through stale callable_signature");

    // Negative control: mismatched element type (`Bool` pushed into `Bucket<Int>`)
    // must still fail closed via remapped `semantic_fn_params`.
    let bad_consumer_src = source(
        r#"
module core.consumer_bad;
mount core.collections.bucket.Bucket;

public fn use_bucket_bad() {
    let mut b: Bucket<Int> = Bucket.new();
    b.push(true);
}
"#,
    );
    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.consumer_bad"));
    bad_cg.import_functions(&seeded);
    bad_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.consumer_bad", &bad_consumer_src)],
            &[&decl_iface],
            |name| Some(verum_common::Text::from(name)),
        )
        .expect("bad consumer bootstrap");
    bad_cg
        .collect_owned_unit_declarations(&[("core.consumer_bad", &bad_consumer_src)])
        .expect("bad consumer collect");
    bad_cg
        .compile_owned_unit_items(&[("core.consumer_bad", &bad_consumer_src)], ItemFailurePolicy::Strict)
        .expect_err("pushing Bool into Bucket<Int> must still fail closed");
}

#[test]
fn imported_transparent_newtype_constructor_replaces_sanitized_sentinel() {
    use verum_vbc::codegen::{FunctionInfo, ItemFailurePolicy};
    use verum_vbc::module::FunctionId;

    let provider_src = source(
        r#"
module core.sys.common;
public type FileDesc is (Int32);
implement FileDesc {
    public fn from_raw(raw: Int32) -> FileDesc { FileDesc(raw) }
    public fn as_raw(&self) -> Int32 { self.0 }
}
"#,
    );
    let consumer_src = source(
        r#"
module core.consumer;
mount core.sys.common.FileDesc;
public fn wrap(fd: Int32) -> FileDesc {
    FileDesc(fd)
}
"#,
    );
    let bad_consumer_src = source(
        r#"
module core.consumer_bad;
mount core.sys.common.FileDesc;
public fn wrap_bad() -> FileDesc {
    FileDesc(1_i32, 2_i32)
}
"#,
    );

    let mut decl_cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    let decl_iface = decl_cg
        .collect_owned_declaration_interface(&[
            ("core.sys.common", &provider_src),
            ("core.consumer", &consumer_src),
            ("core.consumer_bad", &bad_consumer_src),
        ])
        .expect("declaration interface");
    let mut source_exports = verum_vbc::codegen::SourceExports::default();
    decl_cg.publish_source_exports(&mut source_exports);
    let source_exports = std::sync::Arc::new(source_exports);

    let mut provider_cg = VbcCodegen::with_config(CodegenConfig::new("core.sys"));
    provider_cg.set_source_exports(source_exports.clone());
    provider_cg
        .collect_owned_unit_declarations(&[("core.sys.common", &provider_src)])
        .expect("provider collect");
    provider_cg
        .compile_owned_unit_items(&[("core.sys.common", &provider_src)], ItemFailurePolicy::Strict)
        .expect("provider compile");
    let provider_mod = provider_cg
        .finalize_module_from_state()
        .expect("provider finalize");

    // Seed a stripped synthetic nominal constructor sentinel (the exact
    // shape that previously blocked consumer-local constructor registration).
    let mut poisoned = std::collections::HashMap::new();
    let sentinel = FunctionInfo {
        id: FunctionId(u32::MAX / 2),
        param_count: 1,
        has_source_body: false,
        variant_tag: None,
        return_type: None,
        callable_signature: None,
        is_transparent_wrapper: true,
        ..Default::default()
    };
    poisoned.insert("core.sys.common.FileDesc".to_owned(), sentinel.clone());
    poisoned.insert("FileDesc".to_owned(), sentinel);

    let mut consumer_cg = VbcCodegen::with_config(CodegenConfig::new("core.consumer"));
    consumer_cg.set_source_exports(source_exports.clone());
    consumer_cg.import_functions(&poisoned);
    consumer_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.consumer", &consumer_src)],
            &[&provider_mod, &decl_iface],
            |_| None,
        )
        .expect("consumer bootstrap");
    consumer_cg
        .collect_owned_unit_declarations(&[("core.consumer", &consumer_src)])
        .expect("consumer collect");
    consumer_cg
        .compile_owned_unit_items(&[("core.consumer", &consumer_src)], ItemFailurePolicy::Strict)
        .expect("imported FileDesc(fd) constructor must replace stripped sentinel and compile");

    let mut bad_cg = VbcCodegen::with_config(CodegenConfig::new("core.consumer_bad"));
    bad_cg.set_source_exports(source_exports);
    bad_cg.import_functions(&poisoned);
    bad_cg
        .import_owned_bootstrap_nominal_dependencies_with_resolver(
            &[("core.consumer_bad", &bad_consumer_src)],
            &[&provider_mod, &decl_iface],
            |_| None,
        )
        .expect("bad consumer bootstrap");
    bad_cg
        .collect_owned_unit_declarations(&[("core.consumer_bad", &bad_consumer_src)])
        .expect("bad consumer collect");
    bad_cg
        .compile_owned_unit_items(&[("core.consumer_bad", &bad_consumer_src)], ItemFailurePolicy::Strict)
        .expect_err("wrong-arity FileDesc(1_i32, 2_i32) must fail closed");
}

#[test]
fn repeated_nominal_candidates_keep_the_first_exact_tie_and_refresh_the_winner() {
    let make = |field: &str| {
        producer(
            "alpha.catalog",
            &format!("module alpha.catalog; public type Token is {{ public {field}: Int }};"),
        )
    };
    let first = make("one");
    let second = make("two");
    let mut stale = make("missing");
    let id = named_id(&stale, "Token");
    stale
        .types
        .iter_mut()
        .find(|ty| ty.id == id)
        .unwrap()
        .drop_fn = Some(7812);
    let mut umbrella = make("copy");
    umbrella.name = "alpha".to_owned();
    let mut unrelated = make("foreign");
    unrelated.name = "alpha.catalogue".to_owned();

    let select = |available: &[&VbcModule]| {
        let image = import(
            "module consumer; mount alpha.catalog.Token; fn accept(x: Token) -> Int { 1 }",
            available,
        );
        let accept = image
            .get_function(image.find_function_by_name("consumer.accept").unwrap())
            .unwrap();
        let ty = accept.semantic_parameter_types().unwrap()[0]
            .as_ref()
            .unwrap();
        let owner = image.get_type(ty.base_type_id().unwrap()).unwrap();
        assert_eq!(
            image.get_string(owner.origin_module.unwrap()),
            Some("alpha.catalog")
        );
        image.get_string(owner.fields[0].name).unwrap().to_owned()
    };
    assert_eq!(select(&[&first, &second]), "one");
    assert_eq!(select(&[&second, &first]), "two");
    assert_eq!(
        select(&[&stale, &umbrella, &first, &second, &unrelated]),
        "one"
    );
    assert_eq!(
        select(&[&second, &umbrella, &unrelated, &first, &stale]),
        "two"
    );
    assert_eq!(select(&[&unrelated, &umbrella]), "copy");
    assert_eq!(select(&[&stale, &first, &stale]), "one");
}
