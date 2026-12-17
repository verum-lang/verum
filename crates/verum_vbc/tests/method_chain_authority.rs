#![cfg(feature = "codegen")]

use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_vbc::bytecode::decode_instruction;
use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::module::{FunctionDescriptor, VbcModule};
use verum_vbc::types::{CbgrTier, Mutability, TypeId, TypeParamId, TypeRef};

#[path = "fixtures/canonical_deref.rs"]
mod canonical_deref;

const ENV: &str = r#"
module chain;
mount core.base.protocols.Deref;
type Guard<T> is { value: T };
implement<T> Deref for Guard<T> { type Target = T; fn deref(&self) -> &T { &self.value } }
type Source<T> is { value: T };
type Items<T> is { value: T };
type Mapped<I, F> is { iter: I, f: F };
implement<T> Source<T> { fn iter(&self) -> Items<T> { Items { value: self.value } } }
implement<T> Items<T> { fn map<F: fn(T) -> T>(self, f: F) -> Mapped<Self, F> { Mapped { iter: self, f: f } } }
type FromSequence<S> is protocol { fn from_iter(iter: S) -> Self; };
implement<F: fn(Int) -> Int> FromSequence<Mapped<Items<Int>, F>> for Int {
    fn from_iter(iter: Mapped<Items<Int>, F>) -> Self { (iter.f)(iter.iter.value) }
}
implement<I, F> Mapped<I, F> {
    fn collect<C: FromSequence<Mapped<I, F>>>(self) -> C { C.from_iter(self) }
}
"#;

fn compile(source: &str) -> (VbcCodegen, VbcModule) {
    compile_checked(source).expect("compile")
}

fn compile_checked(source: &str) -> Result<(VbcCodegen, VbcModule), verum_vbc::codegen::CodegenError> {
    let ast = Parser::new(source).parse_module().expect("parse");
    let protocols = canonical_deref::declarations();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("chain"));
    codegen.collect_unit_declarations(&[&protocols, &ast])?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&[&protocols, &ast], ItemFailurePolicy::Strict)?;
    let module = codegen.finalize_module_from_state()?;
    Ok((codegen, module))
}

#[test]
fn an_unconstrained_callback_cannot_invent_the_chains_missing_witness() {
    let source = format!("{}\nfn probe(g: Source<Int>) -> Int {{g.iter().map(|x| x).collect<Int>()}}",
        ENV.replace("F: fn(T) -> T", "F"));
    let error = match compile_checked(&source) {
        Ok(_) => panic!("the callback parameter has no declared type"),
        Err(error) => error,
    };
    assert!(matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::UnsupportedExpr(message)
        if message == "owned closure parameter requires a complete declaration and binding inventory"),
        "{error}");
}

#[test]
fn unbound_static_member_cannot_receive_the_owned_receiver() {
    let source = ENV.replace("C: FromSequence<Mapped<I, F>>", "C");
    let error = match compile_checked(&source) {
        Ok(_) => panic!("the result type has no from_iter bound"),
        Err(error) => error,
    };
    assert!(
        matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::UnsupportedExpr(message)
        if message == "owned parameter requires a complete declaration and binding inventory"),
        "{error}"
    );
    let span = error.span.unwrap();
    assert_eq!(
        &source[span.start as usize..span.end as usize],
        "C.from_iter(self)"
    );
}

#[test]
fn a_bound_collection_executes_the_callback_after_serialization() {
    let (_, module) = compile(&format!(
        "{ENV}\n{}",
        r#"
fn run() -> Int {
    let g: Source<Int> = Source { value: 70 };
    g.iter().map(|x| x + 3).collect<Int>()
}
"#
    ));
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [module, wire] {
        let entry = module.find_function_by_name("chain.run").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

fn function<'a>(module: &'a VbcModule, name: &str) -> &'a FunctionDescriptor {
    module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n == name || n.ends_with(&format!(".{name}")))
        })
        .expect(name)
}

fn type_id(module: &VbcModule, name: &str) -> TypeId {
    module
        .types
        .iter()
        .find(|t| {
            module
                .get_string(t.name)
                .is_some_and(|n| n == name || n.ends_with(&format!(".{name}")))
        })
        .expect(name)
        .id
}

fn calls(module: &VbcModule, name: &str) -> List<(Text, List<TypeRef>)> {
    let f = function(module, name);
    let mut pc = f.bytecode_offset as usize;
    let end = pc + f.bytecode_length as usize;
    let mut result = List::new();
    while pc < end {
        let (name, args): (&str, List<TypeRef>) =
            match decode_instruction(&module.bytecode, &mut pc).expect("decode") {
                Instruction::CallG {
                    func_id, type_args, ..
                } => (
                    module
                        .get_string(module.functions[func_id as usize].name)
                        .unwrap(),
                    type_args.into_iter().collect(),
                ),
                Instruction::Call { func_id, .. } => (
                    module
                        .get_string(module.functions[func_id as usize].name)
                        .unwrap(),
                    List::new(),
                ),
                Instruction::CallM { method_id, .. } => (
                    module
                        .get_string(verum_vbc::types::StringId(method_id))
                        .unwrap(),
                    List::new(),
                ),
                _ => continue,
            };
        result.push((Text::from(name), args));
    }
    result
}

#[test]
fn implicit_deref_chain_preserves_the_same_method_owners_as_explicit_deref() {
    let (_, module) = compile(&format!(
        "{ENV}\n{}",
        r#"
fn direct(g: Source<Int>) -> Int { g.iter().map(|x| x).collect<Int>() }
fn implicit(g: Guard<Source<Int>>) -> Int { g.iter().map(|x| x).collect<Int>() }
fn explicit(g: Guard<Source<Int>>) -> Int { (*g).iter().map(|x| x).collect<Int>() }
"#
    ));
    let implicit = calls(&module, "implicit");
    let explicit = calls(&module, "explicit");
    assert_eq!(implicit, explicit);
    assert!(
        implicit.iter().any(|(name, _)| name.ends_with("Items.map")),
        "{implicit:?}"
    );
    let direct = calls(&module, "direct");
    assert_eq!(
        implicit
            .iter()
            .filter(|(name, _)| !name.ends_with("Guard.deref"))
            .cloned()
            .collect::<List<_>>(),
        direct
    );
}

#[test]
fn chain_receiver_instantiation_reaches_the_following_method_witness() {
    let (_, module) = compile(&format!(
        "{ENV}\nfn probe(g: Guard<Source<Int>>) -> Int {{ g.iter().map(|x| x).collect<Int>() }}"
    ));
    let calls = calls(&module, "probe");
    let args = &calls
        .iter()
        .find(|(name, _)| name.ends_with("Mapped.collect"))
        .expect("collect")
        .1;
    assert_eq!(
        args.first(),
        Some(&TypeRef::Instantiated {
            base: type_id(&module, "Items"),
            args: vec![TypeRef::Concrete(TypeId::INT)]
        }),
        "{calls:?}"
    );
}

#[test]
fn nested_self_registration_keeps_the_owners_generic_arguments() {
    let (codegen, _) = compile(ENV);
    let functions = codegen.export_functions();
    let info = functions.get("Items.map").expect("map");
    assert_eq!(
        info.return_type_name.as_deref(),
        Some("Mapped<Items<T>, F>")
    );
}

#[test]
fn nested_self_descriptor_keeps_the_same_owner_and_parameter_identity() {
    let (_, module) = compile(ENV);
    let map = function(&module, "Items.map");
    let owner = TypeRef::Instantiated {
        base: type_id(&module, "Items"),
        args: vec![TypeRef::Generic(TypeParamId(0))],
    };
    assert_eq!(map.params[0].type_ref, owner);
    assert_eq!(
        map.return_type,
        TypeRef::Instantiated {
            base: type_id(&module, "Mapped"),
            args: vec![owner, TypeRef::Generic(TypeParamId(1))]
        }
    );
}

#[test]
fn self_receiver_descriptors_preserve_reference_tiers_and_generic_owner() {
    let (_, module) = compile(
        r#"
type Owner<T> is { value: T };
implement<T> Owner<T> {
    fn borrowed(&self) -> Int { 1 }
    fn checked_ref(&checked self) -> Int { 1 }
    fn unsafe_ref(&unsafe self) -> Int { 1 }
    fn mutable(&mut self) -> Int { 1 }
    fn identity(self) -> Self { self }
}
"#,
    );
    let owner = TypeRef::Instantiated {
        base: type_id(&module, "Owner"),
        args: vec![TypeRef::Generic(TypeParamId(0))],
    };
    for (name, tier, mutability) in [
        ("borrowed", CbgrTier::Tier0, Mutability::Immutable),
        ("checked_ref", CbgrTier::Tier1, Mutability::Immutable),
        ("unsafe_ref", CbgrTier::Tier2, Mutability::Immutable),
        ("mutable", CbgrTier::Tier0, Mutability::Mutable),
    ] {
        assert_eq!(
            function(&module, &format!("Owner.{name}")).params[0].type_ref,
            TypeRef::Reference {
                inner: Box::new(owner.clone()),
                tier,
                mutability
            },
            "{name}"
        );
    }
    assert_eq!(function(&module, "Owner.identity").return_type, owner);
}

#[test]
fn wrapper_own_method_wins_over_deref_target_in_chains() {
    let (_, module) = compile(&format!(
        "{ENV}\n{}",
        r#"
type OwnItems is { value: Int };
implement OwnItems { fn map(self) -> Int { self.value } }
implement<T> Guard<T> { fn iter(&self) -> OwnItems { OwnItems { value: 9 } } }
fn probe(g: Guard<Source<Int>>) -> Int { g.iter().map() }
"#
    ));
    let calls = calls(&module, "probe");
    assert!(
        calls.iter().any(|(name, _)| name.ends_with("Guard.iter")),
        "{calls:?}"
    );
    assert!(
        calls.iter().any(|(name, _)| name.ends_with("OwnItems.map")),
        "{calls:?}"
    );
    assert!(
        !calls
            .iter()
            .any(|(name, _)| name.ends_with(".deref") || name.ends_with("Source.iter")),
        "{calls:?}"
    );
}

#[test]
fn materialized_protocol_default_carries_instantiated_self_through_archive() {
    let (codegen, module) = compile(
        r#"
type Mapped<I, F> is { iter: I, f: F };
type Transform is protocol {
    fn map<F>(self, f: F) -> Mapped<Self, F> { Mapped { iter: self, f: f } }
};
type Items<T> is { value: T };
implement<T> Transform for Items<T> { }
"#,
    );
    let map = function(&module, "Items.map");
    let owner = TypeRef::Instantiated {
        base: type_id(&module, "Items"),
        args: vec![TypeRef::Generic(TypeParamId(0))],
    };
    assert_eq!(map.params[0].type_ref, owner);
    assert_eq!(
        map.return_type,
        TypeRef::Instantiated {
            base: type_id(&module, "Mapped"),
            args: vec![owner, TypeRef::Generic(TypeParamId(1))]
        }
    );
    assert_eq!(
        codegen.export_functions()["Items.map"]
            .return_type_name
            .as_deref(),
        Some("Mapped<Items<T>, F>")
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("serialize");
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes).expect("deserialize");
    assert_eq!(
        function(&decoded, "Items.map").params[0].type_ref,
        map.params[0].type_ref
    );
    assert_eq!(function(&decoded, "Items.map").return_type, map.return_type);
}

#[test]
fn generic_self_body_is_forwarded_as_the_declared_owner_instantiation() {
    let (_, module) = compile(
        r#"
fn consume<I>(value: I) -> Int { 1 }
type Owner<T> is { value: T };
implement<T> Owner<T> { fn forward(self) -> Int { consume(self) } }
"#,
    );
    let calls = calls(&module, "Owner.forward");
    let args = &calls
        .iter()
        .find(|(name, _)| name.ends_with("consume"))
        .expect("consume")
        .1;
    assert_eq!(
        args.first(),
        Some(&TypeRef::Instantiated {
            base: type_id(&module, "Owner"),
            args: vec![TypeRef::Generic(TypeParamId(0))]
        }),
        "{calls:?}"
    );
}

#[test]
fn self_in_nested_return_uses_impl_scope_when_method_parameter_shadows_it() {
    let (_, module) = compile(
        r#"
type Pair<A, B> is { left: A, right: B };
type Owner<T> is { value: T };
implement<T> Owner<T> {
    fn pair<T>(self, other: T) -> Pair<Self, T> { Pair { left: self, right: other } }
}
"#,
    );
    let pair = function(&module, "Owner.pair");
    let owner = TypeRef::Instantiated {
        base: type_id(&module, "Owner"),
        args: vec![TypeRef::Generic(TypeParamId(0))],
    };
    assert_eq!(pair.params[0].type_ref, owner);
    assert_eq!(
        pair.return_type,
        TypeRef::Instantiated {
            base: type_id(&module, "Pair"),
            args: vec![owner, TypeRef::Generic(TypeParamId(0x8000))]
        }
    );
}

#[test]
fn explicit_constructor_instantiation_survives_a_method_chain() {
    let (_, module) = compile(
        r#"
type Factory<T> is { value: T };
implement<T> Factory<T> {
    fn new(value: T) -> Self { Self { value } }
    fn copy(self) -> Self { self }
    fn read(self) -> T { self.value }
}
fn probe() -> Int { Factory<Int>.new(7).copy().read() }
"#,
    );
    let calls = calls(&module, "probe");
    let args = &calls
        .iter()
        .find(|(name, _)| name.ends_with("Factory.read"))
        .expect("read")
        .1;
    assert_eq!(
        args.first(),
        Some(&TypeRef::Concrete(TypeId::INT)),
        "{calls:?}"
    );
}
