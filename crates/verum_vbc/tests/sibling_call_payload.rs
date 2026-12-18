//! Inferred call results carry the callee's nominal parameters across source scopes.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

const PROVIDER: &str = r#"
module sample.page;
public type Receipt<T, E> is Accepted(T) | Refused(E);
public type Header is { size: Int };
public type Fault is Missing | Invalid(Int);
public fn read(n: Int) -> Receipt<Header, Fault> {
    if n < 0 { return Receipt.Refused(Fault.Invalid(n)); }
    Receipt.Accepted(Header { size: n })
}
"#;

const CONSUMER: &str = r#"
module sample.check;
mount sample.page.{Receipt, read};
type Fault is Invalid(Int) | Missing;
fn check(n: Int) -> Int {
    let value = read(n);
    match value {
        Receipt.Accepted(h) => h.size,
        Receipt.Refused(e) => match e { Missing => 0, Invalid(i) => i },
    }
}
fn probe() -> Int { check(19) - check(-7) }
"#;

#[test]
fn sibling_result_uses_callee_declarations_for_generic_payloads() {
    let provider = Parser::new(PROVIDER).parse_module().unwrap();
    let consumer = Parser::new(CONSUMER).parse_module().unwrap();
    let files = [&consumer, &provider];
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("sample"));
    codegen.collect_unit_declarations(&files).unwrap();
    codegen
        .compile_unit_items(&files, ItemFailurePolicy::Strict)
        .unwrap();
    let module = codegen.finalize_module().unwrap();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    for module in [module, decoded] {
        let module = Arc::new(module);
        let probe = module
            .functions
            .iter()
            .find(|f| {
                module
                    .strings
                    .get(f.name)
                    .is_some_and(|name| name == "sample.check.probe")
            })
            .unwrap();
        let result = Interpreter::new(module.clone())
            .execute_function(probe.id)
            .unwrap();
        assert!(result.is_int());
        assert_eq!(result.as_i64(), 26);
    }
}

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

#[derive(Clone, Copy)]
enum CursorWitness {
    Library,
    Foreign,
    RenamedForeign,
    Both,
}

// The partial image supplies its prelude imports explicitly. Keep the library
// bodies, including cursor and collection destruction, for the execution check.
fn iterator_units(witness: CursorWitness, result: &str) -> verum_common::List<verum_ast::Module> {
    use selected_stdlib::{nominal_declaration, source_unit};
    use verum_ast::{FileId, ItemKind};
    let parse = |id, source: &str| {
        verum_fast_parser::FastParser::new()
            .parse_module_str(source, FileId::new(id))
            .unwrap()
    };
    let mut units = verum_common::List::new();
    units.extend([
        source_unit("base/ops.vr", "Never ControlFlow Try FromResidual", 0),
        source_unit("base/protocols.vr", "From From@T.from Default Drop", 1),
        nominal_declaration("base/maybe.vr", "Maybe", 2),
        source_unit(
            "intrinsics/memory.vr",
            "list_storage_read list_storage_resize",
            3,
        ),
    ]);
    if result == "sample.types" {
        units.push(parse(
            5,
            "module sample.types; public type Result<T, E> is Ok(T) | Err(E);",
        ));
    } else {
        units.push(source_unit(
            "base/result.vr",
            concat!(
                "Result Try@Result<T,E>.branch Try@Result<T,E>.from_output ",
                "FromResidual@Result<T,E>.from_residual ",
                "mount:From mount:Default mount:Try mount:FromResidual mount:ControlFlow ",
                "mount:Continue mount:Break mount:Never mount:Maybe"
            ),
            4,
        ));
    }
    let owner = match witness {
        CursorWitness::Library | CursorWitness::Both => "core.base.iterator",
        CursorWitness::Foreign | CursorWitness::RenamedForeign => "sample.counterfeit",
    };
    let renamed = matches!(witness, CursorWitness::RenamedForeign);
    let header = if renamed {
        "public type Transfer is protocol {
            type Item;
            type IntoIter: Iterator<Item = Self.Item>;
            fn into_iter(self) -> Self.IntoIter;
        };"
    } else {
        ""
    };
    let mut iterator = parse(
        6,
        &format!("module {owner}; mount core.base.maybe.Maybe; {header}"),
    );
    let import = if renamed {
        "Transfer as IntoIterator"
    } else {
        "IntoIterator"
    };
    let rival = if matches!(witness, CursorWitness::Both) {
        units.push(parse(
            10,
            "module sample.counterfeit;
            public type IntoIterator is protocol {
                type Item;
                type IntoIter;
                fn into_iter(self) -> Self.IntoIter;
            };",
        ));
        "mount sample.counterfeit.IntoIterator as Rival;"
    } else {
        ""
    };
    let mut list = parse(
        7,
        &format!(
            "module core.collections.list;
        mount {owner}.{{{import}, Iterator}};
        {rival}
        mount core.base.maybe.Maybe;
        mount core.intrinsics.memory.{{list_storage_read, list_storage_resize}};
        mount core.base.protocols.Drop;"
        ),
    );
    for (unit, selected) in [
        (
            &mut iterator,
            source_unit(
                "base/iterator.vr",
                if renamed {
                    "Iterator Iterator#next"
                } else {
                    "Iterator Iterator#next IntoIterator"
                },
                5,
            ),
        ),
        (
            &mut list,
            source_unit(
                "collections/list.vr",
                concat!(
                    "List IntoList IntoIterator@List<T>.into_iter Iterator@IntoList<T>.next ",
                    "Drop@IntoList<T>.drop Drop@List<T>.drop List<T>.clear List<T>.truncate List<T>.free_buffer"
                ),
                6,
            ),
        ),
    ] {
        unit.items.extend(
            selected
                .items
                .into_iter()
                .filter(|item| !matches!(item.kind, ItemKind::Module(_) | ItemKind::Mount(_))),
        );
    }
    if matches!(witness, CursorWitness::Both) {
        let competing = parse(
            11,
            "implement<T> Rival for List<T> {
            type Item = T;
            type IntoIter = IntoList<T>;
            fn into_iter(self) -> IntoList<T> { panic(\"foreign conversion selected\") }
        }",
        );
        list.items.extend(competing.items);
    }
    let provider = parse(
        8,
        &"module sample.provider; mount sample.types.Result; mount core.collections.list.List;
         public type Addr is V4(Int) | V6(Int);
         public type Other is V6(Int) | V4(Int);
         public fn addresses(n: Int) -> Result<core.collections.list.List<sample.provider.Addr>, Int> {
             if n < 0 { return Result.Err(n); }
             let rows: List<Addr> = [Addr.V4(n), Addr.V6(45), Addr.V4(9)];
             Result.Ok(rows)
         }"
        .replace("sample.types", result),
    );
    let consumer = parse(
        9,
        &"module sample.consumer; mount sample.types.Result; mount sample.provider.addresses;
         fn total(n: Int) -> Result<Int, Int> {
             let result = addresses(n)?;
             let mut total = 0;
             for address in result { if let V4(value) = address { total = total + value; } }
             Result.Ok(total)
         }
         fn probe() -> Int {
             assert(total(-5) is Result.Err(-5));
             assert(total(0) is Result.Ok(9));
             assert(total(87) is Result.Ok(96));
             7
         }"
        .replace("sample.types", result),
    );
    units.extend([iterator, list, provider, consumer]);
    units
}

fn check_iterator_consumer(units: &[verum_ast::Module]) -> verum_types::TypeChecker {
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
    let mut registry = ModuleRegistry::new();
    for unit in units {
        let verum_ast::ItemKind::Module(header) =
            &unit.items[unit.file_header_index().unwrap()].kind
        else {
            unreachable!()
        };
        let path = ModulePath::from_str(header.name.as_str());
        let id = registry.allocate_id();
        let mut info = ModuleInfo::new(
            id,
            path.clone(),
            unit.clone(),
            unit.file_id,
            verum_common::Text::new(),
        );
        info.exports = extract_exports_from_module(unit, id, &path).unwrap();
        registry.register(info);
    }
    let mut checker = verum_types::TypeChecker::new();
    checker.set_current_cog("sample");
    checker.set_current_module_path("sample.consumer");
    checker.set_module_registry_direct(registry);
    checker.register_primitives();
    checker.register_builtins();
    let client = units.last().unwrap();
    let mut errors = verum_common::List::new();
    let prep = checker.with_prepared_module(client, |checker| {
        errors.extend(checker.check_prepared_module_bodies(client));
    });
    errors.extend(prep);
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{errors:?}");
    checker
}

fn lower_iterator(
    units: &[verum_ast::Module],
) -> verum_vbc::codegen::CodegenResult<verum_vbc::VbcModule> {
    let files: verum_common::List<_> = units.iter().collect();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("sample"));
    codegen.initialize();
    codegen.collect_unit_declarations(&files)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&files, ItemFailurePolicy::Strict)?;
    codegen.finalize_module()
}

#[test]
fn iterator_binds_the_declared_element_of_a_qualified_call_result() {
    for witness in [CursorWitness::Library, CursorWitness::Both] {
        let units = iterator_units(witness, "core.base.result");
        let checker = check_iterator_consumer(&units);
        let errors = checker.diagnostic_sources();
        assert!(errors.is_empty(), "{errors:?}");
        let module = lower_iterator(&units).unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
        for image in [module, decoded] {
            let id = image
                .find_function_by_name("sample.consumer.probe")
                .unwrap();
            let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(7));
        }
    }
}

#[test]
fn foreign_into_iterator_cannot_authorize_owned_collection_iteration() {
    for witness in [CursorWitness::Foreign, CursorWitness::RenamedForeign] {
        let units = iterator_units(witness, "core.base.result");
        let checker = check_iterator_consumer(&units);
        let errors = checker.diagnostic_sources();
        let [verum_types::TypeError::OtherWithCodeSpanned { code, msg, span }] = errors.as_slice()
        else {
            panic!("{errors:?}")
        };
        assert_eq!(code, "E405");
        assert!(msg.contains("no proven iteration protocol"), "{msg}");
        let error = lower_iterator(&units).unwrap_err();
        assert!(
            matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(msg)
            if msg.contains("no proven IntoIterator conversion")),
            "{error:?}"
        );
        assert_eq!(error.span, Some(*span));
    }
}

#[test]
fn a_refined_success_needs_an_independent_residual_witness() {
    use verum_ast::{FileId, ItemKind, decl::ImplKind};
    let mut units = iterator_units(CursorWitness::Library, "core.base.result");
    let parse = |source: &str| verum_fast_parser::FastParser::new()
        .parse_module_str(source, FileId::new(10)).unwrap();
    *units.last_mut().unwrap() = parse(r#"
        module sample.consumer;
        mount core.base.result.Result;
        mount sample.provider.addresses;
        fn count(n: Int) -> Result<Int { >= 0 }, Int> {
            let rows = addresses(n)?;
            Result.Ok(7)
        }
        fn probe() -> Int {
            if count(-5) is Result.Err(-5) && count(1) is Result.Ok(7) { 73 } else { 0 }
        }
    "#);
    let module = lower_iterator(&units).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, decoded] {
        let entry = image.find_function_by_name("sample.consumer.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
    let mut removed = 0;
    for unit in &mut units {
        unit.items.retain(|item| {
            let ItemKind::Impl(decl) = &item.kind else { return true };
            let ImplKind::Protocol { protocol, .. } = &decl.kind else { return true };
            if protocol.to_string() != "FromResidual" { return true; }
            removed += 1;
            false
        });
    }
    assert_eq!(removed, 2);
    let error = lower_iterator(&units).unwrap_err();
    assert!(error.to_string().contains("no declared FromResidual"), "{error:?}");
}

#[test]
fn identical_result_errors_still_require_the_selected_residual_implementation() {
    use verum_ast::{ItemKind, decl::ImplKind, pretty::format_type, ty::GenericArg};

    for keep_maybe in [false, true] {
        let mut units = iterator_units(CursorWitness::Library, "core.base.result");
        let mut removed = 0;
        for unit in &mut units {
            unit.items.retain(|item| {
                let ItemKind::Impl(decl) = &item.kind else { return true };
                let ImplKind::Protocol { protocol, protocol_args, .. } = &decl.kind else {
                    return true;
                };
                if protocol.to_string() != "FromResidual" {
                    return true;
                }
                let [GenericArg::Type(residual)] = protocol_args.as_slice() else {
                    panic!("unexpected FromResidual implementation");
                };
                if keep_maybe && format_type(residual).starts_with("Maybe<") {
                    return true;
                }
                removed += 1;
                false
            });
        }
        assert_eq!(removed, if keep_maybe { 1 } else { 2 });
        let checker = check_iterator_consumer(&units);
        let errors = checker.diagnostic_sources();
        let Some(verum_types::TypeError::OtherWithCodeSpanned { code, msg, span }) =
            errors.first()
        else {
            panic!("{errors:?}");
        };
        assert_eq!(code, "E405");
        assert!(msg.contains("core.base.ops.FromResidual"), "{msg}");
        let error = lower_iterator(&units).err().expect("same error cannot invent FromResidual");
        assert!(
            matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(msg)
                if msg.contains("no declared FromResidual")),
            "{error:?}"
        );
        assert_eq!(error.span, Some(*span));
    }
}


#[test]
fn same_named_result_does_not_supply_a_try_carrier() {
    let units = iterator_units(CursorWitness::Library, "sample.types");
    let checker = check_iterator_consumer(&units);
    let errors = checker.diagnostic_sources();
    let Some(verum_types::TypeError::NotResultOrMaybe { ty, span: operand }) = errors.first()
    else {
        panic!("{errors:?}")
    };
    assert!(ty.contains("sample.types.Result"), "{ty}");
    let error = lower_iterator(&units).unwrap_err();
    assert!(
        matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(msg)
            if msg.contains("no declared Try carrier")),
        "{error:?}"
    );
    let span = error.span.unwrap();
    assert_eq!(span.file_id, operand.file_id);
    assert_eq!(span.start, operand.start);
    assert_eq!(span.end, operand.end + 1);
    assert_eq!(span.end - span.start, "addresses(n)?".len() as u32);
}

// Nominal-only bootstrap images have no cursor declaration. A foreign
// protocol whose sole operation is a marker cannot change that decision.
#[test]
fn unrelated_protocol_spelling_does_not_change_storage_only_iteration() {
    let protocol = Parser::new(
        "module sample.other; public type IntoIterator is protocol {
            fn marker(&self) -> Int;
        };",
    )
    .parse_module()
    .unwrap();
    let collection = Parser::new(
        "module core.collections.list; mount sample.other.IntoIterator;
         public type List<T> is { len: Int, cap: Int, ptr: &unsafe T };
         implement<T> IntoIterator for List<T> {
             fn marker(&self) -> Int { 42 }
         }",
    )
    .parse_module()
    .unwrap();
    let consumer = Parser::new(
        "module sample.consumer; mount core.collections.list.List;
         fn count(rows: List<Int>) -> Int {
            let mut sum = 0;
            for row in rows { sum += row; }
            sum
         }",
    )
    .parse_module()
    .unwrap();
    lower_iterator(&[protocol, collection, consumer]).unwrap();
}

#[test]
fn a_returned_iterator_keeps_its_borrowed_item_across_sibling_scopes() {
    let sources = [
        r#"module core.base.iterator; public type Maybe<T> is None | Some(T);
public type Iterator is protocol { type Item; fn next(&mut self) -> Maybe<Self.Item>; }
public type IntoIterator is protocol { type Item; }"#,
        r#"module core.unit.values;
mount core.base.iterator.{Iterator,IntoIterator,Maybe};
public type Stage is Cancel | Save(Int);
public type Decoy is Save(Int) | Cancel;
public type Cursor<T> is { current: T, done: Bool };
implement<T> Iterator for Cursor<T> {
    type Item = &T;
    fn next(&mut self) -> Maybe<&T> {
        if self.done { return Maybe.None; }
        self.done = true; Maybe.Some(&self.current)
    }
}
implement<T> IntoIterator for Cursor<T> { type Item = &T; }
public type Container<A,B> is { selected: A, unrelated: B };
implement<A,B> Container<A,B> { public fn iter(&self) -> Cursor<A> { Cursor { current: self.selected, done: false } } }"#,
        r#"module core.unit.consumer; mount core.unit.values.{Stage,Decoy,Container};
public fn run(rows: Container<Stage, Decoy>) -> Int {
    for stage in rows.iter() {
        match stage { Save(x) => return *x, Cancel => return 3 }
    }
    0
}
public fn probe() -> Int { assert_eq(run(Container { selected: Stage.Save(41), unrelated: Decoy.Cancel }),41); assert_eq(run(Container{selected:Stage.Cancel,unrelated: Decoy.Save(98)}),3); 1 }"#,
    ];
    let modules: Vec<_> = sources.iter().map(|source| Parser::new(source).parse_module().unwrap()).collect();
    let files: Vec<_> = modules.iter().collect();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.unit"));
    cg.collect_unit_declarations(&files).unwrap();
    cg.resolve_pending_imports();
    cg.compile_unit_items(&files, ItemFailurePolicy::Strict).unwrap();
    let module = cg.finalize_module().unwrap();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    for module in [module, verum_vbc::deserialize::deserialize_module(&wire).unwrap()] {
        let entry = module.find_function_by_name("core.unit.consumer.probe").unwrap();
        assert_eq!(Interpreter::new(Arc::new(module)).execute_function(entry).unwrap().as_i64(), 1);
    }
}

#[test]
fn lexical_wildcards_preserve_reexported_nominal_witnesses_without_selecting_a_sibling() {
    use verum_vbc::types::TypeRef;

    let source = [
        "module sample.storage; public type Parcel<A, B> is { first: A, second: B };
         type Secret is { value: Int }; public(crate) type Local is { value: Int };",
        "module sample.other; public type Parcel<T> is { other: T };",
        "module sample.facade; public mount sample.storage.*;",
        "module sample.consumer; mount sample.facade.*; mount sample.storage.*;\n\
         fn forward<T>(item: Parcel<Int, T>) -> Parcel<Int, T> { item }
         fn restricted(item: Local) -> Int { 1 }",
    ];
    let files: Vec<_> = source.iter().map(|s| Parser::new(s).parse_module().unwrap()).collect();
    for reverse in [false, true] {
        let mut files: Vec<_> = files.iter().collect();
        if reverse { files.reverse(); }
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("sample"));
        compiler.collect_unit_declarations(&files).unwrap();
        compiler.compile_unit_items(&files, ItemFailurePolicy::Strict).unwrap();
        let module = compiler.finalize_module().unwrap();
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        for module in [module, verum_vbc::deserialize::deserialize_module(&wire).unwrap()] {
        let own_type = module.types.iter().find(|t| {
            module.get_string(t.name) == Some("Parcel")
                && t.origin_module.and_then(|name| module.get_string(name)) == Some("sample.storage")
        }).unwrap().id;
        let function = |name: &str| module.get_function(module.find_function_by_name(name).unwrap()).unwrap();
        let forward = function("sample.consumer.forward");
        let expected = TypeRef::Instantiated { base: own_type, args: vec![
            TypeRef::Concrete(verum_vbc::types::TypeId::INT), TypeRef::Generic(forward.type_params[0].id),
        ] };
        assert_eq!(forward.semantic_parameter_types().unwrap()[0].as_ref(), Some(&expected));
        assert_eq!(forward.semantic_return.as_ref(), Some(&expected));
        assert!(function("sample.consumer.restricted").semantic_parameter_types().unwrap()[0].is_some());
        }
    }
}

#[test]
fn inaccessible_and_ambiguous_glob_witnesses_refuse_instead_of_erasing_signatures() {
    use verum_vbc::codegen::CodegenErrorKind;

    for (consumer, denied) in [
        ("module sample.consumer; mount sample.facade.*; fn locked(item: Secret) -> Int { 2 }", "Secret"),
        ("module outside.client; mount sample.facade.*; fn hidden(item: Secret) -> Int { 4 }", "Secret"),
        ("module outside.client; mount sample.facade.*; fn leaked(item: Local) -> Int { 3 }", "Local"),
        ("module sample.conflict; mount sample.facade.*; mount sample.other.*; fn unresolved<T>(item: Parcel<T>) -> Int { 0 }", "Parcel"),
    ] {
        let sources = [
            "module sample.storage; public type Parcel<A, B> is { first: A, second: B }; type Secret is { value: Int }; public(crate) type Local is { value: Int };",
            "module sample.other; public type Parcel<T> is { other: T };",
            "module sample.facade; public mount sample.storage.*;",
            consumer,
        ];
        let modules: Vec<_> = sources.iter().map(|source| Parser::new(source).parse_module().unwrap()).collect();
        for reverse in [false, true] {
            let mut files: Vec<_> = modules.iter().collect();
            if reverse { files.reverse(); }
            let mut compiler = VbcCodegen::with_config(CodegenConfig::new("sample"));
            let error = compiler.collect_unit_declarations(&files).unwrap_err();
            assert!(
                matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(message) if message.contains(denied)),
                "{consumer}: {error:?}"
            );
        }
    }
}


#[test]
fn unmounted_same_leaf_does_not_replace_a_scalar_argument() {
    use verum_vbc::types::{TypeId, TypeRef};
    let files = [
        "module sample.foreign; public type Byte is { foreign: Int };",
        "module sample.generic; public type Boxed<T> is { value: T };",
        "module sample.use; mount sample.generic.Boxed;
         fn implicit(x: Boxed<Byte>) -> Int { 1 }",
        "module sample.explicit; mount sample.generic.Boxed; mount sample.foreign.Byte;
         fn named(x: Boxed<Byte>) -> Int { 2 }",
    ].map(|s| Parser::new(s).parse_module().unwrap());
    let modules: Vec<_> = files.iter().collect();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("sample"));
    compiler.collect_unit_declarations(&modules).unwrap();
    compiler.compile_unit_items(&modules, ItemFailurePolicy::Strict).unwrap();
    let module = compiler.finalize_module().unwrap();
    let argument = |name| {
        let func = module.get_function(module.find_function_by_name(name).unwrap()).unwrap();
        let Some(TypeRef::Instantiated { args, .. }) = &func.semantic_parameter_types().unwrap()[0] else {
            panic!("missing nominal parameter in {name}");
        };
        args[0].base_type_id().unwrap()
    };
    assert_eq!(argument("sample.use.implicit"), TypeId::BYTE);
    let explicit = module.get_type(argument("sample.explicit.named")).unwrap();
    assert_eq!(explicit.origin_module.and_then(|id| module.get_string(id)), Some("sample.foreign"));
}
