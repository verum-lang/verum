//! A checked structural context retains its provider across source and validated wire.
use verum_fast_parser::Parser;
use verum_types::infer::TypeChecker;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::{FunctionId, VbcModule};

const STRUCTURAL: &str = "
    context Storage { fn read(key: Int) -> Int; fn live() -> Bool; }
    type FileStore<V> is { slot: V };
    implement<V> FileStore<V> {
        fn read(&self, key: Int) -> V { self.slot }
        fn live(&self) -> Bool { true }
    }
    type Memory is { value: Int };
    implement Memory {
        fn read(&self, key: Int) -> Int { self.value + key }
        fn live(&self) -> Bool { true }
    }
    type Other is protocol { fn read(&self, key: Int) -> Int; };
    implement Other for Memory { fn read(&self, key: Int) -> Int { 991 } }
    fn need() -> Int using [Storage as backend] { if backend.live() { backend.read(2) } else { 0 } }
";

fn nested_contexts(stamp: bool) -> VbcModule {
    let source = format!(
        "{STRUCTURAL}
        fn probe() -> Int {{
            let first: FileStore<Int> = FileStore {{ slot: 7 }};
            let second = Memory {{ value: 30 }};
            provide Storage = first;
            let outer = need();
            let mut inside = 0;
            provide Storage = second in {{ inside = need(); }}
            outer * 100 + inside + need()
        }}"
    );
    compile_contexts(&source, stamp)
}

fn compile_contexts(source: &str, stamp: bool) -> VbcModule {
    let mut ast = Parser::new(source)
        .parse_module()
        .expect("context fixture grammar");
    let mut checker = TypeChecker::new();
    checker.set_current_module_path("demo.contexts");
    checker.register_primitives();
    assert!(checker.prepare_module_declarations(&ast).is_empty());
    for item in &ast.items {
        checker.check_item(item).expect("checked context fixture");
    }
    if stamp {
        checker.commit_resolved_call_targets(&mut ast);
    }
    VbcCodegen::with_config(CodegenConfig::new("demo.contexts"))
        .compile_module(&ast)
        .expect("context declarations")
}

#[test]
fn generic_call_arguments_use_the_declared_result_of_each_context() {
    let image = compile_contexts(
        "
        context Flag { fn value() -> Bool; }
        context Count { fn value() -> Int; }
        type Bits is { on: Bool };
        implement Bits { fn value(&self) -> Bool { self.on } }
        type Rows is { total: Int };
        implement Rows { fn value(&self) -> Int { self.total } }
        fn same<T>(item: T) -> T { item }
        fn read() -> Int using [Flag as switch, Count] {
            if same(switch.value()) { same(Count.value()) + 6 } else { 0 }
        }
        fn probe() -> Int {
            provide Flag = Bits { on: true };
            provide Count = Rows { total: 67 };
            read()
        }",
        true,
    );
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [image, wire] {
        let entry = image.find_function_by_name("demo.contexts.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn computed_context_arguments_retain_their_positions() {
    let image = compile_contexts(
        "context Digits { fn pack(a: Int, b: Int, c: Int, d: Int) -> Int; }
         type Decimal is ();
         implement Decimal {
             fn pack(&self, a: Int, b: Int, c: Int, d: Int) -> Int { a*1000 + b*100 + c*10 + d }
         }
         fn inc(value: Int) -> Int { value + 1 }
         fn compose(x: Int) -> Int using [Digits] {
             let first = Digits.pack(inc(x), inc(inc(x)), x + 3, x + 4);
             let second = Digits.pack(x + 4, x + 3, inc(inc(x)), inc(x));
             first * 10000 + second
         }
         fn probe() -> Int { provide Digits = Decimal; compose(0) }",
        true,
    );
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&image).unwrap()
    ).unwrap();
    for module in [image, wire] {
        let entry = module.find_function_by_name("demo.contexts.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(12_344_321));
    }
}

#[test]
fn structural_methods_follow_the_active_provision_before_and_after_serialization() {
    let image = nested_contexts(true);
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [image, wire] {
        let entry = image.find_function_by_name("demo.contexts.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(739));
    }
}

#[test]
fn reachable_installations_retain_both_providers_in_the_declared_slots() {
    let image = nested_contexts(true);
    let entry = image.find_function_by_name("demo.contexts.probe").unwrap();
    let reach = verum_vbc::reachability::analyze_with_roots(&image, &[entry.0]).unwrap();
    assert_eq!(reach.structural_context_targets.len(), 2);
    for ((_, slot), targets) in &reach.structural_context_targets {
        let expected = ["read", "live"][usize::from(*slot)];
        assert_eq!(targets.len(), 2);
        for id in targets {
            assert!(reach.reachable_ids.contains(id));
            let function = image.get_function(FunctionId(*id)).unwrap();
            let signature = function.source_signature.as_ref().unwrap();
            assert_eq!(signature.name.as_str(), expected);
            let owner = image.get_type(function.parent_type.unwrap()).unwrap();
            assert!(owner.protocols.iter().all(|row| !row.methods.contains(id)));
        }
    }
}

#[test]
fn a_raw_lexical_value_cannot_dispatch_a_structural_method() {
    let module = nested_contexts(false);
    let entry = module.find_function_by_name("demo.contexts.probe").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    let error = vm
        .execute_function(entry)
        .expect_err("raw context value has no method selection");
    assert!(
        error.to_string().contains("lacks its checked method table"),
        "{error}"
    );
}

#[test]
fn a_declaration_only_context_survives_archive_serialization() {
    let ast = Parser::new("public context Storage { fn read(key: Int) -> Int; }")
        .parse_module()
        .unwrap();
    let image = VbcCodegen::with_config(CodegenConfig::new("library.storage"))
        .compile_module(&ast)
        .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let storage = wire
        .types
        .iter()
        .find(|ty| {
            wire.get_string(ty.name) == Some("Storage")
                && ty.origin_module.and_then(|owner| wire.get_string(owner))
                    == Some("library.storage")
        })
        .unwrap();
    let operations = storage.structural_context_methods.as_ref().unwrap();
    assert_eq!(operations.len(), 1);
    assert_eq!(operations[0].name.as_str(), "read");
}

#[test]
fn validated_wire_rejects_another_slots_method() {
    let mut module = nested_contexts(true);
    let replaced = rewrite_bindings(&mut module, |module, context, receiver, methods| {
        assert!(
            module
                .validate_context_methods(context, receiver, &methods[..1])
                .is_err()
        );
        assert!(
            module
                .validate_context_methods(context, receiver, &[FunctionId(u32::MAX); 2])
                .is_err()
        );
        methods.swap(0, 1);
        true
    });
    assert_eq!(replaced, 2);
    assert_invalid_wire(&module, "incompatible provider declaration");
}

#[test]
fn validated_wire_rejects_a_foreign_protocol_method_of_the_same_receiver() {
    let mut module = nested_contexts(true);
    let record = module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some("Memory"))
        .unwrap();
    let other = module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some("Other"))
        .unwrap();
    let protocol = record
        .protocols
        .iter()
        .find(|row| row.protocol.0 == other.id.0)
        .unwrap();
    let foreign = FunctionId(protocol.methods[0]);
    let owner = verum_vbc::types::TypeRef::Concrete(record.id);
    let replaced = rewrite_bindings(&mut module, |_, _, receiver, methods| {
        if receiver != &owner {
            return false;
        }
        assert_ne!(methods[0], foreign);
        methods[0] = foreign;
        true
    });
    assert_eq!(replaced, 1);
    assert_invalid_wire(&module, "does not belong to an inherent source declaration");
}

/// Keep the same instruction widths so all unrelated branch offsets remain valid.
fn rewrite_bindings(
    module: &mut VbcModule,
    mut edit: impl FnMut(&VbcModule, u32, &verum_vbc::types::TypeRef, &mut [FunctionId]) -> bool,
) -> usize {
    let mut pos = 0;
    let mut replaced = 0;
    while pos < module.bytecode.len() {
        let start = pos;
        let mut op = verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pos).unwrap();
        if let Instruction::ProvideContextMethods {
            ctx_type,
            receiver,
            methods,
            ..
        } = &mut op
            && edit(module, *ctx_type, receiver, methods.as_mut_slice())
        {
            let mut encoding = Vec::new();
            verum_vbc::bytecode::encode_instruction(&op, &mut encoding);
            assert_eq!(encoding.len(), pos - start);
            module.bytecode[start..pos].copy_from_slice(&encoding);
            replaced += 1;
        }
    }
    replaced
}

fn assert_invalid_wire(module: &VbcModule, reason: &str) {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    let error = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap_err();
    assert!(error.to_string().contains(reason), "{error}");
}
