//! A host can reuse an interpreter with new modules whose numeric IDs collide.
//! Exercise actual dispatch and literal reads before and after replacing the image.
use std::sync::Arc;
use verum_ast::{ItemKind, source_signature::capture_source_signature};
use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::{
    Value,
    archive::ArchiveBuilder,
    bytecode::encode_instruction,
    instruction::{BinaryIntOp, Instruction as I, Reg, RegRange},
    interpreter::{Interpreter, InterpreterImage},
    linker::VbcLinker,
    module::{
        Constant, FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule,
        XMOD_CALL_ID_BAND_BASE,
    },
    types::{
        FieldDescriptor, StringId, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor,
        TypeParamId, TypeRef,
    },
};

const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const KEY: TypeId = TypeId(TypeId::FIRST_USER);

// Reuse the same spelling and arity across different descriptor slots.
const A: &str = "packet.Cell.retain";
const B: &str = "packet.Cell.other";

fn method(m: &mut VbcModule, selector: StringId) -> FunctionId {
    let mut ast = Parser::new("fn retain<T>(item: T) -> T { item }")
        .parse_module()
        .unwrap();
    let ItemKind::Function(decl) = ast.items.remove(0).kind else {
        unreachable!()
    };
    let mut f = FunctionDescriptor::new(selector);
    f.id = FunctionId(m.functions.len() as u32);
    f.origin_module = Some(m.intern_string("packet"));
    f.source_signature = Some(capture_source_signature(&decl, false).unwrap().into());
    f.source_receiver = Some(TypeRef::Concrete(TypeId(700)));
    f.has_source_body = true;
    f.is_generic = true;
    f.type_params.push(TypeParamDescriptor {
        name: m.intern_string("T"),
        id: TypeParamId(0),
        ..Default::default()
    });
    f.params.push(ParamDescriptor {
        name: m.intern_string("item"),
        type_ref: TypeRef::Generic(TypeParamId(0)),
        ..Default::default()
    });
    f.return_type = TypeRef::Generic(TypeParamId(0));
    f.register_count = 1;
    f.bytecode_offset = m.bytecode.len() as u32;
    encode_instruction(&I::Ret { value: Reg(0) }, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.add_function(f)
}

fn named(m: &VbcModule, s: StringId) -> Result<Option<u32>, Text> {
    m.witnessed_source_method(s, 1, &[INT])
        .map(|x| x.map(|(id, _)| id.0))
        .map_err(Into::into)
}

fn warm(two: bool) -> (Arc<VbcModule>, StringId, StringId) {
    let mut m = VbcModule::new("packet".into());
    let a = m.intern_string(A);
    let b = m.intern_string(B);
    assert_eq!(method(&mut m, a), FunctionId(0));
    if two {
        assert_eq!(method(&mut m, b), FunctionId(1));
    }
    let m = Arc::new(m);
    assert_eq!(named(&m, a), Ok(Some(0)));
    assert_eq!(named(&m, b), Ok(two.then_some(1)));
    (m, a, b)
}

#[test]
fn descriptor_mutator_invalidates_both_names() {
    let (mut m, a, b) = warm(false);
    let old = m.clone();
    Arc::make_mut(&mut m)
        .get_function_mut(FunctionId(0))
        .unwrap()
        .name = b;
    assert_eq!((named(&m, a), named(&m, b)), (Ok(None), Ok(Some(0))));
    assert_eq!((named(&old, a), named(&old, b)), (Ok(Some(0)), Ok(None)));
}

#[test]
fn direct_rename_must_move_the_declaration() {
    let (mut m, a, b) = warm(false);
    let old = m.clone();
    Arc::make_mut(&mut m).functions[0].name = b;
    assert_eq!(m.get_string(m.functions[0].name), Some(B));
    assert_eq!(named(&old, a), Ok(Some(0)));
    assert_eq!((named(&m, a), named(&m, b)), (Ok(None), Ok(Some(0))));
}

#[test]
fn direct_rename_must_not_hide_a_competing_declaration() {
    let (mut m, a, _) = warm(true);
    let _prior_owner = Arc::downgrade(&m);
    Arc::make_mut(&mut m).functions[1].name = a;
    let result = named(&m, a);
    assert!(
        matches!(&result, Err(e) if e.as_str().contains("competing source method declarations")),
        "got {result:?}"
    );
}

#[test]
fn descriptor_mutator_preserves_ambiguity() {
    let (mut m, a, _) = warm(true);
    Arc::make_mut(&mut m)
        .get_function_mut(FunctionId(1))
        .unwrap()
        .name = a;
    assert!(
        matches!(named(&m, a), Err(e) if e.as_str().contains("competing source method declarations"))
    );
}

#[test]
fn exclusive_mutation_invalidates_the_exact_and_suffix_indexes() {
    let (mut m, a, b) = warm(false);
    assert_eq!(m.find_function_by_name("Cell.retain"), Some(FunctionId(0)));
    assert_eq!(m.find_function_by_name("Cell.other"), None);
    // No clone or weak pointer to provide an implicit invalidation.
    Arc::get_mut(&mut m).unwrap().functions[0].name = b;
    assert_eq!(m.find_function_by_name("Cell.retain"), None);
    assert_eq!(m.find_function_by_name("Cell.other"), Some(FunctionId(0)));
    assert_eq!((named(&m, a), named(&m, b)), (Ok(None), Ok(Some(0))));
}

// Same bytecode, same retained argument. The second image no longer
// declares packet.Cell.retain, so the old selector must not dispatch it.
fn witnessed_call(checked: bool) {
    let mut m = VbcModule::new("packet".into());
    let a = m.intern_string(A);
    let b = m.intern_string(B);
    let target = method(&mut m, a);
    let mut f = FunctionDescriptor::new(m.intern_string("entry"));
    f.id = FunctionId(1);
    f.register_count = 3;
    f.has_source_body = true;
    f.return_type = INT;
    f.bytecode_offset = m.bytecode.len() as u32;
    for op in [
        I::LoadI {
            dst: Reg(1),
            value: -1,
        },
        I::LoadI {
            dst: Reg(2),
            value: 41,
        },
        I::SetCallWitness {
            type_args: [INT].into(),
        },
        I::CallM {
            dst: Reg(0),
            receiver: Reg(1),
            method_id: a.0,
            args: RegRange::new(Reg(2), 1),
        },
        I::Ret { value: Reg(0) },
    ] {
        encode_instruction(&op, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    let entry = m.add_function(f);
    let mut vm = Interpreter::new(Arc::new(m));
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(41));
    let m = Arc::make_mut(&mut vm.state.module);
    if checked {
        m.get_function_mut(target).unwrap().name = b;
    } else {
        m.functions[target.0 as usize].name = b;
    }
    assert_eq!(m.get_string(m.functions[target.0 as usize].name), Some(B));
    let error = vm
        .execute_function(entry)
        .expect_err("selector was removed");
    assert!(error.to_string().contains("retain"), "{error}");
}

#[test]
fn warmed_dynamic_call_must_not_keep_the_renamed_method() {
    witnessed_call(false);
}

#[test]
fn warmed_dynamic_call_rejects_renamed_method_after_descriptor_mutator() {
    witnessed_call(true);
}

fn literal(text: &str, byte: Option<u8>) -> Arc<VbcModule> {
    let mut m = VbcModule::new("entry".into());
    let c = if let Some(b) = byte {
        Constant::Bytes([b, 1].into())
    } else {
        Constant::String(m.intern_string(text))
    };
    let id = m.add_constant(c);
    assert_eq!(id.0, 0);
    let mut f = FunctionDescriptor::new(m.intern_string("entry"));
    f.id = FunctionId(0);
    f.has_source_body = true;
    f.register_count = 3;
    f.return_type = if byte.is_some() {
        INT
    } else {
        TypeRef::Concrete(TypeId::TEXT)
    };
    encode_instruction(
        &I::LoadK {
            dst: Reg(0),
            const_id: id.0,
        },
        &mut m.bytecode,
    );
    if byte.is_some() {
        encode_instruction(
            &I::LoadI {
                dst: Reg(1),
                value: 0,
            },
            &mut m.bytecode,
        );
        encode_instruction(
            &I::GetE {
                dst: Reg(2),
                arr: Reg(0),
                idx: Reg(1),
            },
            &mut m.bytecode,
        );
    }
    encode_instruction(
        &I::Ret {
            value: if byte.is_some() { Reg(2) } else { Reg(0) },
        },
        &mut m.bytecode,
    );
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    Arc::new(m)
}

fn read_text(vm: &mut Interpreter) -> Text {
    let result = vm.execute_function(FunctionId(0)).unwrap();
    vm.read_text(result).unwrap().into()
}

fn text_swap(a: &str, b: &str, reset: bool) {
    let mut vm = Interpreter::new(literal(a, None));
    assert_eq!(read_text(&mut vm).as_str(), a);
    vm.state.module = literal(b, None);
    if reset {
        vm.reset();
    }
    let mut separate = Interpreter::new(vm.state.module.clone());
    let correct = read_text(&mut separate);
    assert_eq!(correct.as_str(), b);
    assert_eq!(read_text(&mut vm), correct);
}

#[test]
fn short_literal_is_bound_to_its_image() {
    text_swap("old", "new", false)
}

#[test]
fn heap_literal_is_bound_to_its_image() {
    text_swap("first input", "second value", false)
}

#[test]
fn reset_drops_previous_literals() {
    text_swap("first input", "second value", true);
    text_swap("old", "new", true)
}

fn read_byte(vm: &mut Interpreter) -> i64 {
    vm.execute_function(FunctionId(0))
        .unwrap()
        .try_as_i64()
        .unwrap()
}

fn byte_swap(reset: bool) {
    let mut vm = Interpreter::new(literal("", Some(11)));
    assert_eq!(read_byte(&mut vm), 11);
    vm.state.module = literal("", Some(23));
    if reset {
        vm.reset();
    }
    let mut separate = Interpreter::new(vm.state.module.clone());
    assert_eq!(read_byte(&mut separate), 23);
    assert_eq!(read_byte(&mut vm), 23);
}

#[test]
fn byte_literal_is_bound_to_its_image() {
    byte_swap(false)
}

#[test]
fn reset_drops_previous_byte_literal() {
    byte_swap(true)
}

#[test]
fn editing_a_constant_via_make_mut_separates_and_restores_the_original_image() {
    let previous = literal("first payload", None);
    let mut vm = Interpreter::new(previous.clone());
    assert_eq!(read_text(&mut vm).as_str(), "first payload");
    let edited = Arc::make_mut(&mut vm.state.module);
    let replacement = edited.intern_string("second payload");
    edited.constants[0] = Constant::String(replacement);
    assert_eq!(read_text(&mut vm).as_str(), "second payload");
    vm.state.module = previous;
    assert_eq!(read_text(&mut vm).as_str(), "first payload");
}

// The old FunctionId still has a valid body in the new module. Running that
// unrelated body would be successful and return a plausible but wrong value.
fn expr(m: &mut VbcModule, name: &str, op: I) {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    for (k, ty) in [("self", TypeRef::Concrete(KEY)), ("other", INT)] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(k),
            type_ref: ty,
            ..Default::default()
        });
    }
    f.register_count = 3;
    f.has_source_body = true;
    f.return_type = INT;
    f.bytecode_offset = m.bytecode.len() as u32;
    encode_instruction(&op, &mut m.bytecode);
    encode_instruction(&I::Ret { value: Reg(2) }, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.add_function(f);
}

fn expressions(operator: bool, slot: u32) -> Arc<VbcModule> {
    let mut m = VbcModule::new("methods".into());
    let mut key = TypeDescriptor {
        id: KEY,
        name: m.intern_string("Key"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    key.fields.push(FieldDescriptor {
        name: m.intern_string("raw"),
        type_ref: INT,
        ..Default::default()
    });
    m.add_type(key);
    let name = if operator { "Key.add" } else { "Key.project" };
    let op = if operator {
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        }
    } else {
        I::CallM {
            dst: Reg(2),
            receiver: Reg(0),
            method_id: m.intern_string("project").0,
            args: RegRange::new(Reg(1), 1),
        }
    };
    expr(&mut m, "entry", op);
    for id in [1, 2] {
        let spelling = if slot == id {
            name
        } else if id == 1 {
            "Key.unrelated1"
        } else {
            "Key.unrelated2"
        };
        expr(
            &mut m,
            spelling,
            I::LoadI {
                dst: Reg(2),
                value: 67 + i64::from(id),
            },
        );
    }
    Arc::new(m)
}

fn answer(vm: &mut Interpreter) -> i64 {
    let field = Value::from_i64(7).bits().to_ne_bytes();
    let input = vm
        .state
        .heap
        .alloc_with_init(KEY, field.len(), |slot| slot.copy_from_slice(&field))
        .unwrap();
    vm.execute_function_with_args(
        FunctionId(0),
        &[Value::from_ptr(input.as_ptr()), Value::from_i64(1)],
    )
    .expect("the arithmetic fallback and the selected method must both execute")
    .try_as_i64()
    .expect("the entry point returns an integer")
}

fn assert_add_target(vm: &Interpreter, target: Option<FunctionId>) {
    // A recorded miss is different from a missing entry. On the miss path
    // AddI returns an address-dependent integer, which cannot identify a hit.
    let key = (KEY.0, Some(TypeId::INT), "add");
    assert_eq!(vm.state.operator_method_cache.get(&key), Some(&target));
}

fn change(operator: bool, reset: bool, absent: bool) {
    let original = expressions(operator, if absent { 0 } else { 1 });
    let mut vm = Interpreter::new(original.clone());
    let first = answer(&mut vm);
    if absent {
        assert_add_target(&vm, None);
    } else {
        assert_eq!(first, 68);
        if operator {
            assert_add_target(&vm, Some(FunctionId(1)));
        } else {
            assert!(vm.state.method_cache.values().any(|v| *v == FunctionId(1)));
        }
    }
    vm.state.module = expressions(operator, 2);
    if reset {
        vm.reset();
    }
    let mut separate = Interpreter::new(vm.state.module.clone());
    assert_eq!(answer(&mut separate), 69);
    assert_eq!(
        answer(&mut vm),
        69,
        "old slot now belongs to unrelated method"
    );
    if operator {
        assert_add_target(&vm, Some(FunctionId(2)));
    }
    // Only A → B optionally resets. Restore B → A without resetting even
    // in that case: a successful reset does not authorize reuse of B's
    // answer when the host subsequently restores the original Arc.
    vm.state.module = original;
    let restored = answer(&mut vm);
    if absent {
        assert_add_target(&vm, None);
    } else {
        assert_eq!(restored, 68);
        if operator {
            assert_add_target(&vm, Some(FunctionId(1)));
        }
    }
}

#[test]
fn method_cache_rebinds_on_replacement() {
    change(false, false, false)
}

#[test]
fn method_cache_rebinds_after_reset() {
    change(false, true, false)
}

#[test]
fn operator_cache_rebinds_on_replacement() {
    change(true, false, false)
}

#[test]
fn operator_cache_rebinds_after_reset() {
    change(true, true, false)
}

#[test]
fn missing_operator_cache_rebinds_after_reset() {
    change(true, true, true)
}

#[test]
fn missing_operator_cache_rebinds_on_replacement() {
    change(true, false, true)
}

// Use archive import records, the linker and strict image admission. Both
// providers export "entry" at slot zero with a different Text at constant zero.
fn linked_import(owner: &str, target: &str, text: &str) -> VbcModule {
    let mut provider = Arc::unwrap_or_clone(literal(text, None));
    provider.name = owner.into();
    let origin = provider.intern_string(owner);
    provider
        .get_function_mut(FunctionId(0))
        .unwrap()
        .origin_module = Some(origin);

    let mut caller = VbcModule::new("app".into());
    let name = caller.intern_string(target);
    caller
        .external_function_names
        .push((FunctionId(XMOD_CALL_ID_BAND_BASE), name));
    let mut f = FunctionDescriptor::new(caller.intern_string("probe"));
    f.origin_module = Some(caller.intern_string("app"));
    f.has_source_body = true;
    f.register_count = 1;
    f.return_type = TypeRef::Concrete(TypeId::TEXT);
    for op in [
        I::Call {
            dst: Reg(0),
            func_id: XMOD_CALL_ID_BAND_BASE,
            args: RegRange::new(Reg(0), 0),
        },
        I::Ret { value: Reg(0) },
    ] {
        encode_instruction(&op, &mut caller.bytecode);
    }
    f.bytecode_length = caller.bytecode.len() as u32;
    caller.add_function(f);

    let mut archive = ArchiveBuilder::new();
    for m in [provider, caller] {
        archive.add_module(&m.name, &m, &[]).unwrap();
    }
    let mut linker = VbcLinker::new("aarch64-apple-darwin");
    linker.add_archive(&archive.finish()).unwrap();
    linker.finalize()
}

fn imported_text(vm: &mut Interpreter) -> Text {
    let entry = vm.module().find_function_by_name("probe").unwrap();
    let result = vm.execute_function(entry).unwrap();
    vm.read_text(result).unwrap().into()
}

#[test]
fn linked_name_and_callee_literal_survive_round_trip_between_images() {
    let build = |owner: &str, target: &str, text: &str| {
        let module = linked_import(owner, target, text);
        let mut image = InterpreterImage::from_linked(Arc::new(module)).unwrap();
        image.prepare_dispatch();
        assert_eq!(
            image.module().band_reference_name(XMOD_CALL_ID_BAND_BASE),
            Some(target)
        );
        assert!(
            image
                .module()
                .resolve_band_id(XMOD_CALL_ID_BAND_BASE)
                .is_some()
        );
        image
    };
    let first = build("data.first", "data.first.entry", "first text");
    let original = first.module().clone();
    let mut vm = first.instantiate(Default::default()).unwrap();
    assert_eq!(imported_text(&mut vm).as_str(), "first text");

    let second = build("data.second", "data.second.entry", "second text");
    vm.state.module = second.module().clone();
    let mut reference = second.instantiate(Default::default()).unwrap();
    assert_eq!(imported_text(&mut reference).as_str(), "second text");
    assert_eq!(imported_text(&mut vm).as_str(), "second text");

    vm.state.module = original;
    assert_eq!(imported_text(&mut vm).as_str(), "first text");
}

#[test]
fn a_different_owner_does_not_satisfy_the_previous_named_import() {
    let module = linked_import("data.second", "data.first.entry", "other text");
    assert!(module.resolve_band_id(XMOD_CALL_ID_BAND_BASE).is_none());
    assert!(InterpreterImage::from_linked(Arc::new(module)).is_err());
}

fn declarations(owner: &str, records: &[(&str, u32)], protocols: &[&str]) -> Arc<VbcModule> {
    let mut module = VbcModule::new(owner.into());
    let origin = module.intern_string(owner);
    let mut declare = |name: &str, id, kind| {
        let ty = TypeDescriptor {
            id: TypeId(id),
            name: module.intern_string(name),
            origin_module: Some(origin),
            kind,
            ..Default::default()
        };
        module.add_type(ty);
    };
    for &(name, id) in records {
        declare(name, id, TypeKind::Record);
    }
    for (index, name) in protocols.iter().enumerate() {
        declare(name, 500 + index as u32, TypeKind::Protocol);
    }
    Arc::new(module)
}

#[test]
fn replacing_an_import_removes_retired_types_and_protocols() {
    let primary = declarations("app", &[], &[]);
    let mut vm = Interpreter::new(primary);
    let first = declarations("data", &[("Old", 101), ("Item", 102)], &["Was"]);
    let second = declarations("data", &[("New", 201), ("Item", 202)], &["Now"]);
    let names = |vm: &Interpreter, current: &str, old: &str, item| {
        let index = &vm.state.type_name_index;
        assert_eq!(index.get("Item"), Some(&TypeId(item)));
        assert_eq!(index.get("data.Item"), Some(&TypeId(item)));
        assert_eq!(index.get(current), Some(&TypeId(item - 1)));
        assert!(!index.contains_key(old));
        assert!(!index.contains_key(format!("data.{old}").as_str()));
    };
    vm.state.load_module(first.clone());
    names(&vm, "Old", "New", 102);
    assert!(vm.state.protocol_name_index.contains("Was"));

    vm.state.load_module(second.clone());
    assert!(Arc::ptr_eq(vm.state.get_module("data").unwrap(), &second));
    names(&vm, "New", "Old", 202);
    assert!(!vm.state.protocol_name_index.contains("Was"));
    assert!(vm.state.protocol_name_index.contains("Now"));

    vm.state.load_module(first);
    names(&vm, "Old", "New", 102);
    assert!(vm.state.protocol_name_index.contains("Was"));
    assert!(!vm.state.protocol_name_index.contains("Now"));
}

#[test]
fn replacing_an_import_preserves_precedence_and_reveals_the_next_declaration() {
    let primary = declarations("app", &[("Root", 100)], &["RootProtocol"]);
    let mut vm = Interpreter::new(primary);
    let first = declarations(
        "first",
        &[("Root", 101), ("Item", 102), ("Shared", 103)],
        &["Common"],
    );
    let later = declarations(
        "later",
        &[("Root", 201), ("Item", 202), ("Shared", 203)],
        &["Common"],
    );
    let edited = declarations("first", &[("Root", 301), ("Item", 302)], &[]);
    vm.state.load_module(first.clone());
    vm.state.load_module(later);
    let assert_order = |vm: &Interpreter, item, shared| {
        let index = &vm.state.type_name_index;
        assert_eq!(index.get("Root"), Some(&TypeId(100)));
        assert_eq!(index.get("Item"), Some(&TypeId(item)));
        assert_eq!(index.get("Shared"), Some(&TypeId(shared)));
        assert_eq!(index.get("first.Item"), Some(&TypeId(item)));
        assert_eq!(index.get("later.Item"), Some(&TypeId(202)));
        assert!(vm.state.protocol_name_index.contains("Common"));
        assert!(vm.state.protocol_name_index.contains("RootProtocol"));
    };
    assert_order(&vm, 102, 103);
    vm.state.load_module(edited);
    assert_order(&vm, 302, 203);
    assert!(!vm.state.type_name_index.contains_key("first.Shared"));
    vm.state.load_module(first);
    assert_order(&vm, 102, 103);
}
