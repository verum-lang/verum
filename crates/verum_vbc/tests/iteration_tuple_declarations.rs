//! Erased tuple newtypes require their declared receiver inside a loop.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    interpreter::Interpreter,
};

#[test]
fn declared_product_fields_and_rest_positions_survive_nested_payloads() {
    let ast = Parser::new(r#"
        module consumer;
        type Product<T> is (Int, Bool, T, Int, Bool);
        type State<T> is Present(Product<T>) | Empty;
        fn pick(s: State<Int>) -> Int {
            match s {
                State.Present((first, .., last, true)) => first + last,
                _ => -1,
            }
        }
        fn suffix(p: &Product<Int>) -> Int { let (_, .., last, _) = p; *last }
        fn main() -> Int {
            let p = Product(5, false, 400, 17, true);
            let q = Product(5, false, 400, 17, false);
            pick(State.Present(p)) + suffix(&q) - pick(State.Present(q))
        }
    "#).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer")).compile_module(&ast).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let main = image.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(40));
    }
}

#[test]
fn destructuring_a_conditional_preserves_the_selected_slice_pair() {
    use verum_vbc::{deserialize::deserialize_module, serialize::serialize_module};

    let source = r#"
        module consumer;
        fn choose(a: &[Byte], b: &[Byte]) -> Int {
            let (short, long_) = if a.len() <= b.len() { (a, b) } else { (b, a) };
            (long_[1] as Int) - (short[0] as Int)
        }
        fn main() -> Int {
            let a: [Byte; 1] = [3_u8];
            let b: [Byte; 2] = [4_u8, 77_u8];
            choose(&a, &b) + choose(&b, &a)
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast).unwrap();
    let decoded = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, decoded] {
        let main = image.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(148));
    }
}

#[test]
fn one_conditional_arm_cannot_authorize_an_index_on_the_other() {
    let ast = Parser::new(r#"
        module consumer;
        fn choose(flag: Bool, bytes: &[Byte]) -> Byte {
            let (element, position) = if flag { (bytes, 0) } else { (17, 0) };
            element[position]
        }
    "#).parse_module().unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast).unwrap_err();
    assert!(error.to_string().contains("projection"), "{error}");
}

#[test]
fn a_singleton_tuple_retains_its_slot_across_a_function_call() {
    use verum_vbc::{deserialize::deserialize_module, serialize::serialize_module};

    let source = r#"
        module consumer;
        fn read(value: &(Int,)) -> Int { value.0 }
        fn main() -> Int {
            let single: (Int,) = (42,);
            read(&single)
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast)
        .unwrap();
    let decoded = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, decoded] {
        let main = image.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(42));
    }
}

#[test]
fn collection_tuple_bindings_resolve_each_nominal_receiver() {
    let source = r#"
        module consumer;
        type Left is (Int);
        type Right is (Int);
        implement Left { fn read(&self) -> Int { self.0 } }
        implement Right { fn read(&self) -> Int { self.0 * 10 } }
        type Rows is { items: List<(Left, Right)> };
        implement Rows {
            fn update(&mut self) {
                for (_, value) in self.items.iter_mut() { *value = Right(5); }
            }
            fn total(&self) -> Int {
                let left = Right(1);
                let mut sum = 0;
                for (left, right) in self.items.iter() {
                    sum = sum + left.read() + right.read();
                }
                sum + left.read()
            }
        }
        fn main() -> Int {
            let mut rows = Rows { items: [(Left(2), Right(4))] };
            rows.update();
            rows.total()
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast)
        .unwrap();
    let main = module.find_function_by_name("consumer.main").unwrap();
    assert_eq!(
        Interpreter::new(Arc::new(module))
            .execute_function(main)
            .unwrap()
            .try_as_i64(),
        Some(62)
    );
}

#[test]
fn a_source_collection_carries_its_tuple_items_into_value_arguments() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::{
        codegen::ItemFailurePolicy, deserialize::deserialize_module, serialize::serialize_module,
    };

    let parser = FastParser::new();
    let collection = selected_stdlib::nominal_declaration("collections/list.vr", "List", 0);
    let source = r#"
        module consumer;
        mount core.collections.list.List;
        type Payload is Message(Text) | Missing;
        type Packet is { entries: List<(Int, Payload)> };
        fn size(value: Payload) -> Int {
            match value { Payload.Message(text) => text.len(), Payload.Missing => 0 }
        }
        fn total(packet: Packet) -> Int {
            let mut sum = 0;
            for (_, value) in packet.entries { sum = sum + size(value); }
            sum
        }
        fn main() -> Int { total(Packet { entries: [(1, Payload.Message("abc")), (2, Payload.Missing)] }) }
    "#;
    let consumer = parser.parse_module_str(source, FileId::new(2)).unwrap();
    let units = [&collection, &consumer];
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    codegen.initialize();
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    let module = codegen.finalize_module().unwrap();
    let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for checked in [module, wire] {
        let main = checked.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(checked)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(3));
    }
}

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

const BOUNDED_CURSOR: &str = "Iterator Iterator#next once OnceIter Iterator@OnceIter<T>.next";

fn cursor_module(source: &str, iterator_symbols: &str) -> verum_vbc::codegen::CodegenResult<verum_vbc::VbcModule> {
    cursor_module_with(source, iterator_symbols, |_| {})
}

fn cursor_module_with(
    source: &str, iterator_symbols: &str, edit: impl FnOnce(&mut verum_ast::Module),
) -> verum_vbc::codegen::CodegenResult<verum_vbc::VbcModule> {
    use verum_vbc::codegen::ItemFailurePolicy;
    let providers = [
        ("base/iterator.vr", iterator_symbols),
        ("base/maybe.vr", "Maybe Maybe<T>.take"),
        ("base/memory.vr", "replace"),
    ];
    let mut units: verum_common::List<_> = providers.iter().enumerate()
        .map(|(index, (file, symbols))| selected_stdlib::source_unit(file, symbols, index)).collect();
    edit(&mut units[0]);
    units.push(verum_fast_parser::FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(100)).unwrap());
    let inputs: verum_common::List<_> = units.iter().collect();
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen.collect_unit_declarations(&inputs)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&inputs, ItemFailurePolicy::Strict)?;
    let mut module = codegen.finalize_module()?;
    module.resolve_protocol_dispatch();
    Ok(module)
}

#[test]
fn a_generic_loop_uses_the_declared_cursor_and_its_item() {
    let source = r#"module cursor_client;
mount core.base.iterator.{Iterator, once};

fn integer(value: Int) -> Int { value + 1 }
fn length(value: Text) -> Int { value.len() }
fn numbers<I: Iterator<Item=Int>>(items: I) -> Int {
    let mut total = 0;
    for value in items { total += integer(value); }
    total
}
fn texts<I>(items: I) -> Int where I: Iterator<Item=Text> {
    let mut total = 0;
    for value in items { total += length(value); }
    total
}
fn probe_cursor() -> Int {
    if numbers(once(6)) == 7 && texts(once("ab")) == 2 { 1 } else { 0 }
}
"#;
    let module = cursor_module(source, BOUNDED_CURSOR).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, decoded] {
        let entry = image.find_function_by_name("cursor_client.probe_cursor").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1));
    }
}

#[test]
fn a_foreign_iterator_or_an_unbound_parameter_cannot_authorize_a_generic_loop() {
    let source = r#"module fake_cursor;
mount core.base.maybe.Maybe;
type Iterator is protocol { type Item; fn next(&mut self) -> Maybe<Self.Item>; };
fn count<I: Iterator<Item=Int>>(items: I) -> Int {
    let mut n = 0;
    for _ in items { n += 1; }
    n
}
"#;
    for source in [source.to_owned(), source.replace("I: Iterator<Item=Int>", "I")] {
        let error = cursor_module(&source, BOUNDED_CURSOR).unwrap_err();
        assert!(error.to_string().contains("generic for-loop operand"), "{error}");
    }
}

const RANGE_CURSORS: &str = concat!(
    "Iterator Iterator#next IntoIterator IntoIterator#into_iter Range range ",
    "Iterator@Range<Int>.next IntoIterator@Range<Int>.into_iter once OnceIter Iterator@OnceIter<T>.next",
);

#[path = "iteration_cursor_cleanup/cases.rs"]
mod cursor_cleanup;

fn check_conversion(source: &str, symbols: &str, entry: &str, owner: &str, expected_heads: &[&str]) {
    check_iterator_member(source, symbols, entry, owner, expected_heads, "core.base.iterator.IntoIterator", "into_iter");
}

fn check_iterator_member(
    source: &str, symbols: &str, entry: &str, owner: &str, expected_heads: &[&str],
    protocol_name: &str, method: &str,
) {
    use verum_ast::{decl::ImplKind, pretty::format_type};
    use verum_vbc::{Instruction, module::qualify_module_name};

    let source = cursor_module(source, symbols).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).unwrap(),
    ).unwrap();
    for module in [source, wire] {
        let declared_type = |identity: &str| module.types.iter().find(|ty| {
            let origin = ty.origin_module.and_then(|id| module.get_string(id)).unwrap_or(&module.name);
            qualify_module_name(origin, module.get_string(ty.name).unwrap()) == identity
        }).unwrap();
        let protocol = declared_type(protocol_name);
        let member = protocol.variants.iter().find(|v| module.get_string(v.name) == Some(method)).unwrap();
        let rows = &declared_type(owner).protocols;
        let expected: verum_common::List<_> = expected_heads.iter().map(|head| {
            let row = rows.iter().find(|row| {
                if row.protocol.0 != protocol.id.0 { return false; }
                let decl = row.source_implementation.as_ref().unwrap().declaration().unwrap();
                matches!(decl.kind, ImplKind::Protocol { for_type, .. } if format_type(&for_type).as_str() == *head)
            }).unwrap();
            row.methods[member.tag as usize]
        }).collect();
        let id = module.find_function_by_name(entry).unwrap();
        let descriptor = module.get_function(id).unwrap();
        let code = &module.bytecode[descriptor.bytecode_offset as usize..][..descriptor.bytecode_length as usize];
        let instructions = verum_vbc::bytecode::decode_instructions(code).unwrap();
        let calls: verum_common::List<_> = instructions.iter().filter_map(|op| match op {
            Instruction::Call { func_id, .. } | Instruction::CallG { func_id, .. } if expected.contains(func_id) => Some(*func_id),
            _ => None,
        }).collect();
        assert_eq!(calls, expected);
        assert!(!instructions.iter().any(|op| matches!(op, Instruction::CallM { method_id, .. }
            if module.get_string(verum_vbc::types::StringId(*method_id)).is_some_and(|name| name.ends_with(method)))));
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(1));
    }
}

const REVERSE_CURSORS: &str =
    "DoubleEndedIterator DoubleEndedIterator#next_back DoubleEndedIterator#rev \
     DoubleEndedIterator@Range<Int>.next_back Iterator@Range<Int8>.next \
     IntoIterator@Range<Int8>.into_iter DoubleEndedIterator@Range<Int8>.next_back \
     Rev Iterator@Rev<I>.next IntoIterator@Rev<I>.into_iter";

#[test]
fn reverse_ranges_do_not_inherit_another_integer_implementation() {
    // This fixture provides forward iteration for UInt64 but only the
    // Int and Int8 receivers implement DoubleEndedIterator.
    let symbols = format!(
        "{RANGE_CURSORS} {REVERSE_CURSORS} Iterator@Range<UInt64>.next IntoIterator@Range<UInt64>.into_iter");
    let source = r#"module range_client;
mount core.base.iterator.DoubleEndedIterator;
fn unavailable(low: UInt64, high: UInt64) { (low..high).rev(); }
"#;
    let error = cursor_module(source, &symbols).unwrap_err();
    let message = error.to_string();
    assert!(message.contains("does not select a unique implementation") && message.contains("Range.rev"), "{error}");
}

#[test]
fn reverse_ranges_preserve_each_concrete_double_ended_receiver() {
    let symbols = format!("{RANGE_CURSORS} {REVERSE_CURSORS}");
    let source = r#"module range_client;
mount core.base.iterator.DoubleEndedIterator;
fn probe_reverse() -> Int {
    let mut digits = 0;
    for value in (1..5).rev() { digits = digits * 10 + value; }
    for value in ((6 as Int8)..=(7 as Int8)).rev() {
        digits = digits * 10 + (value as Int);
    }
    if digits == 432176 { 1 } else { 0 }
}
"#;
    check_iterator_member(
        source, &symbols, "range_client.probe_reverse", "core.base.iterator.Range",
        &["Range<Int>", "Range<Int8>"], "core.base.iterator.DoubleEndedIterator", "rev",
    );
}

#[test]
fn a_structural_range_and_a_range_factory_use_the_declared_conversion() {
    let source = r#"module range_client;
mount core.base.iterator.{Range, range};
fn probe_interval() -> Int {
    let mut digits = 0;
    for value in (Range { current: 1, end: 4, inclusive: false }) { digits = digits * 10 + value; }
    for value in range(4, 6) { digits = digits * 10 + value; }
    if digits == 12345 { 1 } else { 0 }
}
"#;
    check_conversion(source, RANGE_CURSORS, "range_client.probe_interval", "core.base.iterator.Range", &["Range<Int>", "Range<Int>"]);
}

#[test]
fn a_foreign_range_uses_only_its_own_iteration_implementation() {
    let common = r#"module range_client;
mount core.base.iterator.{IntoIterator, OnceIter, once};
type Range is { value: Int };
type Rival is protocol { fn into_iter(self) -> OnceIter<Int>; };
"#;
    let into = r#"implement IntoIterator for Range {
        type Item = Int;
        type IntoIter = OnceIter<Int>;
        fn into_iter(self) -> OnceIter<Int> { once(self.value) }
    }"#;
    let rival = "implement Rival for Range { fn into_iter(self) -> OnceIter<Int> { once(91) } }";
    let body = r#"fn probe_foreign() -> Int {
        let mut total = 0;
        let entry = Range { value: 7 };
        for value in entry { total += value; }
        if total == 7 { 1 } else { 0 }
    }"#;
    for (first, second) in [(into, rival), (rival, into)] {
        check_conversion(&format!("{common} {first} {second} {body}"), RANGE_CURSORS, "range_client.probe_foreign", "range_client.Range", &["Range"]);
    }
    let error = cursor_module(&format!("{common} {rival} {body}"), RANGE_CURSORS).unwrap_err();
    assert!(error.to_string().contains("no declared Iterator implementation"), "{error}");
}

#[test]
fn concrete_range_applications_call_their_own_conversion() {
    let symbols = format!("{RANGE_CURSORS} Iterator@Range<Int8>.next IntoIterator@Range<Int8>.into_iter Iterator@Range<Int16>.next IntoIterator@Range<Int16>.into_iter");
    let source = r#"module range_client;
mount core.base.iterator.Range;

fn probe_widths() -> Int {
    let first: Range<Int8> = (1 as Int8)..(3 as Int8);
    let second: Range<Int16> = (3 as Int16)..(5 as Int16);
    let mut digits = 0;
    for value in first { digits = digits * 10 + (value as Int); }
    for value in second { digits = digits * 10 + (value as Int); }
    if digits == 1234 { 1 } else { 0 }
}
"#;
    check_conversion(source, &symbols, "range_client.probe_widths", "core.base.iterator.Range", &["Range<Int8>", "Range<Int16>"]);
}

#[test]
fn concrete_cursors_keep_their_declared_step_without_opening_every_next() {
    use verum_vbc::{instruction::Instruction, reachability};
    let source = r#"module counter_client;
mount core.base.iterator.Iterator;
mount core.base.maybe.Maybe;
type Counter is { remaining: Int };
type Other is { remaining: Int };
implement Iterator for Counter {
    type Item = Int;
    fn next(&mut self) -> Maybe<Int> {
        if self.remaining == 0 { return Maybe.None; }
        self.remaining = self.remaining - 1;
        Maybe.Some(self.remaining)
    }
}
implement Iterator for Other {
    type Item = Int;
    fn next(&mut self) -> Maybe<Int> { Maybe.None }
}
fn total(items: Counter) -> Int {
    let mut sum = 0;
    for value in items { sum += value; }
    sum
}
fn probe() -> Int { total(Counter { remaining: 4 }) }
"#;
    let module = cursor_module(source, "Iterator Iterator#next").unwrap();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    for image in [module, decoded] {
        let find = |name| image.find_function_by_name(name).unwrap();
        let caller = find("counter_client.total");
        let probe = find("counter_client.probe");
        let counter = find("counter_client.Counter.next");
        let other = find("counter_client.Other.next");
        let exported = reachability::analyze_with_roots(&image, &[caller.0]).unwrap();
        assert!(!exported.called_method_names.contains("next"));

        // Published aliases are separate entry points. Isolate the loop edge
        // in a closed executable while retaining both implementations.
        let mut local = image.clone();
        local.mount_aliases.clear();
        let implicit = reachability::analyze_with_roots(&local, &[]).unwrap();
        assert!(!implicit.reachable_ids.contains(&counter.0));
        assert!(!implicit.reachable_ids.contains(&other.0));
        let reached = reachability::analyze_with_roots(&local, &[caller.0]).unwrap();
        assert!(reached.reachable_ids.contains(&counter.0));
        assert!(!reached.reachable_ids.contains(&other.0));
        assert!(!reached.called_method_names.contains("next"));

        let body = image.get_function(caller).unwrap();
        let start = body.bytecode_offset as usize;
        let mut instructions = body.instructions.clone().unwrap_or_else(|| {
            verum_vbc::bytecode::decode_instructions(&image.bytecode[start..start + body.bytecode_length as usize]).unwrap()
        });
        let step = instructions.windows(2).position(|pair| matches!(pair, [
            Instruction::BindMethodReceiver { .. }, Instruction::CallM { .. }
        ])).unwrap();
        let mut erased = local;
        instructions[step] = Instruction::Nop;
        erased.functions.iter_mut().find(|f| f.id == caller).unwrap().instructions = Some(instructions);
        let dynamic = reachability::analyze_with_roots(&erased, &[caller.0]).unwrap();
        assert!(dynamic.called_method_names.contains("next"));
        assert!(dynamic.reachable_ids.contains(&counter.0));
        assert!(dynamic.reachable_ids.contains(&other.0));

        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(6));
    }
}
