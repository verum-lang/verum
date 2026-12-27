use super::{RANGE_CURSORS, cursor_module};
use verum_common::List;
use verum_vbc::{
    Instruction, Value, VbcModule,
    bytecode::decode_instructions,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, InterpreterError, OBJECT_HEADER_SIZE},
    serialize::serialize_module,
};

const PROGRAM: &str = r#"module cursor_cleanup;
mount core.base.iterator.{Range, range};
fn empty_loop() -> Int {
    let mut seen = 0;
    for i in 1..1 { seen += 1; }
    seen
}
fn all_items() -> Int {
    let mut total = 0;
    for i in 1..=4 {
        if i == 3 { continue; }
        total += i;
    }
    total
}
fn first_break() -> Int {
    let mut digit = 0;
    for i in 5..9 { digit = i; break; }
    digit
}
fn nested_return() -> Int {
    for i in 3..6 { for j in 7..9 { return 37; } }
    0
}
fn recovered_throw() -> Int {
    try { for i in 1..3 { throw 41; } 0 } recover |code| { code }
}
fn named_place() -> Int {
    let original: Range<Int> = 1..4;
    let held = &original;
    let mut total = 0;
    for i in original { total += i; }
    total + held.end
}
fn opaque_call() -> Int {
    let mut total = 0;
    for i in range(1, 4) { total += i; }
    total
}
"#;

#[test]
fn conversion_signature_and_item_type_do_not_prove_isolation() {
    use verum_ast::decl::ImplKind;
    use verum_ast::{FileId, ItemKind, decl::ImplItemKind, pretty::format_type};
    // Keep the same declarations, protocol slots, item and field types.
    // Even an untaken branch producing a field reference must disqualify
    // the step. An observed parameter is outside the direct transfer proof.
    for (slot, replacement) in [
        (
            "into_iter",
            r#"implement IntoIterator for Range<Int> {
            fn into_iter(self) -> Range<Int> { let observed = self.end; self }
        }"#,
        ),
        (
            "next",
            r#"implement Iterator for Range<Int> {
            fn next(&mut self) -> Maybe<Int> {
                if self.inclusive { let saved = &self.current; Maybe.Some(*saved) }
                else { Maybe.None }
            }
        }"#,
        ),
    ] {
        let parsed = verum_fast_parser::FastParser::new()
            .parse_module_str(replacement, FileId::new(101))
            .unwrap();
        let body = parsed
            .items
            .iter()
            .find_map(|item| {
                let ItemKind::Impl(decl) = &item.kind else {
                    return None;
                };
                decl.items.iter().find_map(|entry| match &entry.kind {
                    ImplItemKind::Function(f) => f.body.clone(),
                    _ => None,
                })
            })
            .unwrap();
        let module = super::cursor_module_with(
            "module cursor_cleanup; fn probe() -> Int { for i in 1..1 { return i; } 0 }",
            RANGE_CURSORS,
            |unit| {
                let mut replaced = 0;
                for item in &mut unit.items {
                    let ItemKind::Impl(decl) = &mut item.kind else {
                        continue;
                    };
                    let ImplKind::Protocol { for_type, .. } = &decl.kind else {
                        continue;
                    };
                    if format_type(for_type).as_str() != "Range<Int>" {
                        continue;
                    }
                    for entry in &mut decl.items {
                        if let ImplItemKind::Function(f) = &mut entry.kind
                            && f.name.as_str() == slot
                        {
                            f.body = Some(body.clone());
                            replaced += 1;
                        }
                    }
                }
                assert_eq!(replaced, 1);
            },
        )
        .unwrap();
        check_edges(&module, "cursor_cleanup.probe", &[1], false);
    }
}

fn images() -> [VbcModule; 2] {
    let original = cursor_module(PROGRAM, RANGE_CURSORS).unwrap();
    let decoded = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    [original, decoded]
}

#[test]
fn the_bound_step_survives_an_unrelated_next_and_an_early_inner_exit() {
    let source = r#"module cursor_client;
mount core.base.iterator.Range;
mount core.base.maybe.Maybe;
type Rival is protocol { fn next(&mut self) -> Maybe<Int>; };
implement Rival for Range<Int> {
    fn next(&mut self) -> Maybe<Int> {
        let saved = &self.current;
        if *saved == 0 { Maybe.Some(0) } else { Maybe.None }
    }
}
fn visit() -> Int {
    let mut total = 0;
    for i in 1..4 {
        for j in 5..7 { total += j; break; }
        if i == 2 { continue; }
        total += i;
    }
    total
}
"#;
    let original = cursor_module(source, RANGE_CURSORS).unwrap();
    let decoded = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for module in [original, decoded] {
        check_edges(&module, "cursor_client.visit", &[2, 2], true);
        let entry = module.find_function_by_name("cursor_client.visit").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(19));
    }
}

fn check_edges(module: &VbcModule, name: &str, expected: &[usize], typed: bool) {
    let id = module.find_function_by_name(name).unwrap();
    let function = module.get_function(id).unwrap();
    let body =
        &module.bytecode[function.bytecode_offset as usize..][..function.bytecode_length as usize];
    let code = decode_instructions(body).unwrap();
    let cursors: List<_> = code
        .windows(2)
        .filter_map(|pair| match pair {
            [
                Instruction::BindMethodReceiver { type_ref },
                Instruction::CallM { receiver, .. },
            ] => Some((*receiver, type_ref)),
            _ => None,
        })
        .collect();
    assert_eq!(cursors.len(), expected.len(), "{name}: {code:?}");
    for ((owner, ty), &count) in cursors.into_iter().zip(expected) {
        let typed_count = code.iter().filter(|op|
            matches!(op, Instruction::DropTyped { src, type_ref } if *src == owner && type_ref == ty)
        ).count();
        assert_eq!(typed_count, count, "{name}: {code:?}");
        assert_eq!(
            code.iter()
                .any(|op| matches!(op, Instruction::DropRef { src } if *src == owner)),
            !typed,
            "{name}: {code:?}"
        );
    }
}

#[test]
fn normal_early_and_exceptional_exits_use_the_same_binding_and_type() {
    for module in images() {
        for (name, count) in [
            ("cursor_cleanup.empty_loop", &[2][..]),
            ("cursor_cleanup.all_items", &[2][..]),
            ("cursor_cleanup.first_break", &[2][..]),
            ("cursor_cleanup.nested_return", &[3, 3][..]),
            ("cursor_cleanup.recovered_throw", &[2][..]),
        ] {
            check_edges(&module, name, count, true);
        }
        for name in ["cursor_cleanup.named_place", "cursor_cleanup.opaque_call"] {
            check_edges(&module, name, &[1], false);
        }
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        for (name, expected) in [
            ("cursor_cleanup.all_items", 7),
            ("cursor_cleanup.named_place", 10),
            ("cursor_cleanup.opaque_call", 6),
        ] {
            let entry = vm.state.module.find_function_by_name(name).unwrap();
            assert_eq!(
                vm.execute_function(entry).unwrap().try_as_i64(),
                Some(expected),
                "{name}"
            );
        }
    }
}

#[test]
fn repeated_exits_leave_no_record_shell_even_if_step_results_are_retained() {
    // An empty loop produces only nullary step results. Each of the other
    // cases exits on the first item, so all its step results are unary.
    // No other source aggregate is created. Count any retained step results
    // separately rather than relying on a particular variant optimization.
    for module in images() {
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        for (name, expected, arity) in [
            ("cursor_cleanup.empty_loop", 0, 0),
            ("cursor_cleanup.first_break", 5, 1),
            ("cursor_cleanup.nested_return", 37, 1),
            ("cursor_cleanup.recovered_throw", 41, 1),
        ] {
            let entry = vm.state.module.find_function_by_name(name).unwrap();
            let bytes = vm.state.heap.allocated();
            let objects = vm.state.heap.object_count();
            let collections = vm.state.heap.stats().collections;
            for _ in 0..32 {
                assert_eq!(
                    vm.execute_function(entry).unwrap().try_as_i64(),
                    Some(expected),
                    "{name}"
                );
                let retained = vm.state.heap.object_count() - objects;
                assert_eq!(
                    vm.state.heap.allocated() - bytes,
                    retained * (OBJECT_HEADER_SIZE + 8 + arity * size_of::<Value>()),
                    "{name}"
                );
            }
            assert_eq!(vm.state.heap.stats().collections, collections);
        }
    }
}

#[test]
fn normal_cursor_cleanup_charges_the_record_walk_and_free() {
    for (module, limit) in images().into_iter().zip([4, 5]) {
        let entry = module
            .find_function_by_name("cursor_cleanup.empty_loop")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.state.config.typed_copy_limits.max_work = limit;
        let result = vm.execute_function(entry);
        if limit == 4 {
            assert!(
                matches!(result, Err(InterpreterError::InvalidOperand { message })
                if message == "typed destruction exceeds its runtime work budget")
            );
        } else {
            assert_eq!(result.unwrap().try_as_i64(), Some(0));
        }
    }
}
