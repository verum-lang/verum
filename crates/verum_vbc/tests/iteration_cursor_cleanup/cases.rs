use super::{RANGE_CURSORS, cursor_module};
use verum_common::List;
use verum_vbc::{
    Instruction, Value, VbcModule,
    bytecode::decode_instructions,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, InterpreterError, OBJECT_HEADER_SIZE},
    serialize::serialize_module,
};

// Exercise the declared cursor and its cleanup independently of scalar
// lowering for literal Int ranges. Keep both record and factory producers.
const PROGRAM: &str = r#"module cursor_cleanup;
mount core.base.iterator.{Range, range};
fn empty_loop() -> Int {
    let mut seen = 0;
    for i in (Range { current: 1, end: 1, inclusive: false }) { seen += 1; }
    seen
}
fn all_items() -> Int {
    let mut total = 0;
    for i in (Range { current: 1, end: 4, inclusive: true }) {
        if i == 3 { continue; }
        total += i;
    }
    total
}
fn first_break() -> Int {
    let mut digit = 0;
    for i in (Range { current: 5, end: 9, inclusive: false }) { digit = i; break; }
    digit
}
fn nested_return() -> Int {
    for i in (Range { current: 3, end: 6, inclusive: false }) {
        for j in (Range { current: 7, end: 9, inclusive: false }) { return 37; }
    }
    0
}
fn recovered_throw() -> Int {
    try { for i in (Range { current: 1, end: 3, inclusive: false }) { throw 41; } 0 } recover |code| { code }
}
fn named_place() -> Int {
    let original: Range<Int> = 1..4;
    let held = &original;
    let mut total = 0;
    for i in original { total += i; }
    total + held.end
}
fn factory_loop() -> Int {
    let mut total = 0;
    for i in range(1, 4) { total += i; }
    total
}
fn factory_return() -> Int {
    for i in range(3, 5) { return i; }
    0
}
fn factory_throw() -> Int {
    try { for i in range(1, 3) { throw 41; } 0 } recover |code| { code }
}
fn indirect() -> Range<Int> { range(1, 4) }
fn opaque_call() -> Int {
    let mut total = 0;
    for i in indirect() { total += i; }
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
            r#"module cursor_cleanup;
            mount core.base.iterator.Range;
            fn probe() -> Int {
                for i in (Range { current: 1, end: 1, inclusive: false }) { return i; }
                0
            }"#,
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
fn a_consuming_call_leaves_no_copy_of_the_retired_cursor_in_the_frame() {
    use verum_vbc::{
        bytecode::decode_instruction,
        instruction::Reg,
        interpreter::{DebugControl, DebugRunOutcome, dispatch_loop_debug},
    };

    // Inspect the frame immediately after DropTyped, before any subsequent
    // allocation can recycle this address. A byte count alone misses a dead
    // argument slot that still looks like the owner of a later allocation.
    for module in images() {
        let module = std::sync::Arc::new(module);
        for (name, expected) in [
            ("cursor_cleanup.empty_loop", 0),
            ("cursor_cleanup.all_items", 7),
            ("cursor_cleanup.first_break", 5),
            ("cursor_cleanup.recovered_throw", 41),
            ("cursor_cleanup.factory_loop", 6),
            ("cursor_cleanup.factory_return", 3),
            ("cursor_cleanup.factory_throw", 41),
        ] {
            let entry = module.find_function_by_name(name).unwrap();
            let descriptor = module.get_function(entry).unwrap();
            let count = descriptor.register_count;
            let body = &module.bytecode[descriptor.bytecode_offset as usize..]
                [..descriptor.bytecode_length as usize];
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            vm.state
                .call_stack
                .push_frame(entry, count, 0, Reg(0))
                .unwrap();
            vm.state.registers.push_frame(count);
            let mut argument = None;
            let mut retiring = false;
            let mut checked = false;
            let result = dispatch_loop_debug(&mut vm.state, |state, id, pc| {
                if id != entry {
                    return DebugControl::Continue;
                }
                if retiring {
                    let owner: Value = argument.unwrap();
                    assert!(!state.heap.contains(owner.as_ptr()), "{name}");
                    for index in 0..count {
                        assert_ne!(
                            state.get_reg(Reg(index)).to_bits(),
                            owner.to_bits(),
                            "{name} retained a dead argument in r{index}"
                        );
                    }
                    retiring = false;
                    checked = true;
                }
                let mut offset = pc as usize;
                match decode_instruction(body, &mut offset).unwrap() {
                    Instruction::Call { args, .. } if argument.is_none() && args.count == 1 => {
                        let value = state.get_reg(args.start);
                        assert!(value.is_regular_ptr() && state.heap.contains(value.as_ptr()));
                        argument = Some(value);
                    }
                    Instruction::DropTyped { src, .. } if Some(state.get_reg(src)) == argument => {
                        retiring = true;
                    }
                    _ => {}
                }
                DebugControl::Continue
            })
            .unwrap();
            assert!(checked && !retiring, "{name} did not retire the argument");
            assert!(
                matches!(result, DebugRunOutcome::Terminated(v) if v.try_as_i64() == Some(expected))
            );
        }
    }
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
    for i in (Range { current: 1, end: 4, inclusive: false }) {
        for j in (Range { current: 5, end: 7, inclusive: false }) { total += j; break; }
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
            ("cursor_cleanup.factory_loop", &[2][..]),
            ("cursor_cleanup.factory_return", &[3][..]),
            ("cursor_cleanup.factory_throw", &[2][..]),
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
            ("cursor_cleanup.factory_return", 3, 1),
            ("cursor_cleanup.factory_throw", 41, 1),
        ] {
            let entry = vm.state.module.find_function_by_name(name).unwrap();
            let bytes = vm.state.heap.allocated();
            let objects = vm.state.heap.object_count();
            let issued = vm.state.heap.stats().total_allocs;
            let freed = vm.state.heap.stats().total_frees;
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
            let stats = vm.state.heap.stats();
            assert_eq!(
                (stats.total_allocs - issued) - (stats.total_frees - freed),
                (vm.state.heap.object_count() - objects) as u64,
                "{name}"
            );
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

#[test]
fn direct_integer_loops_skip_cursor_storage_even_with_conversions_in_scope() {
    let source = r#"module cursor_cleanup;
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
"#;
    let original = cursor_module(source, RANGE_CURSORS).unwrap();
    let decoded = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for module in [original, decoded] {
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        for (name, expected) in [
            ("cursor_cleanup.empty_loop", 0),
            ("cursor_cleanup.all_items", 7),
            ("cursor_cleanup.first_break", 5),
            ("cursor_cleanup.nested_return", 37),
            ("cursor_cleanup.recovered_throw", 41),
        ] {
            let entry = vm.state.module.find_function_by_name(name).unwrap();
            let f = vm.state.module.get_function(entry).unwrap();
            let start = f.bytecode_offset as usize;
            let code = &vm.state.module.bytecode[start..][..f.bytecode_length as usize];
            for op in decode_instructions(code).unwrap() {
                assert!(
                    !matches!(
                        op,
                        Instruction::New { .. }
                            | Instruction::IterNew { .. }
                            | Instruction::IterNext { .. }
                            | Instruction::Call { .. }
                            | Instruction::CallM { .. }
                    ),
                    "{name}: {op:?}"
                );
            }
            let before = vm.state.heap.stats().total_allocs;
            for _ in 0..32 {
                assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(expected), "{name}");
            }
            assert_eq!(vm.state.heap.stats().total_allocs, before, "{name}");
        }
    }
}
