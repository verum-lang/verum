//! Missing operation evidence must never manufacture a pure callable.
#[path = "support/callable_diagnostics.rs"]
mod callable_diagnostics;
use callable_diagnostics::{assert_open_callback_rejected, errors};
use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{Type, TypeChecker};

#[test]
fn erasing_text_requires_exclusive_access_and_returns_its_receipt_status() {
    let accepted = errors(r#"
        @intrinsic("text_try_zero_owned") fn renamed(text: &mut Text) -> Bool;
        fn erase(text: &mut Text) -> Bool { @intrinsic("text_try_zero_owned", text) }
    "#);
    assert!(accepted.is_empty(), "{accepted:?}");
    for (parameters, call, result) in [
        ("text: &Text", "text", "Bool"),
        ("number: &mut Int", "number", "Bool"),
        ("text: Text", "text", "Bool"),
        ("text: &mut Text", "text", "Int"),
        ("text: &mut Text", "text, text", "Bool"),
    ] {
        let source = format!(r#"fn erase({parameters}) -> {result} {{ @intrinsic("text_try_zero_owned", {call}) }}"#);
        assert!(!errors(&source).is_empty(), "{source}");
    }
    for (params, result) in [("&Text", "Bool"), ("&mut Int", "Bool"), ("&mut Text", "Int")] {
        let source = format!(r#"@intrinsic("text_try_zero_owned") fn renamed(text: {params}) -> {result};"#);
        assert!(errors(&source).iter().any(|message| message.contains("fn(&mut Text) -> Bool")), "{source}");
    }
    let pure = errors(r#"
        @intrinsic("text_try_zero_owned") pure fn renamed(text: &mut Text) -> Bool;
        pure fn erase(text: &mut Text) -> Bool { renamed(text) }
    "#);
    assert!(pure.iter().any(|message| message.contains("ImpurePureFunction")), "{pure:?}");
}

#[test]
fn reserved_text_append_requires_two_borrows_and_a_synchronous_unit_result() {
    let accepted = errors(r#"
        @intrinsic("text_append_reserved") fn join_bytes(target: &mut Text, source: &Text);
        fn add(target: &mut Text, source: &Text) {
            @intrinsic("text_append_reserved", target, source);
            join_bytes(target, source);
        }
    "#);
    assert!(accepted.is_empty(), "{accepted:?}");
    for signature in [
        "fn wrong(target: &Text, source: &Text)",
        "fn wrong(target: &mut Text, source: &mut Text)",
        "fn wrong(target: &mut Text, source: &Int)",
        "fn wrong(target: &mut Text, source: &Text) -> Bool",
        "async fn wrong(target: &mut Text, source: &Text)",
        "fn wrong(target: &mut Text)",
    ] {
        let source = format!(r#"@intrinsic("text_append_reserved") {signature};"#);
        assert!(!errors(&source).is_empty(), "{source}");
    }
    for arguments in ["target", "source, target", "target, number", "target, source, source"] {
        let source = format!(r#"
            fn wrong(target: &mut Text, source: &Text, number: &Int) {{
                @intrinsic("text_append_reserved", {arguments});
            }}
        "#);
        assert!(!errors(&source).is_empty(), "{source}");
    }
    let rejected = errors(r#"
        @intrinsic("text_append_reserved") pure fn renamed(target: &mut Text, source: &Text);
        pure fn add(target: &mut Text, source: &Text) { renamed(target, source); }
    "#);
    assert!(rejected.iter().any(|message| message.contains("ImpurePureFunction")), "{rejected:?}");
}

#[test]
fn recording_checks_the_operand_and_exposes_only_its_declared_result() {
    let accepted = errors(r#"
        fn record<T>(value: T) -> Int {
            @vbc(GRAD_BEGIN, value);
            @vbc(GRAD_END, value)
        }
        fn scalar() -> fn(Float) -> Float {
            |value:Float| {
                @vbc(GRAD_BEGIN, value);
                let primal = value * value;
                let tape = @vbc(GRAD_END, primal);
                @vbc(GRAD_BACKWARD, tape, 1.0)
            }
        }
    "#);
    assert!(accepted.is_empty(), "{accepted:?}");
    for (source, reason) in [
        ("fn bad(x:Float)->Int { @vbc(GRAD_BEGIN, x) }", "Mismatch"),
        ("fn bad(x:Float)->Bool { @vbc(GRAD_END, x) }", "Mismatch"),
        ("fn bad(x:Float) { @vbc(GRAD_BEGIN, x, x); }", "expects 1 argument"),
        ("fn bad()->Int { @vbc(GRAD_END, missing) }", "missing"),
        ("async fn later()->Float {1.0} fn bad()->fn(Float)->Float {
            |x:Float| { @vbc(GRAD_BEGIN,x); later() } }", "excludes {Async}"),
    ] {
        let rejected = errors(source);
        assert!(rejected.iter().any(|error| error.contains(reason)), "{source}: {rejected:?}");
    }
}

#[test]
fn heap_storage_uses_the_declared_raw_pointee_for_reads_and_writes() {
    let source = r#"
        fn roundtrip<T>(p: &unsafe mut T, value: T) -> T {
            unsafe {
                @intrinsic("heap_slot_init", p, value);
                @intrinsic("heap_slot_take", p)
            }
        }
        fn borrowed<T>(p: &unsafe T) -> &T { unsafe { @intrinsic("heap_slot_ref", p) } }
        fn writable<T>(p: &unsafe mut T) -> &mut T { unsafe { @intrinsic("heap_slot_mut", p) } }
    "#;
    let accepted = errors(source);
    assert!(accepted.is_empty(), "{accepted:?}");
    for (source, reason) in [
        (r#"fn read(p: &unsafe mut Int) -> Int { @intrinsic("heap_slot_take", p) }"#, "requires unsafe"),
        (r#"fn read(p: &unsafe Int) -> Int { unsafe { @intrinsic("heap_slot_take", p) } }"#, "mutable raw pointer"),
        (r#"fn read(p: &mut Int) -> Int { unsafe { @intrinsic("heap_slot_take", p) } }"#, "mutable raw pointer"),
        (r#"fn write(p: &unsafe Int) { unsafe { @intrinsic("heap_slot_mut", p); } }"#, "mutable raw pointer"),
        (r#"fn read(p: &unsafe mut Int) -> Text { unsafe { @intrinsic("heap_slot_take", p) } }"#, "Mismatch"),
        (r#"fn store(p: &unsafe mut Int) { unsafe { @intrinsic("heap_slot_init", p, true); } }"#, "expected 'Int', found 'Bool'"),
    ] {
        let rejected = errors(source);
        assert!(rejected.iter().any(|error| error.contains(reason)), "{source}: {rejected:?}");
    }
}

#[test]
fn raw_syscall_words_have_a_checked_type_without_result_context() {
    for mode in 0..=6 {
        let words = ", 0".repeat(mode + 1);
        for source in [
            format!(r#"@intrinsic("syscall{mode}"{words})"#),
            format!("@vbc(syscall{mode}{words})"),
        ] {
            let mut checker = TypeChecker::new();
            checker.register_builtins();
            let expression = Parser::new(&source).parse_expr().unwrap();
            assert_eq!(checker.synth_expr(&expression).unwrap().ty, Type::Int, "{source}");
        }
    }
    for (source, reason) in [
        (r#"fn bad() { @intrinsic("syscall0", 1, 2); }"#, "requires 1 operand of type `Int` after the selector, found 2"),
        ("fn bad() { @vbc(syscall1, 1); }", "requires 2 operands of type `Int` after the selector, found 1"),
        (r#"fn bad() { @intrinsic("syscall1", 1, false); }"#, "fixed representation"),
        ("fn bad() { @vbc(syscall0, missing); }", "missing"),
        ("fn bad() -> Bool { @vbc(syscall0, 1) }", "operation returns"),
        (r#"@intrinsic("syscall1") fn bad(x: Int, y: Bool) -> Int;"#, "syscall1 requires"),
    ] {
        let got = errors(source);
        assert!(got.iter().any(|msg| msg.contains(reason)), "{source}: {got:?}");
    }
}

#[test]
fn a_checked_intrinsic_body_cannot_invent_purity() {
    for source in [
        "pure fn probe(number: Int) -> Int { @intrinsic(\"syscall0\", number) }",
        "fn invoke(number: Int) -> Int { @intrinsic(\"syscall0\", number) }
         pure fn probe(number: Int) -> Int { invoke(number) }",
    ] {
        let rejected = errors(source);
        assert!(
            rejected
                .iter()
                .any(|error| error.contains("ImpurePureFunction")),
            "accepted an unproved operation footprint: {source}: {rejected:?}"
        );
    }
}

#[test]
fn an_unrestricted_body_can_still_use_an_intrinsic() {
    let source = "fn invoke(number: Int) -> Int { @intrinsic(\"syscall0\", number) }
        fn probe(number: Int) -> Int { invoke(number) }";
    let accepted = errors(source);
    assert!(accepted.is_empty(), "{accepted:?}");
}

#[test]
fn unknown_intrinsic_properties_do_not_satisfy_a_callback_bound() {
    use verum_vbc::{
        intrinsics::{lookup_intrinsic, registry::IntrinsicCallBound},
        types::TypeId,
    };

    // These are type-checking fixtures only. Both operations have a registered
    // (Int) -> Int surface. Guard the distinction used by the source graph,
    // destructor, and default-argument tests against future registry changes.
    for (operation, bound) in [
        ("syscall0", IntrinsicCallBound::Synchronous),
        ("GPU_SET_DEVICE", IntrinsicCallBound::Unknown),
    ] {
        let target = lookup_intrinsic(operation).expect("registered operation").intrinsic;
        assert_eq!((target.param_count, target.return_count), (1, 1), "{operation}");
        assert_eq!(target.call_bound_for_operands(&[TypeId::INT]), bound, "{operation}");
        let declaration = format!(
            r#"fn invoke(number: Int) -> Int {{ @intrinsic("{operation}", number) }}"#
        );
        let accepted = errors(&declaration);
        assert!(accepted.is_empty(), "{operation}: {accepted:?}");
        let source = format!("{declaration} static mut CALLBACK: fn(Int) -> Int = invoke;");
        if bound == IntrinsicCallBound::Unknown {
            assert_open_callback_rejected(&source, "invoke", List::from_single(Type::Int));
        } else {
            let accepted = errors(&source);
            assert!(accepted.is_empty(), "{operation}: {accepted:?}");
        }
    }
}

#[test]
fn byte_fold_accepts_a_synchronous_handler_but_cannot_close_an_async_call() {
    let source = r#"
        async fn later(n: Int) -> Int { n }
        static mut LATER: async fn(Int) -> Int = later;
        fn handler(seed: Int) -> Int {
            let start = seed;
            @intrinsic("fxhash_bytes", start, b"payload")
        }
        fn register(h: fn(Int) -> Int) -> Int { h(11) }
        fn probe() -> Int { register(handler) }
    "#;
    let accepted = errors(source);
    assert!(accepted.is_empty(), "{accepted:?}");
    let open = source.replace("let start = seed;", "let start = unsafe { LATER(seed) };");
    assert_open_callback_rejected(&open, "handler", List::from_single(Type::Int));
}

#[test]
fn process_environment_reads_satisfy_synchronous_callbacks_without_proving_purity() {
    let declarations = r#"
        type Maybe<T> is None | Some(T);
        fn read(key: &[Byte]) -> Maybe<Text> { @intrinsic("get_env_impl", key) }
        fn invoke<F: fn() -> Maybe<Text>>(callback: F) -> Maybe<Text> { callback() }
    "#;
    let accepted = errors(&format!(
        "{declarations} fn lookup(key: &[Byte]) -> Maybe<Text> {{ invoke(|| read(key)) }}"
    ));
    assert!(accepted.is_empty(), "{accepted:?}");

    let impure = errors(&format!(
        "{declarations} pure fn lookup(key: &[Byte]) -> Maybe<Text> {{ read(key) }}"
    ));
    assert!(
        impure.iter().any(|error| error.contains("ImpurePureFunction")),
        "{impure:?}"
    );

    let open = errors(&format!(
        "{declarations} fn lookup(key: &[Byte], next: async fn() -> Maybe<Text>) -> Maybe<Text> {{
            invoke(|| {{ read(key); next() }})
        }}"
    ));
    assert!(
        open.iter().any(|error| error.contains("excludes {Async}") && error.contains("unrestricted")),
        "{open:?}"
    );
}

#[test]
fn registered_constants_satisfy_meta_purity() {
    for source in [
        "meta fn mode() -> Bool { @intrinsic(\"is_debug\") }",
        "meta fn width() -> UInt32 { @intrinsic(\"target_pointer_width\") }",
        "meta fn infinity() -> Float { @intrinsic(\"f64_infinity\") }",
        "fn mode() -> Bool { @intrinsic(\"is_debug\") }
         pure fn probe() -> Bool { mode() }",
        "fn mode() -> Bool { @intrinsic(\"is_debug\") }
         static mut CALLBACK: fn() -> Bool = mode;",
    ] {
        let accepted = errors(source);
        assert!(accepted.is_empty(), "{source}: {accepted:?}");
    }
}

#[test]
fn registered_target_queries_satisfy_meta_purity() {
    for source in [
        "meta fn target_has_atomic<T>() -> Bool { @intrinsic(\"target_has_atomic\", T) }",
        "meta fn target_has_feature(name: Text) -> Bool { @intrinsic(\"target_has_feature\", name) }",
    ] {
        let accepted = errors(source);
        assert!(accepted.is_empty(), "{source}: {accepted:?}");
    }
}

#[test]
fn registered_layout_queries_satisfy_meta_purity() {
    for name in ["size_of", "align_of", "stride_of", "bits_of", "type_id"] {
        let source = format!("meta fn probe<T>() -> USize {{ @intrinsic(\"{name}\", T) }}");
        let accepted = errors(&source);
        assert!(accepted.is_empty(), "{source}: {accepted:?}");
    }
}

#[test]
fn retired_reflection_functions_require_an_actual_declaration() {
    for name in ["size_of", "align_of", "stride_of", "bits_of", "type_id", "type_name"] {
        for call in [format!("{name}<Int>()"), format!("{name}(Int)")] {
            let rejected = errors(&format!("fn probe() {{ let value = {call}; }}"));
            assert!(rejected.iter().any(|error| error.contains(name)), "ambient {call} was accepted: {rejected:?}");
        }
        let source = format!("fn {name}(value: Int) -> Int {{ value + 1 }} fn probe() -> Int {{ {name}(72) }}");
        let accepted = errors(&source);
        assert!(accepted.is_empty(), "{name} declaration was intercepted: {accepted:?}");
        let rejected = errors(&source.replace(&format!("{name}(72)"), &format!("{name}(72, 1)")));
        assert!(!rejected.is_empty(), "{name} acquired a variadic builtin contract");
    }
    for name in ["size_of", "align_of", "type_id", "type_name"] {
        assert!(!errors(&format!("fn probe() {{ let value = @{name}(Bool); }}")).is_empty(), "@{name} accepted an obsolete query");
    }
}

#[test]
fn identity_surfaces_infer_the_same_unsigned_carrier() {
    for source in ["Int.id", "@intrinsic(\"type_id\", Int)", "@vbc(TYPE_ID, Int)"] {
        let expression = Parser::new(source).parse_expr().unwrap();
        let mut checker = TypeChecker::new();
        checker.register_builtins();
        assert_eq!(checker.synth_expr(&expression).unwrap().ty, verum_types::Type::uint64(), "{source}");
    }
    assert!(errors("meta fn identity<T>() -> UInt64 { @vbc(TYPE_ID, T) }").is_empty());
    assert!(errors("meta fn unsound<T>() -> UInt64 { @vbc(NO_SUCH_TYPE_QUERY, T) }")
        .iter().any(|error| error.contains("InvalidVbcOperation") && error.contains("NO_SUCH_TYPE_QUERY")));
}

#[test]
fn inspection_result_and_purity_follow_the_selected_operation() {
    let alignment = errors("meta fn min_align() -> USize { UInt8.alignment as USize }");
    assert!(alignment.is_empty(), "{alignment:?}");
    for (operation, result) in [("type_name", "Text"), ("needs_drop", "Bool")] {
        for body in [format!("@intrinsic(\"{operation}\", T)"), format!("@vbc({}, T)", operation.to_uppercase())] {
            let source = format!("meta fn probe<T>() -> {result} {{ {body} }}");
            let accepted = errors(&source);
            assert!(accepted.is_empty(), "{source}: {accepted:?}");
        }
    }
    assert!(errors("meta fn wrong<T>() -> Bool { @intrinsic(\"type_name\", T) }")
        .iter().any(|error| error.contains("Mismatch")));
}

#[test]
fn runtime_and_unknown_operations_do_not_acquire_constant_contracts() {
    for source in [
        "meta fn probe(number: Int) -> Int { @intrinsic(\"syscall0\", number) }",
        "meta fn probe() -> Int { @intrinsic(\"num_cpus\") }",
        "meta fn probe() -> Bool { @intrinsic(\"unregistered_constant\") }",
        // Even a registered constant must retain evaluation of its operands.
        "fn work() -> Int { @intrinsic(\"syscall0\", 1) }
         pure fn probe() -> Bool { @intrinsic(\"is_debug\", work()) }",
    ] {
        let rejected = errors(source);
        assert!(
            rejected.iter().any(|error| error.contains("ImpureMetaFunction")
                || error.contains("ImpurePureFunction")),
            "operation acquired an unproved constant contract: {source}: {rejected:?}"
        );
    }
}

#[test]
fn exchanging_an_owned_value_is_a_synchronous_mutation() {
    let declarations = r#"
        fn exchange(cell: &mut Int, value: Int) -> Int { @intrinsic("replace", cell, value) }
        fn invoke(cell: &mut Int, value: Int, callback: fn(&mut Int, Int) -> Int) -> Int {
            callback(cell, value)
        }
    "#;
    let accepted = errors(&format!("{declarations} fn use_cell(cell: &mut Int) -> Int {{ invoke(cell, 37, exchange) }}"));
    assert!(accepted.is_empty(), "{accepted:?}");
    let impure = errors(&format!("{declarations} pure fn use_cell(cell: &mut Int) -> Int {{ exchange(cell, 37) }}"));
    assert!(impure.iter().any(|error| error.contains("ImpurePureFunction")), "{impure:?}");
}

#[test]
fn futex_wait_and_wake_are_synchronous_operations_on_the_calling_thread() {
    for (name, parameters, arguments) in [
        ("futex_wait", ", expected: UInt32, timeout: UInt64", ", 0_u32, 1_u64"),
        ("futex_wake", ", count: UInt32", ", 1_u32"),
        ("futex_wake_one", "", ""),
        ("futex_wake_all", "", ""),
    ] {
        let declarations = format!(r#"
            @intrinsic("{name}") fn operation(address: *const UInt32{parameters}) -> Int32;
            fn worker(address: *const UInt32) -> Int32 {{ operation(address{arguments}) }}
            fn invoke<F: fn() -> Int32>(callback: F) -> Int32 {{ callback() }}
        "#);
        let accepted = errors(&format!(
            "{declarations} static mut CALLBACK: fn(*const UInt32) -> Int32 = worker;"
        ));
        assert!(accepted.is_empty(), "{name}: {accepted:?}");
        let impure = errors(&format!(
            "{declarations} pure fn read(address: *const UInt32) -> Int32 {{ worker(address) }}"
        ));
        assert!(impure.iter().any(|error| error.contains("ImpurePureFunction")), "{name}: {impure:?}");
        let suspending = errors(&format!(r#"{declarations}
            fn use_worker(address: *const UInt32, next: async fn() -> Int32) -> Int32 {{
                invoke(|| {{ let _ = worker(address); next() }})
            }}"#));
        assert!(suspending.iter().any(|error| {
            error.contains("excludes {Async}") && error.contains("unrestricted")
        }), "{name}: {suspending:?}");
    }
}

#[test]
fn direct_replace_intrinsic_applies_checked_slot_write_and_payload_provenance() {
    let decls = r#"
        type Cell<T> is Vacant | Occupied(T);
        type Pair is { public left: &Int, public right: &Int };
        type affine Token is { id: Int };
    "#;

    // Positive controls: external reference installed into incoming slot,
    // old slot payload returned with its original lifetime, and disjoint
    // sibling borrow preserved across direct @intrinsic("replace", ...).
    for source in [
        "fn install_external(slot: &mut Cell<&Int>, external: &Int) -> Cell<&Int> {
            @intrinsic(\"replace\", slot, Cell.Occupied(external))
        }",
        "fn extract_old(input: &Int, replacement: &Int) -> &Int {
            let short = 9;
            let mut pair = Pair { left: input, right: &short };
            @intrinsic(\"replace\", &mut pair.left, replacement)
        }",
        "fn move_affine_once(slot: &mut Token, next: Token) -> Token {
            @intrinsic(\"replace\", slot, next)
        }",
    ] {
        let accepted = errors(&format!("{decls}\n{source}"));
        assert!(accepted.is_empty(), "expected direct replace positive to pass: {source}: {accepted:?}");
    }

    // Negative controls: short local loan written into incoming slot,
    // returning old payload holding a local borrow, affine reuse after move,
    // shared reference instead of exclusive slot, wrong replacement type,
    // and wrong arity.
    for (label, source, expected_fragment) in [
        (
            "local_loan_into_incoming_maybe",
            "fn bad(slot: &mut Cell<&Int>) {
                let local = 17;
                let _ = @intrinsic(\"replace\", slot, Cell.Occupied(&local));
            }",
            "does not live long enough",
        ),
        (
            "local_loan_into_incoming_ref",
            "fn bad(slot: &mut &Int) {
                let local = 5;
                let _ = @intrinsic(\"replace\", slot, &local);
            }",
            "does not live long enough",
        ),
        (
            "returned_old_payload_borrows_local",
            "fn bad(replacement: &Int) -> &Int {
                let local = 4;
                let mut stored: &Int = &local;
                @intrinsic(\"replace\", &mut stored, replacement)
            }",
            "DanglingReference",
        ),
        (
            "affine_replacement_reused_after_replace",
            "fn bad(slot: &mut Token, next: Token) -> Int {
                let _ = @intrinsic(\"replace\", slot, next);
                next.id
            }",
            "MovedValueUsed",
        ),
        (
            "shared_reference_cannot_be_replaced",
            "fn bad(slot: &Int) -> Int {
                @intrinsic(\"replace\", slot, 2)
            }",
            "exclusive reference",
        ),
        (
            "mismatched_replacement_type",
            "fn bad(slot: &mut Int) -> Int {
                @intrinsic(\"replace\", slot, true)
            }",
            "mismatch",
        ),
        (
            "wrong_arity",
            "fn bad(slot: &mut Int) -> Int {
                @intrinsic(\"replace\", slot)
            }",
            "WrongArgCount",
        ),
    ] {
        let rejected = errors(&format!("{decls}\n{source}"));
        assert!(
            rejected
                .iter()
                .any(|error| error.to_lowercase().contains(&expected_fragment.to_lowercase())),
            "{label}: expected diagnostic containing `{expected_fragment}`, got: {rejected:?}"
        );
    }
}

#[test]
fn unresolved_vbc_selector_is_a_local_type_error_before_codegen() {
    for (selector, hint) in [
        ("TENSOR_REDUCE_AL", "TENSOR_REDUCE_ALL"),
        ("SUM", "TENSOR_GET_SCALAR"),
        ("NO_SUCH_TYPE_QUERY", "registered"),
    ] {
        let source = format!("@vbc({selector}, 1)");
        let expression = Parser::new(&source).parse_expr().unwrap();
        let mut checker = TypeChecker::new();
        checker.register_builtins();
        let Err(error) = checker.synth_expr(&expression) else {
            panic!("unexpected acceptance of {selector}");
        };
        let span = error.span();
        assert_eq!(&source[span.start as usize..span.end as usize], selector);
        let diag = error.to_diagnostic();
        assert_eq!(diag.code(), Some("E433"));
        assert!(diag.helps().iter().any(|h| h.message.contains(hint)), "{error:?}");
    }
    // The meta-function schema owns the argument form, before name lookup.
    for selector in ["17", "\"TYPE_ID\""] {
        let source = format!("@vbc({selector}, Int)");
        let expression = Parser::new(&source).parse_expr().unwrap();
        let mut checker = TypeChecker::new();
        checker.register_builtins();
        let Err(error) = checker.synth_expr(&expression) else {
            panic!("unexpected acceptance of {selector}");
        };
        let span = error.span();
        assert_eq!(&source[span.start as usize..span.end as usize], selector);
        assert_eq!(error.to_diagnostic().code(), Some("E0444"));
    }
    for source in ["@vbc(TYPE_ID, Int)", "@vbc(type_id, Int)"] {
        let expression = Parser::new(source).parse_expr().unwrap();
        let mut checker = TypeChecker::new();
        checker.register_builtins();
        assert_eq!(checker.synth_expr(&expression).unwrap().ty, Type::uint64(), "{source}");
    }
}

#[test]
fn unavailable_gradient_lookups_cannot_register_a_rule() {
    for name in ["GRAD_GET_VJP_RULE", "GRAD_GET_JVP_RULE"] {
        for expr in [format!("@vbc({name}, x)"), format!(r#"@intrinsic("{name}", x)"#)] {
            let found = errors(&format!("fn query(x: Int) -> Int {{ {expr} }}"));
            assert!(found.iter().any(|e| e.contains(name) && e.contains("lookup")), "{expr}: {found:?}");
        }
    }
    for args in ["x", "x, x, x"] {
        let found = errors(&format!("fn invalid(x: Int) -> Int {{ @vbc(GRAD_CUSTOM, {args}) }}"));
        assert!(!found.is_empty(), "{args}");
    }
}

#[test]
fn bodyless_pure_byte_intrinsics_record_checked_pure_writes_and_reject_impure() {
    use verum_ast::ItemKind;
    use verum_ast::source_signature::{
        PureWriteEvidence, check_pure_write_evidence, pure_write_evidence,
    };

    let source = r#"
        @intrinsic("bytes_find_byte")
        public pure fn bytes_find_byte(haystack: &[Byte], start: Int, len: Int, needle: Byte) -> Int;

        @intrinsic("bytes_cmp")
        public pure fn bytes_cmp(
            lhs: &[Byte],
            lhs_start: Int,
            lhs_len: Int,
            rhs: &[Byte],
            rhs_start: Int,
            rhs_len: Int,
        ) -> Int;
    "#;
    let mut module = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_builtins();
    for item in &module.items {
        checker.check_item(item).unwrap();
    }
    checker.commit_resolved_call_targets(&mut module);
    for item in &module.items {
        let ItemKind::Function(func) = &item.kind else { continue };
        assert_eq!(
            pure_write_evidence(func),
            Some(PureWriteEvidence::Body),
            "expected CheckedPureWrites on {}",
            func.name.name
        );
        check_pure_write_evidence(func, false).unwrap();
    }

    // Negative control 1: bodyless pure fn without @intrinsic must NOT receive CheckedPureWrites.
    let unbacked = r#"public pure fn unbacked_pure(x: Int) -> Int;"#;
    let mut unbacked_mod = Parser::new(unbacked).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_builtins();
    for item in &unbacked_mod.items {
        let _ = checker.check_item(item);
    }
    checker.commit_resolved_call_targets(&mut unbacked_mod);
    let ItemKind::Function(func) = &unbacked_mod.items[0].kind else { panic!("expected fn") };
    assert_eq!(pure_write_evidence(func), None);
    assert!(check_pure_write_evidence(func, false).is_err());

    // Negative control 2: bodyless impure intrinsic marked `pure` must be rejected with ImpurePureFunction.
    let impure = errors(r#"
        @intrinsic("memmove")
        public pure fn bad_memmove(dst: &mut Byte, src: &Byte, count: USize);
    "#);
    assert!(
        impure.iter().any(|e| e.contains("ImpurePureFunction")),
        "{impure:?}"
    );
}
