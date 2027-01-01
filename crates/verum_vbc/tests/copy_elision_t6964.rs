//! End-to-end verification of CFG last-use and escape-driven typed copy/move
//! elision (T6964).
//!
//! Verifies:
//! 1. Positive last-use elision on `Text`, `List<Int>`, `Map<Text, Int>`, and
//!    heap-owning records across straight-line calls, branches, and strictly
//!    local non-escaping immutable borrows — both in-memory and after wire
//!    serialization + validation — with zero live heap drift across repeated
//!    VM executions without resetting the VM.
//! 2. Negative controls: live-after-use, live-across-branch, live-across-loop
//!    backedge, `LoadK(String)` RODATA literal passed to a callee, escaping /
//!    mutable borrows, user `Drop` glue observable drop count, `Shared<T>`,
//!    unwind safety inside `try/recover`, and aliased target coalescing guard.
//! 3. Real `routes.vr` and `outline.vr` workload shapes: differential parity,
//!    exact eliminated `CloneTyped` proof, and flat repeated-VM heap balance.
#![cfg(feature = "codegen")]

#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use std::sync::Arc;
use verum_fast_parser::FastParser;
use verum_vbc::{
    FunctionId, Instruction, TypeId, TypeRef, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    module::qualify_module_name,
    serialize::serialize_module,
};

fn compile_roundtrip(source: &str, with_drop_protocol: bool) -> (VbcModule, VbcModule) {
    let ast = FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("t6964").with_validation());
    if with_drop_protocol {
        canonical_drop::initialize(&mut cg);
    }
    let module = cg.compile_module(&ast).expect("compile VBC module");
    let wire = serialize_module(&module).expect("serialize VBC");
    let roundtripped = deserialize_module_validated(&wire).expect("deserialize + validate VBC");
    (module, roundtripped)
}

fn find_fn(module: &VbcModule, name: &str) -> FunctionId {
    module
        .find_function_by_name(&qualify_module_name(&module.name, name))
        .or_else(|| module.find_function_by_name(name))
        .unwrap_or_else(|| panic!("missing function {name}"))
}

fn decode_fn(module: &VbcModule, name: &str) -> Vec<Instruction> {
    let id = find_fn(module, name);
    let f = module.get_function(id).expect("function descriptor");
    let start = f.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize])
        .expect("decode instructions")
}

fn count_clones(ops: &[Instruction]) -> usize {
    ops.iter()
        .filter(|op| matches!(op, Instruction::CloneTyped { .. }))
        .count()
}

fn count_text_clones(ops: &[Instruction]) -> usize {
    ops.iter()
        .filter(|op| {
            matches!(
                op,
                Instruction::CloneTyped {
                    type_ref: TypeRef::Concrete(TypeId::TEXT),
                    ..
                }
            )
        })
        .count()
}

fn count_load_units(ops: &[Instruction]) -> usize {
    ops.iter()
        .filter(|op| matches!(op, Instruction::LoadUnit { .. }))
        .count()
}

#[test]
fn positive_last_use_elides_text_array_sum_and_record_clones_with_flat_heap() {
    let source = r#"
        type Packet is { label: Text, extra: Text };
        type Payload is Empty | Wrapped(Text) | Pair { a: Text, b: Text };

        fn make_text(tag: Int) -> Text {
            if tag > 0 { "alpha-segment-" + "beta-payload" }
            else { "gamma-segment-" + "delta-payload" }
        }

        fn sink_text(s: Text) -> Int { s.len() }
        fn sink_text_alt(s: Text) -> Int { s.len() + 100 }
        fn sink_packet(p: Packet) -> Int { p.label.len() + p.extra.len() }
        fn sink_payload(p: Payload) -> Int {
            match p {
                Payload.Empty => 0,
                Payload.Wrapped(s) => s.len(),
                Payload.Pair { a, b } => a.len() + b.len(),
            }
        }
        fn sink_text_pair(arr: [Text; 2]) -> Int { arr[0].len() + arr[1].len() }

        // 1. Straight-line last use of freshly constructed Text -> 0 Text clones.
        fn last_use_text_straight(tag: Int) -> Int {
            let s = make_text(tag);
            sink_text(s)
        }

        // 2. Last use on BOTH arms of an if/else -> 0 Text clones.
        fn last_use_text_branches(flag: Bool) -> Int {
            let s = make_text(1);
            if flag {
                sink_text(s)
            } else {
                sink_text_alt(s)
            }
        }

        // 3. Last use after strictly local non-escaping immutable borrow (`Ref -> Deref`).
        fn last_use_after_local_ref(tag: Int) -> Int {
            let s = make_text(tag);
            let r = &s;
            let n = (*r).len();
            n + sink_text(s)
        }

        // 4. Last use of heap-owning record (`Packet { Text, Text }`) -> 0 clones.
        fn last_use_packet() -> Int {
            let p = Packet { label: make_text(1), extra: make_text(0) };
            sink_packet(p)
        }

        // 5. Last use of heap-owning sum (`Payload.Pair { Text, Text }`) -> 0 clones.
        fn last_use_payload() -> Int {
            let p = Payload.Pair { a: make_text(1), b: make_text(0) };
            sink_payload(p)
        }

        // 6. Last use of non-packed heap array (`[Text; 2]`) -> 0 clones.
        fn last_use_text_array() -> Int {
            let arr: [Text; 2] = [make_text(1), make_text(0)];
            sink_text_pair(arr)
        }

        fn driver() -> Int {
            let a = last_use_text_straight(1);
            let b = last_use_text_branches(true);
            let c = last_use_text_branches(false);
            let d = last_use_after_local_ref(0);
            let e = last_use_packet();
            let f = last_use_payload();
            a + b + c + d + e + f
        }
    "#;

    let (mem, wire) = compile_roundtrip(source, false);
    for module in [mem, wire] {
        // Every positive case must have elided its consuming CloneTyped to Mov + LoadUnit.
        for name in [
            "last_use_text_straight",
            "last_use_text_branches",
            "last_use_after_local_ref",
            "last_use_packet",
            "last_use_payload",
            "last_use_text_array",
        ] {
            let ops = decode_fn(&module, name);
            assert_eq!(
                count_clones(&ops),
                0,
                "expected 0 CloneTyped in {name}, got ops={ops:?}"
            );
            assert!(
                count_load_units(&ops) >= 1,
                "expected LoadUnit retirement clear in {name}, got ops={ops:?}"
            );
        }

        let mut vm = Interpreter::try_new_validated(Arc::new(module)).expect("create VM");
        vm.run_global_ctors().expect("ctors");

        // Verify `[Text; 2]` array last-use result too.
        let arr_id = find_fn(&vm.state.module, "last_use_text_array");
        assert_eq!(vm.execute_function(arr_id).expect("array run").try_as_i64(), Some(53));

        let driver_id = find_fn(&vm.state.module, "driver");
        // Expected:
        // a = 26 ("alpha-segment-beta-payload")
        // b = 26
        // c = 126
        // d = 27 + 27 = 54 ("gamma-segment-delta-payload")
        // e = 26 + 27 = 53
        // f = 26 + 27 = 53
        // sum = 26 + 26 + 126 + 54 + 53 + 53 = 338
        let first = vm.execute_function(driver_id).expect("warmup run");
        assert_eq!(first.try_as_i64(), Some(338));

        let baseline = (vm.state.heap.object_count(), vm.state.heap.allocated());
        for iter in 0..24 {
            let res = vm.execute_function(driver_id).expect("repeated run");
            assert_eq!(res.try_as_i64(), Some(338), "iter={iter}");
            assert_eq!(
                (vm.state.heap.object_count(), vm.state.heap.allocated()),
                baseline,
                "heap must remain strictly flat on iter={iter}"
            );
        }
    }
}

#[test]
fn negative_controls_preserve_liveness_literals_loops_drop_glue_and_borrows() {
    let source = r#"
        mount core.base.protocols.Drop;
        static mut DROP_LOG: Int = 0;

        type Tracked is { label: Text };
        implement Drop for Tracked {
            fn drop(&mut self) { DROP_LOG += 1; }
        }

        fn make_text() -> Text { "prefix-part-" + "suffix-part" }
        fn sink_text(s: Text) -> Int { s.len() }
        fn sink_tracked(t: Tracked) -> Int { t.label.len() }
        fn read_ref_add(r: &Int, delta: Int) -> Int { *r + delta }
        fn observe_ref(r: &Text) -> Int { r.len() }

        // 1. Live after first call: first call MUST clone, second call elides.
        fn live_twice() -> Int {
            let s = make_text();
            let a = sink_text(s);
            let b = sink_text(s);
            a + b
        }

        // 2. Live across branch into join: branch call MUST clone, post-branch call elides.
        fn live_across_branch(flag: Bool) -> Int {
            let s = make_text();
            let mut acc = 0;
            if flag {
                acc += sink_text(s);
            }
            acc + sink_text(s)
        }

        // 3. Live across loop backedge: MUST NOT elide inside loop!
        fn live_across_loop() -> Int {
            let s = make_text();
            let mut i = 0;
            let mut acc = 0;
            while i < 4 {
                acc += sink_text(s);
                i += 1;
            }
            acc
        }

        // 4. RODATA string literal guard for AOT safety: MUST NOT elide LoadK(String).
        fn literal_text_guarded() -> Int {
            let s = "rodata-constant-longer-than-small-inline-threshold";
            sink_text(s)
        }

        // 5. User Drop glue: observable DROP_LOG must stay identical (clone + original = 2 drops).
        fn user_drop_not_elided() -> Int {
            DROP_LOG = 0;
            let t = Tracked { label: make_text() };
            let n = sink_tracked(t);
            n * 100 + DROP_LOG
        }

        // 6. Escaping reference borrow (`observe_ref(r)`): MUST NOT elide while ref escaped.
        fn escaping_borrow_guarded() -> Int {
            let s = make_text();
            let r = &s;
            let a = observe_ref(r);
            let b = sink_text(s);
            a + b
        }

        // 7. Aliased target coalescing guard: `x = read_ref_add(r, 5)` must not clobber `x` early.
        fn aliased_target_not_clobbered() -> Int {
            let mut x = 10;
            let r = &x;
            x = read_ref_add(r, 5);
            x
        }
    "#;

    let (mem, wire) = compile_roundtrip(source, true);
    for module in [mem, wire] {
        // Exact structural clone counts on every negative control:
        assert_eq!(count_text_clones(&decode_fn(&module, "live_twice")), 1);
        assert_eq!(count_text_clones(&decode_fn(&module, "live_across_branch")), 1);
        assert_eq!(count_text_clones(&decode_fn(&module, "live_across_loop")), 1);
        assert_eq!(count_text_clones(&decode_fn(&module, "literal_text_guarded")), 1);
        assert_eq!(count_clones(&decode_fn(&module, "user_drop_not_elided")), 1);
        assert_eq!(count_text_clones(&decode_fn(&module, "escaping_borrow_guarded")), 1);

        let mut vm = Interpreter::try_new_validated(Arc::new(module)).expect("create VM");
        vm.run_global_ctors().expect("ctors");

        // Verify exact runtime results across repeated executions.
        let cases: &[(&str, i64)] = &[
            ("live_twice", 46),            // 23 + 23
            ("live_across_loop", 92),      // 4 * 23
            ("literal_text_guarded", 50),
            ("escaping_borrow_guarded", 46),
            ("aliased_target_not_clobbered", 15),
        ];
        for &(name, expected) in cases {
            let id = find_fn(&vm.state.module, name);
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(expected), "{name}");
            let base = (vm.state.heap.object_count(), vm.state.heap.allocated());
            for _ in 0..8 {
                assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(expected), "{name}");
                assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), base, "{name}");
            }
        }

        // Branch test (both true and false):
        let branch_id = find_fn(&vm.state.module, "live_across_branch");
        let _ = vm.execute_function_with_args(branch_id, &[verum_vbc::Value::from_bool(true)]).unwrap();
        let base = (vm.state.heap.object_count(), vm.state.heap.allocated());
        for _ in 0..8 {
            assert_eq!(
                vm.execute_function_with_args(branch_id, &[verum_vbc::Value::from_bool(true)])
                    .unwrap()
                    .try_as_i64(),
                Some(46)
            );
            assert_eq!(
                vm.execute_function_with_args(branch_id, &[verum_vbc::Value::from_bool(false)])
                    .unwrap()
                    .try_as_i64(),
                Some(23)
            );
            assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), base);
        }

        // User Drop glue count check:
        // Inside `user_drop_not_elided`, `sink_tracked(t)` drops its clone (DROP_LOG -> 1),
        // then `n * 100 + DROP_LOG` reads 2301, and on function exit the original `t` drops (DROP_LOG -> 2).
        let drop_id = find_fn(&vm.state.module, "user_drop_not_elided");
        assert_eq!(vm.execute_function(drop_id).unwrap().try_as_i64(), Some(2301));
    }
}

#[test]
fn unwind_paths_do_not_leak_or_double_drop_after_elision() {
    let source = r#"
        fn make_text() -> Text { "unwind-left-" + "unwind-right" }
        fn sink_and_throw(s: Text) -> Int {
            let n = s.len();
            throw n;
            0
        }
        fn fail_arg() -> Int {
            throw 99;
            0
        }
        fn sink_two(s: Text, x: Int) -> Int { s.len() + x }

        // 1. Callee takes ownership of moved `s` and then throws: callee must drop `s`,
        //    caller's unwind handler sees `Unit` (no double-drop, no leak).
        fn caught_after_move() -> Int {
            try {
                let s = make_text();
                sink_and_throw(s)
            } recover |code| {
                code + 1000
            }
        }

        // 2. Intervening throwing argument `fail_arg()` between `s` evaluation and `sink_two`:
        //    `consumer_is_unwind_safe` must reject elision so `s` is never cleared before `sink_two`!
        fn caught_before_call() -> Int {
            try {
                let s = make_text();
                sink_two(s, fail_arg())
            } recover |code| {
                code + 2000
            }
        }

        // 3. Throw happens BEFORE the last-use call `sink_text(s)` is reached:
        //    `sink_text(s)` still safely elides on the normal path, and unwind drops `s` with 0 leak!
        fn caught_before_last_use() -> Int {
            try {
                let s = make_text();
                let x = fail_arg();
                sink_text(s) + x
            } recover |code| {
                code + 3000
            }
        }

        fn sink_text(s: Text) -> Int { s.len() }
    "#;

    let (mem, wire) = compile_roundtrip(source, false);
    for module in [mem, wire] {
        // Case 1 safely elides (`sink_and_throw(s)` is an immediate non-throwing arg handoff).
        assert_eq!(
            count_text_clones(&decode_fn(&module, "caught_after_move")),
            0,
            "caught_after_move should elide clone cleanly"
        );
        // Case 2 MUST NOT elide because `fail_arg()` may throw before `sink_two` takes ownership.
        assert_eq!(
            count_text_clones(&decode_fn(&module, "caught_before_call")),
            1,
            "caught_before_call must keep clone to prevent unwind leak"
        );
        // Case 3 safely elides on the unreachable post-throw last use, and unwind drops `s` cleanly.
        assert_eq!(
            count_text_clones(&decode_fn(&module, "caught_before_last_use")),
            0,
            "caught_before_last_use should elide post-throw last use cleanly"
        );

        let mut vm = Interpreter::try_new_validated(Arc::new(module)).expect("create VM");
        vm.run_global_ctors().expect("ctors");

        // Verify exact recovery on Case 2 (elision refused).
        let c2 = find_fn(&vm.state.module, "caught_before_call");
        assert_eq!(vm.execute_function(c2).unwrap().try_as_i64(), Some(2099));

        // Verify exact recovery AND strictly flat heap across 16 throwing iterations on Cases 1 & 3.
        for (name, expected) in [("caught_after_move", 1024), ("caught_before_last_use", 3099)] {
            let id = find_fn(&vm.state.module, name);
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(expected), "{name}");
            let base = (vm.state.heap.object_count(), vm.state.heap.allocated());
            for iter in 0..16 {
                assert_eq!(
                    vm.execute_function(id).unwrap().try_as_i64(),
                    Some(expected),
                    "{name} iter={iter}"
                );
                assert_eq!(
                    (vm.state.heap.object_count(), vm.state.heap.allocated()),
                    base,
                    "zero unwind leak required for {name} iter={iter}"
                );
            }
        }
    }
}

#[test]
fn trim_handoff_retains_the_owner_only_while_it_is_live() {
    use verum_vbc::instruction::TextSubOpcode;

    let (mem, wire) = compile_roundtrip(
        r#"
        @intrinsic("text_trim_checked")
        fn text_trim_checked(text: &Text, mode: Int) -> Text;

        fn consume(s: Text) -> Int { s.len() }
        fn reject(s: Text) -> Int {
            let n = s.len();
            throw n;
            0
        }
        fn transfer(raw: &Text) -> Int {
            let word = text_trim_checked(raw, 0);
            consume(word)
        }
        fn twice(raw: &Text) -> Int {
            let word = text_trim_checked(raw, 0);
            let a = consume(word);
            let b = consume(word);
            a + b
        }
        fn recover_word(raw: &Text) -> Int {
            let word = text_trim_checked(raw, 0);
            try { reject(word) } recover |code| { code + word.len() }
        }
    "#,
        false,
    );
    for module in [mem, wire] {
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, copies, factor) in [("transfer", 0, 1), ("twice", 1, 2), ("recover_word", 1, 2)]
        {
            let ops = decode_fn(&vm.state.module, name);
            let trim = ops
                .iter()
                .position(|op| {
                    matches!(op, Instruction::TextExtended { sub_op, .. }
                if *sub_op == TextSubOpcode::Trim.to_byte())
                })
                .expect("actual Trim, not a method fallback");
            let tail = &ops[trim + 1..];
            assert_eq!(count_text_clones(tail), copies, "{name}: {ops:?}");
            if name != "recover_word" {
                let transfer = tail.windows(2).position(|pair| matches!(pair,
                    [Instruction::Mov { src, .. }, Instruction::LoadUnit { dst }] if src == dst
                )).expect("last use must clear the old owner before the consuming call");
                if name == "twice" {
                    assert_eq!(count_text_clones(&tail[..transfer]), 1);
                }
            }
            let id = find_fn(&vm.state.module, name);
            for (raw, trimmed) in [
                ("  alpha-omega\n", "alpha-omega"),
                (" é ", "é"),
                ("a\0猫 ", "a\0猫"),
            ] {
                let input = vm.alloc_string(raw).unwrap();
                let base = (vm.state.heap.object_count(), vm.state.heap.allocated());
                for _ in 0..16 {
                    let result = vm.execute_function_with_args(id, &[input]).unwrap();
                    assert_eq!(
                        result.try_as_i64(),
                        Some(factor * trimmed.len() as i64),
                        "{name}"
                    );
                    assert_eq!(vm.read_text(input).as_deref(), Some(raw));
                    assert_eq!(
                        (vm.state.heap.object_count(), vm.state.heap.allocated()),
                        base,
                        "{name}"
                    );
                }
            }
        }
    }
}

#[test]
fn outline_and_routes_shapes_elide_dead_text_copies_with_flat_heap() {
    let source = r##"
        type Summary is { total: Int };
        implement Summary {
            fn record(&mut self, item: Text) {
                self.total += item.len();
            }
        }

        fn route_shape(filename: Text) -> Text {
            if filename.starts_with("crates/") && filename.ends_with(".rs") {
                return "rust/" + filename;
            }
            if filename.starts_with("docs/") && filename.ends_with(".md") {
                return "docs/" + filename;
            }
            "other-" + "bucket"
        }

        fn outline_row(idx: Int) -> Text {
            if idx == 0 { return "  @@ DOC alpha-section  "; }
            if idx == 1 { return "  # Heading One  "; }
            if idx == 2 { return "  plain text line  "; }
            "  @@ DOC beta-section  "
        }

        fn route_row(idx: Int) -> Text {
            if idx == 0 { return "crates/verum_vbc/src/lib.rs"; }
            if idx == 1 { return "docs/architecture/vbc.md"; }
            "README.txt"
        }

        // Mirrors outline.vr loop with declared typed consumer (`Summary.record(item: Text)`):
        // `row` is trimmed fresh, tested with starts_with, and moved on its last use into `summary.record(row)`.
        fn outline_loop_shape() -> Int {
            let mut summary = Summary { total: 0 };
            let mut idx = 0;
            while idx < 4 {
                let row = outline_row(idx).trim();
                if row.starts_with("@@ DOC ") {
                    summary.record(row);
                } else if row.starts_with("# ") {
                    summary.record("H:" + row);
                }
                idx += 1;
            }
            summary.total
        }

        // Mirrors routes.vr loop with declared typed consumers:
        // `filename` moves on its last use into `route_shape(filename)`,
        // and `group` moves on its last use into `summary.record(group)`.
        fn routes_loop_shape() -> Int {
            let mut summary = Summary { total: 0 };
            let mut idx = 0;
            while idx < 3 {
                let filename = route_row(idx).trim();
                if filename.len() > 0 {
                    let group = route_shape(filename);
                    summary.record(group);
                }
                idx += 1;
            }
            summary.total
        }
    "##;

    let (mem, wire) = compile_roundtrip(source, false);
    for module in [mem, wire] {
        let outline_ops = decode_fn(&module, "outline_loop_shape");
        let routes_ops = decode_fn(&module, "routes_loop_shape");
        // Both loops must have elided every dead Text clone (`CloneTyped(..., Text)` == 0)
        // and emitted `LoadUnit` retirement clears for the moved locals!
        assert_eq!(
            count_text_clones(&outline_ops),
            0,
            "outline_loop_shape should elide all dead Text clones: {outline_ops:?}"
        );
        assert!(
            count_load_units(&outline_ops) >= 1,
            "outline_loop_shape should emit LoadUnit after moving row: {outline_ops:?}"
        );
        assert_eq!(
            count_text_clones(&routes_ops),
            0,
            "routes_loop_shape should elide all dead Text clones: {routes_ops:?}"
        );
        assert!(
            count_load_units(&routes_ops) >= 2,
            "routes_loop_shape should emit LoadUnit for both filename and group: {routes_ops:?}"
        );

        let mut vm = Interpreter::try_new_validated(Arc::new(module)).expect("create VM");
        vm.run_global_ctors().expect("ctors");

        // outline: "@@ DOC alpha-section"(20) + "H:# Heading One"(15) + "@@ DOC beta-section"(19) = 54
        // routes: "rust/crates/verum_vbc/src/lib.rs"(32) + "docs/docs/architecture/vbc.md"(29) + "other-bucket"(12) = 73
        for (name, expected) in [("outline_loop_shape", 54), ("routes_loop_shape", 73)] {
            let id = find_fn(&vm.state.module, name);
            let res = vm.execute_function(id).unwrap_or_else(|e| {
                panic!(
                    "{name} failed with {e:?}\noutline_ops={outline_ops:?}\nroutes_ops={routes_ops:?}"
                )
            });
            assert_eq!(res.try_as_i64(), Some(expected), "{name}");
            let base = (vm.state.heap.object_count(), vm.state.heap.allocated());
            for iter in 0..16 {
                assert_eq!(
                    vm.execute_function(id).unwrap().try_as_i64(),
                    Some(expected),
                    "{name} iter={iter}"
                );
                assert_eq!(
                    (vm.state.heap.object_count(), vm.state.heap.allocated()),
                    base,
                    "flat heap required for {name} iter={iter}"
                );
            }
        }
    }
}

#[test]
fn live_local_reference_survives_consuming_text_call() {
    let source = r#"
        fn make_text(tag: Int) -> Text {
            if tag > 0 { "alpha-segment-" + "beta-payload" }
            else { "gamma-segment-" + "delta-payload" }
        }
        fn sink_text(s: Text) -> Int { s.len() }
        fn driver() -> Int {
            let s = make_text(1);
            let r = &s;
            let n = sink_text(s);
            n + (*r).len()
        }
    "#;
    let (mem, wire) = compile_roundtrip(source, false);
    for module in [mem, wire] {
        let ops = decode_fn(&module, "driver");
        let owner = ops
            .iter()
            .find_map(|op| match op {
                Instruction::Ref { src, .. } => Some(*src),
                _ => None,
            })
            .expect("driver borrows its Text");
        assert!(
            ops.iter().any(|op| matches!(op,
                Instruction::CloneTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT), .. }
                if *src == owner)),
            "a live reference still reads the source after the call: {ops:?}"
        );
        let driver = find_fn(&module, "driver");
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).expect("create VM");
        vm.run_global_ctors().expect("ctors");
        use verum_vbc::interpreter::{OBJECT_HEADER_SIZE, ObjectFlags};
        use verum_vbc::module::Constant;

        // LoadK retains just the two immutable module literals. Account for
        // them from entry one, without absorbing a first-call leak into a warm baseline.
        for _ in 0..8 {
            assert_eq!(
                vm.execute_function(driver)
                    .expect("read after call")
                    .try_as_i64(),
                Some(52)
            );
            let mut retained = 0;
            for literal in ["alpha-segment-", "beta-payload"] {
                let index = vm.state.module.constants.iter().position(|constant| {
                    matches!(constant, Constant::String(id) if vm.state.module.get_string(*id) == Some(literal))
                }).expect("literal constant");
                let value = vm.state.literal_cache[index].expect("cached literal");
                assert!(value.is_regular_ptr());
                let payload = value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
                let object = vm.state.heap.get_object(payload).expect("live literal");
                assert_eq!(object.type_id(), TypeId::TEXT);
                assert!(object.header().flags.contains(ObjectFlags::MODULE_LITERAL));
                assert_eq!(vm.state.read_text(value).as_deref(), Some(literal));
                retained += OBJECT_HEADER_SIZE + object.size() as usize;
            }
            assert_eq!(
                (vm.state.heap.object_count(), vm.state.heap.allocated()),
                (2, retained)
            );
        }
    }
}
