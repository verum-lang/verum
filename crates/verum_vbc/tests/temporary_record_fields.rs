//! Destructuring a call result transfers its bound fields. The result's
//! structural owner must survive until cleanup, including on exception edges.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction as I, TypeRef, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(source: &str, bootstrap: bool) -> VbcModule {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("subjects"));
    canonical_drop::initialize(&mut cg);
    let mut module = if bootstrap {
        cg.collect_unit_declarations(&[&ast]).unwrap();
        cg.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .unwrap();
        cg.finalize_module_from_state().unwrap()
    } else {
        cg.compile_additional_module(&ast).unwrap()
    };
    for f in &mut module.functions {
        f.value_uses = None;
    }
    deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap()
}

fn operations(m: &VbcModule, name: &str) -> List<I> {
    let id = m
        .find_function_by_name(&format!("subjects.{name}"))
        .unwrap();
    let f = m.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize])
        .unwrap()
        .into()
}

#[test]
fn repeated_plain_returns_leave_no_shell_and_borrowed_calls_retain_their_source() {
    let source = r#"
        type Pair is { left: Int, right: Int };
        type Borrow is &Pair;
        fn pair() -> Pair { Pair { left: 5, right: 8 } }
        fn read(p: &Pair) -> &Pair { p }
        fn alias_read(p: Borrow) -> Borrow { p }
        fn borrowed(p: &Pair) -> Int {
            let Pair { left, .. } = read(p);
            p.right
        }
        fn aliased(p: Borrow) -> Int {
            let Pair { left, .. } = alias_read(p);
            p.right
        }
        fn probe() -> Int {
            let Pair { right, left: saved } = pair();
            saved * 10 + right
        }
    "#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        let ty = module
            .get_function(module.find_function_by_name("subjects.pair").unwrap())
            .unwrap()
            .return_type
            .clone();
        for (name, owned) in [("probe", true), ("borrowed", false), ("aliased", false)] {
            let ops = operations(&module, name);
            assert_eq!(
                ops.iter()
                    .any(|op| matches!(op, I::DropTyped { type_ref, .. } if type_ref == &ty)),
                owned,
                "{name} {bootstrap} {ops:?}"
            );
        }
        let id = module.find_function_by_name("subjects.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let before = vm.state.heap.object_count();
        for _ in 0..6 {
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(58));
            assert_eq!(vm.state.heap.object_count(), before);
        }
    }
}

#[test]
fn generic_result_detaches_projected_fields_with_the_callers_type_arguments() {
    let source = r#"
        type Entry<K, V> is { key: K, value: V, rank: Int };
        fn make<K, V>(key: K, value: V) -> Entry<K, V> {
            Entry { key, value, rank: 37 }
        }
        fn unpack<K, V>(key: K, value: V) -> Int {
            let Entry { value: prior, key, rank } = unsafe { make<K, V>(key, value) };
            rank
        }
        fn probe() -> Int { unpack<Int, Int>(12, 14) }
    "#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        let ops = operations(&module, "unpack");
        let (reg, args) = ops
            .iter()
            .find_map(|op| match op {
                I::DropTyped {
                    src,
                    type_ref: TypeRef::Instantiated { args, .. },
                } => Some((*src, args)),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing generic subject cleanup: {ops:?}"));
        assert!(matches!(args.as_slice(), [TypeRef::Generic(a),TypeRef::Generic(b)] if a != b));
        let mut detached: List<_> = ops
            .iter()
            .filter_map(|op| match op {
                I::SetF { obj, field_idx, .. } if *obj == reg => Some(*field_idx),
                _ => None,
            })
            .collect();
        detached.sort_unstable();
        assert_eq!(detached.as_slice(), &[0, 1], "{ops:?}");
        let id = module.find_function_by_name("subjects.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let before = vm.state.heap.object_count();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(37));
        assert_eq!(vm.state.heap.object_count(), before);
    }
}

#[test]
fn record_inside_match_uses_its_own_layout_despite_outer_variant_name() {
    let source = r#"
        mount core.base.protocols.Drop;
        type Count is { total: Int };
        type Watch is { counter: &mut Count, digit: Int };
        implement Drop for Watch {
            fn drop(&mut self) { self.counter.total += self.digit; }
        }
        type Outer is Empty | Parcel { kept: Int };
        type Parcel is { kept: Watch, other: Watch };
        fn make(counter: &mut Count) -> Parcel {
            Parcel { kept: Watch { counter: counter, digit: 3 },
                     other: Watch { counter: counter, digit: 7 } }
        }
        fn select(input: Outer, counter: &mut Count) -> Int {
            match input {
                Outer.Empty => {
                    let Parcel { kept: item, .. } = make(counter);
                    item.digit
                },
                _ => -1,
            }
        }
        fn probe() -> Int {
            let mut tally = Count { total: 0 };
            let picked = select(Outer.Empty, &mut tally);
            picked * 100 + tally.total
        }
    "#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        let ops = operations(&module, "select");
        // Neither match arm projects a variant payload. A variant read would
        // skip the first field and detach a different slot than the one read.
        assert!(
            !ops.iter().any(|op| matches!(op, I::GetVariantData { .. })),
            "{bootstrap} {ops:?}"
        );
        let id = module.find_function_by_name("subjects.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        // Read the first field (3), then drop both owners exactly once (3 + 7).
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(310));
    }
}

#[test]
fn record_inside_match_ignores_variant_declared_by_method_receiver() {
    let source = r#"
        mount core.base.protocols.Drop;
        type Count is { total: Int };
        type Watch is { counter: &mut Count, digit: Int };
        implement Drop for Watch {
            fn drop(&mut self) { self.counter.total += self.digit; }
        }
        type Outer is Empty | Parcel { kept: Int };
        type Parcel is { kept: Watch, other: Watch };
        fn make(counter: &mut Count) -> Parcel {
            Parcel { kept: Watch { counter: counter, digit: 3 },
                     other: Watch { counter: counter, digit: 7 } }
        }
        implement Outer {
            fn choose_field(&self, counter: &mut Count) -> Int {
                match self {
                    Outer.Empty => {
                        let Parcel { kept: item, .. } = make(counter);
                        item.digit
                    },
                    _ => -1,
                }
            }
        }
        fn probe() -> Int {
            let mut tally = Count { total: 0 };
            let input: Outer = Outer.Empty;
            let picked = input.choose_field(&mut tally);
            picked * 100 + tally.total
        }
    "#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        let method = module
            .functions
            .iter()
            .find(|f| {
                module
                    .strings
                    .get(f.name)
                    .is_some_and(|name| name.ends_with(".choose_field"))
            })
            .unwrap();
        let start = method.bytecode_offset as usize;
        let ops =
            decode_instructions(&module.bytecode[start..start + method.bytecode_length as usize])
                .unwrap();
        assert!(
            !ops.iter().any(|op| matches!(op, I::GetVariantData { .. })),
            "{bootstrap} {ops:?}"
        );
        let id = module.find_function_by_name("subjects.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        // Read the first field (3), then drop both owners exactly once (3 + 7).
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(310));
    }
}

#[test]
fn extracted_and_skipped_owners_drop_once_on_success_and_unwind() {
    let source = r#"
        mount core.base.protocols.Drop;
        type Count is { total: Int };
        type Watch is { counter: &mut Count, digit: Int };
        implement Drop for Watch {
            fn drop(&mut self) { self.counter.total += self.digit; }
        }
        type Parcel is { kept: Watch, other: Watch };
        implement Count {
            fn create(&mut self) -> Parcel {
                Parcel { kept: Watch { counter: self, digit: 3 },
                    other: Watch { counter: self, digit: 7 } }
            }
        }
        fn inspect(counter: &mut Count, fail: Bool) {
            let Parcel { kept: item, .. } = counter.create();
            if item.digit != 3 || counter.total != 0 { counter.total = 99; }
            if fail { @intrinsic("panic_impl", "stop", "subjects", 1, 0); }
        }
        fn probe() -> Int {
            let mut tally = Count { total: 0 };
            inspect(&mut tally, false);
            if tally.total != 10 { return -1; }
            tally.total = 0;
            let caught = try { inspect(&mut tally, true); false } recover |_| { true };
            if caught { tally.total } else { -2 }
        }
    "#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        let id = module.find_function_by_name("subjects.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(10));
    }
}
