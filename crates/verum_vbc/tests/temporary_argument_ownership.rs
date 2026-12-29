//! A pinned Text loan stays live until the selected observer finishes.
#![cfg(feature = "codegen")]

#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction as I, TypeId, TypeRef, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    module::qualify_module_name,
    serialize::serialize_module,
};

fn instructions(module: &VbcModule, name: &str) -> List<I> {
    let id = module
        .find_function_by_name(&qualify_module_name(&module.name, name))
        .unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize])
        .unwrap()
        .into()
}

fn images(module: VbcModule) -> [VbcModule; 2] {
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    [module, wire]
}

fn guarded_calls(body: &[I]) -> usize {
    body.windows(11)
        .filter(|ops| {
            matches!(ops,
                [I::Call { dst: root, .. }, I::Mov { dst: owner, src }, I::TryBegin { .. },
                I::Ref { dst: loan, src: referent }, I::Mov { dst: staged, src: copy },
                I::Call { args, .. }, I::TryEnd, I::Jmp { .. },
                I::DropTyped { src: unwind, type_ref: TypeRef::Concrete(TypeId::TEXT) },
                I::RethrowException,
                I::DropTyped { src: success, type_ref: TypeRef::Concrete(TypeId::TEXT) }]
                if root == src && owner == referent && loan == copy && *staged == args.start
                    && owner == unwind && owner == success
            )
        })
        .count()
}

#[test]
fn pinned_argument_lives_through_the_call_then_retires_on_both_exits() {
    let source = r#"
        fn make() -> Text { "abcdefgh" + "ijklmno" }
        fn render() -> Text { f"{123456789}" }
        fn measure(value: &Text) -> Int { value.len() }
        fn fail(value: &Text) -> Int { throw value.len(); 0 }
        fn direct() -> Int { measure(&make()) }
        fn early() -> Int { return measure(&render()); }
        fn caught() -> Int { try { fail(&make()) } recover |_| { 73 } }
        fn alternating() -> Int {
            let mut i = 0;
            let mut total = 0;
            while i < 8 {
                if i < 4 { total += measure(&make()); }
                else { total += measure(&render()); }
                i += 1;
            }
            total
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    for unit in [false, true] {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("loans"));
        let module = if unit {
            cg.collect_unit_declarations(&[&ast]).unwrap();
            cg.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                .unwrap();
            cg.finalize_module_from_state().unwrap()
        } else {
            cg.compile_additional_module(&ast).unwrap()
        };
        for image in images(module) {
            for (name, sites) in [
                ("direct", 1),
                ("early", 1),
                ("caught", 1),
                ("alternating", 2),
            ] {
                let body = instructions(&image, name);
                assert_eq!(
                    guarded_calls(&body),
                    sites,
                    "{name}, unit={unit}: {body:?}, make={:?}, render={:?}, measure={:?}, fail={:?}",
                    instructions(&image, "make"),
                    instructions(&image, "render"),
                    instructions(&image, "measure"),
                    instructions(&image, "fail")
                );
            }
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            for (name, expected) in [
                ("direct", 15),
                ("early", 9),
                ("caught", 73),
                ("alternating", 96),
            ] {
                let id = vm
                    .state
                    .module
                    .find_function_by_name(&qualify_module_name("loans", name))
                    .unwrap();
                // Exclude constants interned on first use from the live balance.
                assert_eq!(
                    vm.execute_function(id).unwrap().try_as_i64(),
                    Some(expected),
                    "{name}"
                );
                let before = (vm.state.heap.object_count(), vm.state.heap.allocated());
                for _ in 0..12 {
                    assert_eq!(
                        vm.execute_function(id).unwrap().try_as_i64(),
                        Some(expected),
                        "{name}"
                    );
                    assert_eq!(
                        (vm.state.heap.object_count(), vm.state.heap.allocated()),
                        before,
                        "{name}, unit={unit}"
                    );
                }
            }
        }
    }
}

#[test]
fn qualified_source_bodies_outrank_host_suffixes_for_both_calls() {
    let source = r#"
        fn current_dir() -> Text { "abcd" + "efgh" }
        fn var_opt(value: &Text) -> Int { value.len() + 10 }
        fn probe() -> Int { var_opt(&current_dir()) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    for origin in ["loans", "", "core", "core.example"] {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new(origin));
        for image in images(cg.compile_additional_module(&ast).unwrap()) {
            let body = instructions(&image, "probe");
            if origin != "loans" {
                assert_eq!(guarded_calls(&body), 0, "{origin}: {body:?}");
                continue;
            }
            assert_eq!(guarded_calls(&body), 1, "{body:?}");
            let id = image.find_function_by_name("loans.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            for _ in 0..3 {
                assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(18));
            }
        }
    }
}

#[test]
fn unknown_provenance_and_escaping_or_aliased_borrows_keep_their_lifetimes() {
    let source = r#"
        mount core.base.protocols.Drop;
        static mut LOG: Int = 0;
        type Holder is { text: Text };
        implement Drop for Holder {
            fn drop(&mut self) { LOG += 1; }
        }
        implement Holder {
            fn both(&self, other: &Text) -> Int { self.text.len() + other.len() }
        }
        fn make() -> Text { "abcdefgh" + "ijklmno" }
        fn holder() -> Holder { Holder { text: make() } }
        fn forwarded() -> Text { make() }
        fn pooled() -> Text { "constant" }
        fn measure(value: &Text) -> Int { value.len() }
        fn keep(value: &Text) -> &Text { value }
        fn propagate(value: &Text) -> Int { throw value; 0 }
        fn delayed(value: &Text) -> fn() -> Int { || value.len() }
        fn relay(value: &Text) -> Int { measure(value) }
        fn hidden(value: &Text) -> Int { LOG = value.len(); 3 }
        fn pair(left: &Text, right: Int) -> Int { left.len() + right }
        fn fail() -> Int { throw 7; 0 }
        fn read_holder(h: &Holder) -> Int { h.text.len() }
        fn named() -> Int { let item = make(); measure(&item) + item.len() }
        fn stored() -> Int { let link = &make(); pair(link, measure(link)) }
        fn borrowed() -> &Text { keep(&make()) }
        fn thrown() -> Int { propagate(&make()) }
        fn captured() -> fn() -> Int { delayed(&make()) }
        fn projected() -> Int { measure(&holder().text) }
        fn aliased() -> Int { let h = holder(); h.both(&h.text) }
        fn sibling() -> Int { pair(&make(), fail()) }
        fn custom() -> Int { read_holder(&holder()) }
        fn indirect() -> Int { relay(&make()) }
        fn writes() -> Int { hidden(&make()) }
        fn delegated() -> Int { measure(&forwarded()) }
        fn constant() -> Int { measure(&pooled()) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("loans"));
    canonical_drop::initialize(&mut cg);
    for image in images(cg.compile_additional_module(&ast).unwrap()) {
        for name in [
            "named",
            "stored",
            "borrowed",
            "thrown",
            "captured",
            "projected",
            "aliased",
            "sibling",
            "custom",
            "indirect",
            "writes",
            "delegated",
            "constant",
        ] {
            let body = instructions(&image, name);
            assert!(
                body.iter().any(|op| matches!(op, I::Call { .. })),
                "{name}: {body:?}"
            );
            assert!(
                !body.windows(6).any(|ops| matches!(
                    ops,
                    [
                        I::Call { .. },
                        I::TryEnd,
                        I::Jmp { .. },
                        I::DropTyped { .. },
                        I::RethrowException,
                        I::DropTyped { .. }
                    ]
                )),
                "{name}: {body:?}"
            );
        }
    }
}
