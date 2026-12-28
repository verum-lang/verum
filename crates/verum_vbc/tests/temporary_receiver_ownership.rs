//! A by-reference method does not own a fresh receiver. Cleanup is conditional
//! on the actual linked producer, observer, result and exceptional exit.
#![cfg(feature = "codegen")]

#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction as I, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const SOURCE: &str = r#"
    type Input is { x: Int, y: Int };
    type Output is { z: Int };
    fn make() -> Input { Input { x: 13, y: 2 } }
    implement Input {
        fn project(&self) -> Output { Output { z: self.x } }
        fn read(&self) -> Int { self.x }
        fn fail(&self) -> Int { throw 47; 0 }
        fn keep(&self) -> &Input { self }
        fn take(self) -> Int { self.x }
        fn modify(&mut self) -> Int { self.x = 99; self.x }
        fn forward(&self) -> Int { hidden(self) }
    }
    fn hidden(arg: &Input) -> Int { arg.x }
    fn independent() -> Int { let out = make().project(); out.z }
    fn direct() -> Int { make().read() }
    fn early() -> Int { return make().read(); }
    fn caught() -> Int { try { make().fail() } recover |_| { 73 } }
    fn named() -> Int { let p = make(); p.read(); p.y }
    fn borrowed() -> &Input { make().keep() }
    fn moved() -> Int { make().take() }
    fn changed() -> Int { make().modify() }
    fn indirect() -> Int { make().forward() }
"#;

fn compile(source: &str, bootstrap: bool) -> VbcModule {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("subjects"));
    if bootstrap {
        cg.collect_unit_declarations(&[&ast]).unwrap();
        cg.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .unwrap();
        cg.finalize_module_from_state().unwrap()
    } else {
        cg.compile_additional_module(&ast).unwrap()
    }
}

fn instructions(m: &VbcModule, name: &str) -> List<I> {
    let id = m
        .find_function_by_name(&format!("subjects.{name}"))
        .unwrap();
    let f = m.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize])
        .unwrap()
        .into()
}

fn assert_retired(image: &VbcModule, name: &str, expected: bool) {
    let ops = instructions(image, name);
    let paired = ops.windows(6).any(|ops| {
        matches!(ops,
        [I::Call { .. }, I::TryEnd, I::Jmp { .. },
         I::DropTyped { src: a, type_ref: left }, I::RethrowException,
         I::DropTyped { src: b, type_ref: right }] if a == b && left == right)
    });
    assert_eq!(paired, expected, "{name} {ops:?}");
}

#[test]
fn forbidden_edges_do_not_gain_a_cleanup_region() {
    let source = r#"
        mount core.base.protocols.Drop;
        static mut LOG: Int = 0;
        type Input is { x: Int, y: Int };
        type Handle is { value: Int };
        type Bundle is { part: Input };
        fn make() -> Input { Input { x: 13, y: 2 } }
        fn factory() -> Input { make() }
        fn bundle() -> Bundle { Bundle { part: make() } }
        fn child() -> Handle { Handle { value: 13 } }
        implement Drop for Handle {
            fn drop(&mut self) { LOG += 1; }
        }
        implement Handle {
            fn read(&self) -> Int { self.value }
        }
        implement Input {
            fn read(&self) -> Int { self.x }
            fn publish(&self) -> Int { LOG = self.x; self.y }
            fn propagate(&self) -> Int { throw self; 0 }
            fn delayed(&self) -> fn() -> Int { || self.x }
            fn with_arg(&self, add: Int) -> Int { self.x + add }
        }
        fn bad_arg() -> Int { throw 97; 0 }
        fn write_static() -> Int { make().publish() }
        fn throw_receiver() -> Int { make().propagate() }
        fn returned_closure() -> fn() -> Int { make().delayed() }
        fn projected() -> Int { bundle().part.read() }
        fn throwing_arg() -> Int { make().with_arg(bad_arg()) }
        fn indirect_producer() -> Int { factory().read() }
        fn user_drop() -> Int { child().read() }
    "#;
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("subjects"));
    canonical_drop::initialize(&mut cg);
    let module = cg
        .compile_additional_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        for name in [
            "write_static",
            "throw_receiver",
            "returned_closure",
            "projected",
            "throwing_arg",
            "indirect_producer",
            "user_drop",
        ] {
            assert_retired(&image, name, false);
            let code = instructions(&image, name);
            assert!(
                !code
                    .iter()
                    .any(|op| matches!(op, I::Nop | I::DropTyped { .. })),
                "{name} {code:?}"
            );
        }
    }
}

#[test]
fn only_fresh_isolated_observations_retire_on_both_exits() {
    for bootstrap in [false, true] {
        let module = compile(SOURCE, bootstrap);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            for name in ["direct", "early", "independent", "caught"] {
                assert_retired(&image, name, true);
            }
            for name in ["named", "borrowed", "moved", "changed", "indirect"] {
                assert_retired(&image, name, false);
            }
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let before = vm.state.heap.object_count();
            for (name, expected) in [
                ("direct", 13),
                ("early", 13),
                ("independent", 13),
                ("caught", 73),
                ("named", 2),
            ] {
                let id = vm
                    .state
                    .module
                    .find_function_by_name(&format!("subjects.{name}"))
                    .unwrap();
                for _ in 0..4 {
                    assert_eq!(
                        vm.execute_function(id).unwrap().try_as_i64(),
                        Some(expected),
                        "{name}"
                    );
                    assert_eq!(vm.state.heap.object_count(), before, "{name}");
                }
            }
        }
    }
}

#[test]
fn local_producer_and_observer_outrank_host_suffixes() {
    let source = r#"
        type Sensor is { value: Int };
        fn current_dir() -> Sensor { Sensor { value: 31 } }
        implement Sensor {
            fn var_opt(&self) -> Int { self.value }
        }
        fn probe() -> Int {
            let mut i = 0;
            let mut total = 0;
            while i < 4 {
                if i == 2 {
                    total += 7;
                } else {
                    total += current_dir().var_opt();
                }
                i += 1;
            }
            total + current_dir().var_opt()
        }
    "#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            assert_retired(&image, "probe", true);
            let id = image.find_function_by_name("subjects.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let before = vm.state.heap.object_count();
            for _ in 0..4 {
                assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(131));
                assert_eq!(vm.state.heap.object_count(), before);
            }
        }
    }
}
