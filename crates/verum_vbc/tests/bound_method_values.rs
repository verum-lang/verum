#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(source: &str) -> Result<VbcModule, String> {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("bound"));
    canonical_drop::initialize(&mut codegen);
    codegen.compile_module(&ast).map_err(|e| e.to_string())
}

fn execute(source: &str, expected: i64) {
    let module = compile(source).unwrap();
    let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, restored] {
        let entry = image.find_function_by_name("bound.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(expected)
        );
    }
}

#[test]
fn each_callable_keeps_the_receiver_evaluated_when_bound() {
    execute(
        "type State is { id: Int };
        implement State { fn scale(&self, x: Int) -> Int { self.id * x } }
        fn store(state: State) -> fn(Int) -> Int { state.scale }
        fn probe() -> Int {
            let a = store(State { id: 3 }); let b = store(State { id: 7 });
            a(2) + b(3) + a(4)
        }",
        39,
    );
}

#[test]
fn applied_owner_selects_the_return_type_without_a_call_argument() {
    execute(
        "type Cell<T> is { value: T };
        implement<T> Cell<T> { fn get(&self) -> T { self.value } }
        fn by_value(c: Cell<Int>) -> fn() -> Int { c.get }
        fn probe() -> Int { let read = by_value(Cell { value: 31 }); read() + read() }",
        62,
    );
}

#[test]
fn a_real_callable_field_has_precedence_over_the_method() {
    execute(
        "fn twice(x: Int) -> Int { x * 2 }
        type State is { next: fn(Int) -> Int };
        implement State { async fn next(&self, x: Bool) -> Bool { x } }
        fn value(s: State) -> fn(Int) -> Int { s.next }
        fn probe() -> Int { let run = value(State { next: twice }); run(9) }",
        18,
    );
}

#[test]
fn a_yielding_method_cannot_supply_a_synchronous_stored_callable() {
    let error = compile(
        "type State is {}; async fn work() -> Int { 42 }
        implement State { async fn open(&self) -> Int { work().await } }
        fn store(s: State) -> fn() -> Int { s.open }",
    )
    .unwrap_err();
    assert!(
        error.contains("instance method") || error.contains("callable"),
        "{error}"
    );
}

#[test]
fn mutating_bound_methods_use_the_explicit_mutable_grant() {
    execute("type State is { id: Int };
        implement State {
            fn bump(&mut self, n: Int) -> Int { self.id = self.id + n; self.id }
        }
        fn probe() -> Int {
            let mut s = State { id: 4 };
            let both = { let loan = &mut s; let m: fn(Int) -> Int = loan.bump; let a = m(1); a * 100 + m(3) * 10 };
            both + s.id
        }", 588);
}

#[test]
fn a_mutable_record_cannot_be_copied_into_an_unowned_capture_cell() {
    let error = compile(
        "type Step is { n: Int };
        implement Step { fn bump(&mut self) -> Int { self.n = self.n + 1; self.n } }
        fn probe() -> Int {
            let mut s = Step { n: 1 }; let mut checks: Int = 0;
            while s.n < 4 && checks < 5 {
                let f: fn() -> Int = s.bump; f(); checks = checks + 1;
            }
            s.n * 10 + checks
        }",
    )
    .unwrap_err();
    assert!(error.contains("owning capture cell"), "{error}");
}

#[test]
fn a_concrete_method_cannot_claim_a_universally_quantified_parameter() {
    let error = compile(
        "type State is { n: Int };
        implement State { fn scale(&self, x: Int) -> Int { self.n * x } }
        fn store(s: State) -> fn<R>(R) -> R { s.scale }",
    )
    .unwrap_err();
    assert!(
        error.contains("instance method") || error.contains("callable"),
        "{error}"
    );
}

#[test]
fn binding_a_fresh_receiver_evaluates_once_and_retires_both_owned_values() {
    execute(
        "mount core.base.protocols.Drop;
        static mut phases: Int = 0;
        type Sample is { id: Int };
        implement Drop for Sample { fn drop(&mut self) { unsafe { phases = phases + 1; } } }
        implement Sample { fn read(&self) -> Int { self.id } }
        fn make() -> Sample { unsafe { phases = phases + 10; } Sample { id: 7 } }
        fn probe() -> Int {
            { let op: fn() -> Int = make().read;
              if op() != 7 || op() != 7 || unsafe { phases } != 11 { return 0; } }
            unsafe { phases }
        }",
        12,
    );
}
