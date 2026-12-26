//! Exercise the generated instructions and both validated execution paths.
#![cfg(feature = "codegen")]

#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::Reg,
    interpreter::{Interpreter, InterpreterError},
    serialize::serialize_module,
};

fn compile(source: &str, mapped: bool) -> VbcModule {
    let parsed = Parser::new(source).parse_module().unwrap();
    let mut config = CodegenConfig::new("calls").with_strict_codegen();
    config.source_map = mapped;
    VbcCodegen::with_config(config)
        .compile_module(&parsed)
        .unwrap()
}

fn body(module: &VbcModule, name: &str) -> List<Instruction> {
    let id = module.find_function_by_name(name).unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize])
        .unwrap()
        .into_iter()
        .collect()
}

fn execute(module: VbcModule, expected: i64) {
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let entry = image.find_function_by_name("calls.run").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        for _ in 0..2 {
            assert_eq!(
                vm.execute_function(entry).unwrap().try_as_i64(),
                Some(expected)
            );
            assert_eq!(vm.state.registers.top(), 0);
            assert_eq!(vm.state.call_stack.depth(), 0);
        }
    }
}

#[test]
fn branch_and_named_results_keep_their_destinations() {
    let source = r#"
        module calls;
        fn adjust(x: Int) -> Int { if x > 7 { x - 4 } else { x + 2 } }
        fn relay(x: Int) -> Int {
            let a = adjust(x);
            let b = adjust(a);
            b + a
        }
        fn run() -> Int { relay(10) * 100 + relay(5) }
    "#;
    let lean = compile(source, false);
    let mapped = compile(source, true);
    let ops = body(&lean, "calls.adjust");
    let outputs: List<_> = ops
        .iter()
        .filter_map(|op| match op {
            Instruction::BinaryI { dst, .. } => Some(*dst),
            _ => None,
        })
        .collect();
    assert_eq!(outputs.len(), 2, "{ops:?}");
    assert_eq!(outputs[0], outputs[1], "{ops:?}");
    assert!(
        !ops.iter().any(|op| matches!(op, Instruction::Mov { .. })),
        "{ops:?}"
    );
    let calls = body(&lean, "calls.relay");
    let direct: List<_> = calls
        .iter()
        .filter_map(|op| match op {
            Instruction::Call { dst, args, .. } => Some((args.start, *dst)),
            _ => None,
        })
        .collect();
    assert_eq!(direct.len(), 2, "{calls:?}");
    assert_eq!(direct[0].0, Reg(0));
    assert_eq!(direct[0].1, direct[1].0, "{calls:?}");
    for name in ["calls.adjust", "calls.relay"] {
        let count = |image, moves| {
            body(image, name)
                .iter()
                .filter(|i| match i {
                    Instruction::Mov { .. } => moves,
                    Instruction::DropTyped { .. } => !moves,
                    _ => false,
                })
                .count()
        };
        assert!(count(&lean, true) < count(&mapped, true));
        assert_eq!(count(&lean, false), count(&mapped, false));
    }
    for image in [lean, mapped] {
        execute(image, 1416);
    }
}

#[test]
fn only_an_ordered_window_is_ready_for_a_direct_call() {
    let source = r#"
        module calls;
        fn combine(a: Int, b: Int) -> Int { a * 10 + b }
        fn ordered(a: Int, b: Int) -> Int { combine(a, b) }
        fn reverse(a: Int, b: Int) -> Int { combine(b, a) }
        fn duplicate(a: Int, b: Int) -> Int { combine(a, a) }
        fn nested(a: Int, b: Int) -> Int { combine(a, combine(b, a)) }
        fn run() -> Int {
            ordered(3, 7) + reverse(3, 7) + duplicate(3, 7) + nested(3, 7)
        }
    "#;
    let image = compile(source, false);
    for name in ["ordered", "reverse", "duplicate", "nested"] {
        let code = body(&image, &format!("calls.{name}"));
        let range = code
            .iter()
            .rev()
            .find_map(|op| match op {
                Instruction::Call { args, .. } => Some(args),
                _ => None,
            })
            .unwrap();
        assert_eq!(range.count, 2);
        assert_eq!(range.start == Reg(0), name == "ordered", "{name}: {code:?}");
    }
    execute(image, 246);
    execute(compile(source, true), 246);
}

#[test]
fn mutation_borrow_and_local_cleanup_stay_separate() {
    let source = r#"
        module calls;
        fn identity(x: Int) -> Int { x }
        fn observe(x: &Int) -> Int { *x }
        fn local(x: Int) -> Int {
            if x > 0 { let a = x + 1; a } else { let a = x - 1; a }
        }
        fn run() -> Int {
            let mut x = 40;
            let previous = identity(x);
            x = 7;
            previous + observe(&x) + local(x) + local(-2)
        }
    "#;
    let image = compile(source, false);
    let code = body(&image, "calls.run");
    assert!(
        code.windows(2).any(|pair| matches!(pair,
            [Instruction::Mov { dst, .. }, Instruction::Call { args, .. }] if args.start == *dst
        )),
        "{code:?}"
    );
    execute(image, 52);
    execute(compile(source, true), 52);
}

#[test]
fn borrowed_slots_and_later_side_effects_still_use_a_snapshot() {
    let source = r#"
        module calls;
        fn bump(p: &mut Int) -> Int { *p = *p + 1; *p }
        fn forward(p: &mut Int) -> Int { bump(p) }
        fn pair(a: Int, b: Int) -> Int { a * 10 + b }
        fn run() -> Int {
            let x = 4;
            let mut count = 0;
            let first = pair(x, forward(&mut count));
            let second = pair(x, forward(&mut count));
            first * 100 + second
        }
    "#;
    for mapped in [false, true] {
        let image = compile(source, mapped);
        let pair = image.find_function_by_name("calls.pair").unwrap();
        let code = body(&image, "calls.run");
        assert_eq!(
            code.windows(3)
                .filter(|ops| matches!(ops,
                    [Instruction::Mov { dst: a, .. }, Instruction::Mov { dst: b, .. },
                     Instruction::Call { func_id, args, .. }]
                        if *func_id == pair.0 && args.start == *a && b.0 == a.0 + 1
                ))
                .count(),
            2,
            "{code:?}"
        );
        let forward = body(&image, "calls.forward");
        assert!(
            forward.iter().any(|op| matches!(op,
                Instruction::Call { args, .. } if args.start != Reg(0)
            )),
            "{forward:?}"
        );
        execute(image, 4142);
    }
}

#[test]
fn generic_calls_and_boxed_integer_results_survive_roundtrip() {
    let source = r#"
        module calls;
        fn keep<T>(x: T) -> T { x }
        fn large(x: Int) -> Int { if x > 0 { x + 2 } else { x - 2 } }
        fn run() -> Int {
            let x = 4503599627370496;
            let large_value = large(x);
            keep<Int>(large_value) - x
        }
    "#;
    let image = compile(source, false);
    assert!(
        body(&image, "calls.run")
            .iter()
            .any(|op| matches!(op, Instruction::CallG { .. }))
    );
    execute(image, 2);
    execute(compile(source, true), 2);
}

#[test]
fn an_argument_read_from_the_context_uses_the_current_provider() {
    let source = r#"
        module calls;
        context protocol Sensor { fn sample() -> Int; }
        type First is ();
        type Second is ();
        implement Sensor for First { fn sample() -> Int { 3 } }
        implement Sensor for Second { fn sample() -> Int { 7 } }
        fn pair(a: Int, b: Int) -> Int { a * 10 + b }
        fn observe(x: Int) -> Int using [Sensor] { pair(x, Sensor.sample()) }
        fn first(x: Int) -> Int { provide Sensor = First; observe(x) }
        fn second(x: Int) -> Int { provide Sensor = Second; observe(x) }
        fn run() -> Int { first(4) * 100 + second(4) }
    "#;
    for mapped in [false, true] {
        let mut image = compile(source, mapped);
        image.resolve_protocol_dispatch();
        let code = body(&image, "calls.observe");
        assert!(
            code.iter()
                .any(|op| matches!(op, Instruction::CtxGet { .. })),
            "{code:?}"
        );
        execute(image, 4347);
    }
}

#[test]
fn a_captured_binding_and_its_shadow_remain_distinct() {
    let source = r#"
        module calls;
        fn bump(x: Int) -> Int { x + 1 }
        fn run() -> Int {
            let x = 5;
            let saved: fn() -> Int = || bump(x);
            let x = bump(x);
            saved() * 10 + bump(x)
        }
    "#;
    for mapped in [false, true] {
        execute(compile(source, mapped), 67);
    }
}

#[test]
fn a_branch_value_outlives_its_local_destructor_exactly_once() {
    let source = r#"
        module calls;
        mount core.base.protocols.Drop;
        type Ticket is { drops: &mut Int };
        implement Drop for Ticket {
            fn drop(&mut self) { *self.drops = *self.drops + 1; }
        }
        fn adjust(x: Int) -> Int { if x > 0 { x + 1 } else { x - 1 } }
        fn run() -> Int {
            let mut count = 0;
            let x = 3;
            let result = if x > 0 {
                let ticket = Ticket { drops: &mut count };
                let a = adjust(x);
                a + x
            } else { x - 1 };
            result * 10 + count
        }
    "#;
    let parsed = Parser::new(source).parse_module().unwrap();
    for mapped in [false, true] {
        let mut config = CodegenConfig::new("calls").with_strict_codegen();
        config.source_map = mapped;
        let mut codegen = VbcCodegen::with_config(config);
        canonical_drop::initialize(&mut codegen);
        let image = codegen.compile_additional_module(&parsed).unwrap();
        execute(image, 71);
    }
}

#[test]
fn an_error_in_the_taken_arm_is_not_a_value_of_the_other_arm() {
    let source = r#"
        module calls;
        fn ratio(x: Int, y: Int) -> Int { if x > 0 { x / y } else { x + 1 } }
        fn relay(x: Int, y: Int) -> Int { let q = ratio(x, y); q }
        fn invalid() -> Int { relay(3, 0) }
        fn valid() -> Int { relay(-3, 0) }
    "#;
    for mapped in [false, true] {
        let module = compile(source, mapped);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let bad = image.find_function_by_name("calls.invalid").unwrap();
            let good = image.find_function_by_name("calls.valid").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            assert!(matches!(
                vm.execute_function(bad),
                Err(InterpreterError::DivisionByZero)
            ));
            vm.reset();
            assert_eq!(vm.execute_function(good).unwrap().try_as_i64(), Some(-2));
        }
    }
}

#[test]
fn integer_calls_inside_a_recording_do_not_change_float_propagation() {
    let source = r#"
        module calls;
        fn offset(n: Int) -> Int { if n > 0 { n + 1 } else { n - 1 } }
        fn square(x: Float) -> Float { x * x }
        fn curve(x: Float) -> Float {
            let n = 2;
            let sign = offset(n);
            if sign > 0 { square(x) + x } else { x }
        }
        fn reverse() -> Float {
            let x = 3.0;
            @vbc(GRAD_BEGIN, x);
            let out: Float = curve(x);
            let tape: Int = @vbc(GRAD_END, out);
            @vbc(GRAD_BACKWARD, tape, 1.0)
        }
        fn forward() -> Float {
            let x = 3.0;
            let scope: Int = @vbc(JVP_BEGIN, x, -2.0);
            let out: Float = curve(x);
            @vbc(JVP_END, scope, out)
        }
    "#;
    for mapped in [false, true] {
        let module = compile(source, mapped);
        let code = body(&module, "calls.curve");
        let square = module.find_function_by_name("calls.square").unwrap();
        assert!(
            code.windows(2).any(|pair| matches!(pair,
                [Instruction::Mov { dst, .. }, Instruction::Call { func_id, args, .. }]
                    if args.start == *dst && *func_id == square.0
            )),
            "{code:?}"
        );
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let reverse = image.find_function_by_name("calls.reverse").unwrap();
            let forward = image.find_function_by_name("calls.forward").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            assert_eq!(
                vm.execute_function(reverse).unwrap().try_as_f64(),
                Some(7.0)
            );
            assert_eq!(
                vm.execute_function(forward).unwrap().try_as_f64(),
                Some(-14.0)
            );
        }
    }
}
