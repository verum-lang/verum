//! T6417. A concrete field of a generic receiver retains its scalar arithmetic.
#![cfg(feature = "codegen")]

use verum_common::{List, Shared};
use verum_fast_parser::Parser;
use verum_vbc::{
    Value, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::{ArithSubOpcode, BinaryIntOp, Instruction},
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn images(source: &str) -> [VbcModule; 2] {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("scalar_selection"));
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .unwrap();
    codegen
        .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = codegen.finalize_module_from_state().unwrap();
    assert!(module.resolve_external_bands().is_empty());
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    [module, wire]
}

fn body(module: &VbcModule, name: &str) -> List<Instruction> {
    let id = module
        .find_function_by_name(name)
        .unwrap_or_else(|| panic!("missing {name}"));
    let function = module.get_function(id).unwrap();
    let start = function.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize])
        .unwrap()
        .into_iter()
        .collect()
}

#[test]
fn a_closed_integer_projection_uses_the_builtin_and_explicit_method_syntax_keeps_its_body() {
    for module in images(
        r#"
        module scalar_selection;
        type Cursor<T> is { value: T };
        type Step is protocol { fn advance(&mut self) -> Int; };
        implement Int { fn add(self, rhs: Int) -> Int { 777 } }
        implement Step for Cursor<Int> {
            fn advance(&mut self) -> Int {
                self.value = self.value + 1;
                self.value
            }
        }
        fn increment(n: Int) -> Int {
            let mut cursor: Cursor<Int> = Cursor { value: n };
            cursor.advance()
        }
        fn via_method(n: Int) -> Int { n.add(1) }
        fn via_poly(n: Int, m: Int) -> Int { @intrinsic("add", n, m) }
    "#,
    ) {
        let ops = body(&module, "scalar_selection.Cursor.advance");
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Instruction::BinaryI {
                    op: BinaryIntOp::Add,
                    ..
                }
            )),
            "{ops:?}"
        );
        assert!(
            !ops.iter().any(|op| matches!(op, Instruction::CallM { .. })),
            "{ops:?}"
        );
        let poly = body(&module, "scalar_selection.via_poly");
        assert!(
            poly.iter()
                .any(|op| matches!(op, Instruction::ArithExtended { sub_op, .. }
            if *sub_op == ArithSubOpcode::PolyAdd as u8)),
            "{poly:?}"
        );

        let increment = module
            .find_function_by_name("scalar_selection.increment")
            .unwrap();
        let method = module
            .find_function_by_name("scalar_selection.via_method")
            .unwrap();
        let poly = module
            .find_function_by_name("scalar_selection.via_poly")
            .unwrap();
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        for n in [
            41,
            (1_i64 << 47) - 1,
            -(1_i64 << 47) - 1,
            (1_i64 << 55) + 7,
            -(1_i64 << 55),
        ] {
            let value = Value::from_i64(n);
            let result = vm.execute_function_with_args(increment, &[value]).unwrap();
            let expected = vm
                .execute_function_with_args(poly, &[value, Value::from_i64(1)])
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(n + 1), "operand {n}");
            assert_eq!(result.try_as_i64(), expected.try_as_i64());
            assert_eq!(result.is_boxed_int(), Value::from_i64(n + 1).is_boxed_int());
            assert_eq!(
                vm.execute_function_with_args(method, &[value])
                    .unwrap()
                    .try_as_i64(),
                Some(777)
            );
        }
    }
}

#[test]
fn the_same_generic_fields_follow_their_instantiated_declarations() {
    for module in images(
        r#"
        module scalar_selection;
        type Add<Rhs = Self> is protocol {
            type Output;
            fn add(self, rhs: Rhs) -> Self.Output;
        };
        type Number is { n: Int };
        implement Int { fn add(self, rhs: Int) -> Int { 777 } }
        implement Add for Number {
            type Output = Int;
            fn add(self, rhs: Self) -> Int { self.n - rhs.n }
        }
        type Pair<T> is { first: T, second: T };
        implement Pair<Int> {
            fn combine_int(&self) -> Int { self.first + self.second }
        }
        implement Pair<Number> {
            fn combine_record(&self) -> Int { self.first + self.second }
        }
        fn actual() -> Int {
            let a: Pair<Int> = Pair { first: 31, second: 11 };
            let b: Pair<Number> = Pair { first: Number { n: 31 }, second: Number { n: 11 } };
            a.combine_int() * 100 + b.combine_record()
        }
    "#,
    ) {
        let ints = body(&module, "scalar_selection.Pair.combine_int");
        assert!(
            ints.iter().any(|op| matches!(
                op,
                Instruction::BinaryI {
                    op: BinaryIntOp::Add,
                    ..
                }
            )),
            "{ints:?}"
        );
        let records = body(&module, "scalar_selection.Pair.combine_record");
        assert!(
            records
                .iter()
                .any(|op| matches!(op, Instruction::CallM { .. })),
            "{records:?}"
        );
        let id = module
            .find_function_by_name("scalar_selection.actual")
            .unwrap();
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(4220));
    }
}

#[test]
fn an_overloaded_record_and_an_open_protocol_keep_their_selected_operations() {
    for module in images(
        r#"
        module scalar_selection;
        type Add<Rhs = Self> is protocol {
            type Output;
            fn add(self, rhs: Rhs) -> Self.Output;
        };
        type Number is { n: Int };
        static mut SEQUENCE: Int = 0;
        implement Add for Number {
            type Output = Number;
            fn add(self, rhs: Self) -> Number {
                unsafe { SEQUENCE = SEQUENCE * 10 + rhs.n; }
                Number { n: self.n - rhs.n }
            }
        }
        fn known(x: Number, y: Number) -> Number { x + y }
        fn generic<T: Add<Output = T>>(x: T, y: T) -> T { x + y }
        fn actual() -> Int {
            unsafe { SEQUENCE = 0; }
            let a: Number = known(Number { n: 12 }, Number { n: 3 });
            let b: Number = generic(Number { n: 10 }, Number { n: 2 });
            if unsafe { SEQUENCE } != 32 { return 0; }
            a.n * 100 + b.n
        }
    "#,
    ) {
        for name in ["scalar_selection.known", "scalar_selection.generic"] {
            let ops = body(&module, name);
            assert!(
                ops.iter().any(|op| matches!(op, Instruction::CallM { .. })),
                "{name} {ops:?}"
            );
        }
        let id = module
            .find_function_by_name("scalar_selection.actual")
            .unwrap();
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(908));
    }
}
