use verum_fast_parser::Parser;
use verum_vbc::codegen::VbcCodegen;
use verum_vbc::interpreter::Interpreter;

fn program(expression: &str) -> verum_ast::Module {
    let src = format!(
        r#"
        type Item<T> is Blank | Full(T);
        type Other<T> is Empty | Entry(T);
        fn consume<T>(sample: Item<T>, other: &Item<T>) -> Int {{
            match *other {{ Item.Blank => 42, Item.Full(_) => 10 }}
        }}
        fn main() -> Int {{
            let a: Item<Int> = Item.Full(2);
            let b: Item<Int> = Item.Blank;
            {expression}
        }}
    "#
    );
    Parser::new(&src).parse_module().expect("parse")
}

fn observed(expression: &str, expected: i64) {
    let original = VbcCodegen::new()
        .compile_module(&program(expression))
        .expect("compile");
    let bytes = verum_vbc::serialize::serialize_module(&original).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [original, wire] {
        let entry = image.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(expected)
        );
    }
}

#[test]
fn typed_local() {
    observed("consume(a, b)", 42);
}
#[test]
fn explicit_borrow() {
    observed("consume(a, &b)", 42);
}
#[test]
fn unit_variant() {
    observed("consume(a, Item.Blank)", 42);
}
#[test]
fn applied_variant() {
    observed("consume(a, Item.Full(20))", 10);
}
#[test]
fn wrong_owner() {
    VbcCodegen::new()
        .compile_module(&program("consume(a, Other.Empty)"))
        .expect_err("wrong owner");
}
#[test]
fn wrong_payload() {
    VbcCodegen::new()
        .compile_module(&program("consume(a, Item.Full(true))"))
        .expect_err("wrong payload");
}
