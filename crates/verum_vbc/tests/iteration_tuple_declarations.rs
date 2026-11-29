//! Erased tuple newtypes require their declared receiver inside a loop.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    interpreter::Interpreter,
};

#[test]
fn declared_product_fields_and_rest_positions_survive_nested_payloads() {
    let ast = Parser::new(r#"
        module consumer;
        type Product<T> is (Int, Bool, T, Int, Bool);
        type State<T> is Present(Product<T>) | Empty;
        fn pick(s: State<Int>) -> Int {
            match s {
                State.Present((first, .., last, true)) => first + last,
                _ => -1,
            }
        }
        fn suffix(p: &Product<Int>) -> Int { let (_, .., last, _) = p; *last }
        fn main() -> Int {
            let p = Product(5, false, 400, 17, true);
            let q = Product(5, false, 400, 17, false);
            pick(State.Present(p)) + suffix(&q) - pick(State.Present(q))
        }
    "#).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer")).compile_module(&ast).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let main = image.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(40));
    }
}

#[test]
fn destructuring_a_conditional_preserves_the_selected_slice_pair() {
    use verum_vbc::{deserialize::deserialize_module, serialize::serialize_module};

    let source = r#"
        module consumer;
        fn choose(a: &[Byte], b: &[Byte]) -> Int {
            let (short, long_) = if a.len() <= b.len() { (a, b) } else { (b, a) };
            (long_[1] as Int) - (short[0] as Int)
        }
        fn main() -> Int {
            let a: [Byte; 1] = [3_u8];
            let b: [Byte; 2] = [4_u8, 77_u8];
            choose(&a, &b) + choose(&b, &a)
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast).unwrap();
    let decoded = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, decoded] {
        let main = image.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(148));
    }
}

#[test]
fn one_conditional_arm_cannot_authorize_an_index_on_the_other() {
    let ast = Parser::new(r#"
        module consumer;
        fn choose(flag: Bool, bytes: &[Byte]) -> Byte {
            let (element, position) = if flag { (bytes, 0) } else { (17, 0) };
            element[position]
        }
    "#).parse_module().unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast).unwrap_err();
    assert!(error.to_string().contains("projection"), "{error}");
}

#[test]
fn a_singleton_tuple_retains_its_slot_across_a_function_call() {
    use verum_vbc::{deserialize::deserialize_module, serialize::serialize_module};

    let source = r#"
        module consumer;
        fn read(value: &(Int,)) -> Int { value.0 }
        fn main() -> Int {
            let single: (Int,) = (42,);
            read(&single)
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast)
        .unwrap();
    let decoded = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, decoded] {
        let main = image.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(42));
    }
}

#[test]
fn collection_tuple_bindings_resolve_each_nominal_receiver() {
    let source = r#"
        module consumer;
        type Left is (Int);
        type Right is (Int);
        implement Left { fn read(&self) -> Int { self.0 } }
        implement Right { fn read(&self) -> Int { self.0 * 10 } }
        type Rows is { items: List<(Left, Right)> };
        implement Rows {
            fn update(&mut self) {
                for (_, value) in self.items.iter_mut() { *value = Right(5); }
            }
            fn total(&self) -> Int {
                let left = Right(1);
                let mut sum = 0;
                for (left, right) in self.items.iter() {
                    sum = sum + left.read() + right.read();
                }
                sum + left.read()
            }
        }
        fn main() -> Int {
            let mut rows = Rows { items: [(Left(2), Right(4))] };
            rows.update();
            rows.total()
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("consumer"))
        .compile_module(&ast)
        .unwrap();
    let main = module.find_function_by_name("consumer.main").unwrap();
    assert_eq!(
        Interpreter::new(Arc::new(module))
            .execute_function(main)
            .unwrap()
            .try_as_i64(),
        Some(62)
    );
}

#[test]
fn a_source_collection_carries_its_tuple_items_into_value_arguments() {
    use verum_ast::{FileId, ItemKind};
    use verum_fast_parser::FastParser;
    use verum_vbc::{
        codegen::ItemFailurePolicy, deserialize::deserialize_module, serialize::serialize_module,
    };

    let parser = FastParser::new();
    let mut collection = parser.parse_module_str(
        include_str!("../../../core/collections/list.vr"), FileId::new(1),
    ).unwrap();
    collection.items.retain(|entry| match &entry.kind {
        ItemKind::Module(module) => module.items.is_none(),
        ItemKind::Type(declaration) => declaration.name.as_str() == "List",
        _ => false,
    });
    let source = r#"
        module consumer;
        mount core.collections.list.List;
        type Payload is Message(Text) | Missing;
        type Packet is { entries: List<(Int, Payload)> };
        fn size(value: Payload) -> Int {
            match value { Payload.Message(text) => text.len(), Payload.Missing => 0 }
        }
        fn total(packet: Packet) -> Int {
            let mut sum = 0;
            for (_, value) in packet.entries { sum = sum + size(value); }
            sum
        }
        fn main() -> Int { total(Packet { entries: [(1, Payload.Message("abc")), (2, Payload.Missing)] }) }
    "#;
    let consumer = parser.parse_module_str(source, FileId::new(2)).unwrap();
    let units = [&collection, &consumer];
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    codegen.initialize();
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    let module = codegen.finalize_module().unwrap();
    let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for checked in [module, wire] {
        let main = checked.find_function_by_name("consumer.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(checked)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(3));
    }
}
