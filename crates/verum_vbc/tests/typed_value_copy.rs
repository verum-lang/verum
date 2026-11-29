//! Typed copies preserve nested ownership and reject absent declaration authority.
#![cfg(feature = "codegen")]
use verum_common::List;
use verum_fast_parser::Parser;
#[path = "fixtures/declared_list.rs"]
mod declared_list;
use verum_vbc::{
    Instruction, Reg, TypeId, TypeRef,
    bytecode::{decode_instructions, encode_instruction},
    bytecode_remap::{IdRemap, rewrite_instruction_ids},
    codegen::VbcCodegen,
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn wire(source: &str) -> verum_vbc::VbcModule {
    let ast = Parser::new(source).parse_module().expect("valid source");
    let module = VbcCodegen::new().compile_module(&ast).expect("source VBC");
    let module = deserialize_module(&serialize_module(&module).expect("serialize")).expect("reload");
    verum_vbc::validate::validate_module(&module).expect("validated wire");
    module
}
fn execute(source: &str) -> i64 {
    let module = wire(source);
    assert!(decode_instructions(&module.bytecode).unwrap().iter().any(|instruction|
        matches!(instruction, Instruction::CloneTyped { .. })), "the actual source copy uses declaration evidence");
    let entry = module.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).expect("validated interpreter entry");
    vm.execute_function(entry).expect("executed source").try_as_i64().unwrap()
}

#[test]
fn a_static_record_retains_its_nested_storage_across_owned_uses() {
    let source = r#"
        type Leaf is { value: Int };
        type Header<T> is { nested: T };
        type Snapshot is { ORIGINAL: Header<Leaf> };
        static ORIGINAL: Header<Leaf> = Header { nested: Leaf { value: 73 } };
        static SAVED: Header<Leaf> = ORIGINAL;
        fn alter(mut input: Header<Leaf>) -> Int { input.nested.value = 7; input.nested.value }
        fn snapshot() -> Header<Leaf> { ORIGINAL }
        fn shadow(ORIGINAL: Int) -> Int { let observed = &ORIGINAL; *observed }
        fn main() -> Int {
            if alter(ORIGINAL) != 7 || ORIGINAL.nested.value != 73 { return -1; }
            let mut saved = snapshot();
            saved.nested.value = 9;
            let mut shorthand = Snapshot { ORIGINAL };
            shorthand.ORIGINAL.nested.value = 17;
            let mut other = ORIGINAL;
            other.nested.value = 11;
            if saved.nested.value != 9 || other.nested.value != 11 || shadow(13) != 13 { return -2; }
            if alter(SAVED) != 7 || SAVED.nested.value != 73 { return -3; }
            ORIGINAL.nested.value
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let product = VbcCodegen::new().compile_module(&ast).unwrap();
    for module in declared_list::source_and_wire(product) {
        let initializer = module.find_function_by_name("__tls_init_ORIGINAL").unwrap();
        assert!(matches!(module.get_function(initializer).unwrap().return_type, TypeRef::Instantiated { .. }));
        let main = module.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn imported_static_cells_use_the_relocated_declaration_for_owned_calls() {
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy};
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("provider"));
    let source = Parser::new(r#"
        module provider;
        public type Leaf is { value: Int };
        public type Cell<T> is { item: T };
        public static ORIGINAL: Cell<Leaf> = Cell { item: Leaf { value: 73 } };
    "#).parse_module().unwrap();
    let source = producer.compile_module(&source).unwrap();
    let library = deserialize_module(&serialize_module(&source).unwrap()).unwrap();
    let app = Parser::new(r#"
        module app;
        mount provider.{Cell, Leaf, ORIGINAL};
        fn alter(mut cell: Cell<Leaf>) -> Int { cell.item.value = 7; cell.item.value }
        fn probe() -> Int { if alter(ORIGINAL) == 7 { ORIGINAL.item.value } else { 0 } }
    "#).parse_module().unwrap();
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("app"));
    let mut exports = verum_vbc::codegen::SourceExports::default();
    producer.publish_source_exports(&mut exports);
    consumer.set_source_exports(std::sync::Arc::new(exports));
    consumer.import_functions(&producer.export_functions());
    consumer.import_archive_module_types(&library);
    let ids = library.functions.iter().map(|f| (f.id.0, f.id)).collect();
    consumer.merge_archive_function_bodies(&library, &ids);
    consumer.collect_unit_declarations(&[&app]).unwrap();
    consumer.compile_unit_items(&[&app], ItemFailurePolicy::Strict).unwrap();
    for module in declared_list::source_and_wire(consumer.finalize_module_from_state().unwrap()) {
        let probe = module.find_function_by_name("app.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn a_static_exclusive_record_cannot_be_transferred_by_value() {
    let ast = Parser::new(r#"
        type affine Ticket is { value: Int };
        static ORIGINAL: Ticket = Ticket { value: 73 };
        fn use_ticket(ticket: Ticket) -> Int { ticket.value }
        fn main() -> Int { use_ticket(ORIGINAL) }
    "#).parse_module().unwrap();
    let err = VbcCodegen::new().compile_module(&ast).expect_err("cell retains ownership");
    assert!(err.to_string().contains("exclusive borrowed owner"), "{err}");
}

#[test]
fn owned_record_fields_survive_an_independent_nested_mutation() {
    assert_eq!(execute(r#"
        type Leaf is { value: Int };
        type Branch is { leaf: Leaf };
        fn main() -> Int {
            let mut first = Branch { leaf: Leaf { value: 73 } };
            let second = first;
            first.leaf.value = 0;
            second.leaf.value
        }
    "#), 73);
}

#[test]
fn borrowed_fields_remain_references_to_the_original_scalar() {
    assert_eq!(execute(r#"
        type Borrowed is { value: &Int };
        fn observe(value: &Int) -> Int {
            let first = Borrowed { value: value };
            let second = first;
            *second.value
        }
        fn main() -> Int { let original = 73; observe(&original) }
    "#), 73);
}

#[test]
fn immutable_text_survives_replacement_of_its_copied_sum_owner() {
    assert_eq!(execute(r#"
        type Choice is Empty | Full(Text);
        fn main() -> Int {
            let mut first = Choice.Full("retained");
            let second = first;
            first = Choice.Empty;
            match second {
                Full(text) => if text == "retained" {73} else {0},
                Empty => 0,
            }
        }
    "#), 73);
}

#[test]
fn repeated_owned_children_are_copied_independently() {
    assert_eq!(execute(r#"
        type Leaf is { value: Int };
        type Pair is { left: Leaf, right: Leaf };
        fn main() -> Int {
            let leaf = Leaf { value: 73 };
            let first = Pair { left: leaf, right: leaf };
            let mut second = first;
            second.left.value = 0;
            second.right.value
        }
    "#), 73);
}

#[test]
fn recursively_owned_lists_keep_their_children_after_the_source_is_updated() {
    let source = declared_list::compile_consumer(r#"
        module consumer;
        mount core.collections.list.List;
        type Node is Leaf(Int) | Children(List<Node>);
        type Tree is { roots: List<Node> };
        fn probe() -> Int {
            let leaves: List<Node> = [Node.Leaf(73)];
            let roots: List<Node> = [Node.Children(leaves)];
            let mut tree = Tree { roots };
            let saved = tree;
            tree.roots[0] = Node.Leaf(0);
            match saved.roots[0] {
                Children(branch) => match branch[0] { Leaf(n) => n, Children(_) => -2 },
                Leaf(_) => -1,
            }
        }
    "#);
    for module in declared_list::source_and_wire(source) {
        let entry = module.find_function_by_name("consumer.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).expect("validated recursive layout");
        let value = vm.execute_function(entry).expect("deep copy and independent write");
        assert_eq!(value.try_as_i64(), Some(73));
    }
}

#[test]
fn array_elements_have_independent_nested_value_storage() {
    assert_eq!(execute(r#"
        type Leaf is { value: Int };
        fn main() -> Int {
            let mut first = [Leaf { value: 73 }];
            let second = first;
            first[0].value = 0;
            second[0].value
        }
    "#), 73);
}

#[test]
fn packed_array_copies_preserve_their_encoding_and_own_their_bytes() {
    assert_eq!(execute(include_str!("fixtures/packed_array_copy.vr")), 73);
}

#[test]
fn copy_wire_preserves_borrowed_qualifiers_and_truncation_is_refused() {
    let instruction = Instruction::CloneTyped {
        dst: Reg(300), src: Reg(301),
        type_ref: TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(TypeId(9000))),
            mutability: verum_vbc::types::Mutability::Immutable,
            tier: verum_vbc::types::CbgrTier::Tier1,
        },
    };
    let mut bytes = List::<u8>::new().into();
    encode_instruction(&instruction, &mut bytes);
    assert_eq!(&bytes[..2], &[0x1f, 0x0f]);
    for end in 1..bytes.len() { assert!(decode_instructions(&bytes[..end]).is_err(), "accepted truncation {end}"); }
    assert_eq!(decode_instructions(&bytes).unwrap(), [instruction.clone()]);
    struct Shift;
    impl IdRemap for Shift { fn map_type_id(&self, id: TypeId) -> TypeId { TypeId(id.0 + 50) } }
    let mut remapped = instruction;
    rewrite_instruction_ids(&mut remapped, &Shift);
    let Instruction::CloneTyped { type_ref: TypeRef::Reference { inner, .. }, .. } = remapped else { panic!("lost reference carrier") };
    assert_eq!(*inner, TypeRef::Concrete(TypeId(9050)));
}

#[test]
fn affine_owner_and_unknown_slot_never_grant_copy_authority() {
    let module = wire("type affine Ticket is { value: Int }; fn main() -> Int { 73 }");
    let ticket = module.types.iter().find(|declaration| module.get_string(declaration.name).is_some_and(|name| name == "Ticket" || name.ends_with(".Ticket"))).unwrap();
    assert!(verum_vbc::copy_plan::build(&module, &TypeRef::Concrete(ticket.id)).is_err());
    assert!(verum_vbc::copy_plan::build(&module, &TypeRef::Concrete(TypeId(9000))).is_err());
}
