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
fn block_results_copy_static_and_outer_places_before_leaving_the_scope() {
    let source = r#"
        type Leaf is { value: Int };
        type Header is { nested: Leaf };
        static mut ORIGINAL: Header = Header { nested: Leaf { value: 73 } };
        fn alter(mut value: Header) -> Int { value.nested.value = 5; value.nested.value }
        fn main() -> Int {
            let mut saved = unsafe { ORIGINAL };
            saved.nested.value = 9;
            if unsafe { ORIGINAL.nested.value } != 73 { return -1; }
            if alter(unsafe { ORIGINAL }) != 5 { return -2; }
            if unsafe { ORIGINAL.nested.value } != 73 { return -3; }
            let mut second = { (saved) };
            second.nested.value = 13;
            if saved.nested.value != 9 { return -4; }
            let mut leaf = { second.nested };
            leaf.value = 17;
            if second.nested.value != 13 { return -5; }
            unsafe { ORIGINAL.nested.value }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let product = VbcCodegen::new().compile_module(&ast).unwrap();
    for module in declared_list::source_and_wire(product) {
        let main = module.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn nested_blocks_cannot_transfer_a_static_exclusive_owner() {
    for use_site in ["let saved = unsafe { ORIGINAL }; saved.value", "use_ticket({ ORIGINAL })"] {
        let source = format!(
            "type affine Ticket is {{ value: Int }};
             static ORIGINAL: Ticket = Ticket {{ value: 73 }};
             fn use_ticket(ticket: Ticket) -> Int {{ ticket.value }}
             fn main() -> Int {{ {use_site} }}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let err = VbcCodegen::new().compile_module(&ast).expect_err("cell retains ownership");
        assert!(err.to_string().contains("exclusive borrowed owner"), "{err}");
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
fn byte_list_cell_set_owns_its_bytes_after_an_independent_write() {
    use verum_vbc::instruction::MemSubOpcode;

    // Same intrinsic as core.base.cell.Cell.set. Exercise the actual place
    // directly: an outer typed call could already have copied the argument.
    let source = declared_list::compile_consumer(r#"
        module consumer;
        mount core.collections.list.List;
        type Holder is { item: List<Byte> };
        fn probe() -> Int {
            let mut original: List<Byte> = @byte_list_with_capacity(24);
            original.push(73 as Byte);
            let mut saved = Holder { item: [] };
            @vbc(CELL_SET, saved, original);
            original[0] = 99 as Byte;
            (saved.item[0] as Int) * 100 + (original[0] as Int)
        }
    "#);
    for module in declared_list::source_and_wire(source) {
        let entry = module.find_function_by_name("consumer.probe").unwrap();
        let function = module.get_function(entry).unwrap();
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let ops = decode_instructions(&module.bytecode[start..end]).unwrap();
        assert!(ops.iter().any(|op| matches!(
            op, Instruction::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::NewByteList as u8
        )));
        assert!(ops.windows(2).any(|pair| matches!(
            pair,
            [Instruction::Clone { dst, .. }, Instruction::SetF { value, field_idx: 0, .. }]
                if value == dst
        )), "probe must reach the untyped copy consumed by CELL_SET");
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let actual = vm.execute_function(entry).unwrap();
        assert_eq!(actual.try_as_i64(), Some(7399));
    }
}

#[test]
fn packed_array_copies_preserve_their_encoding_and_own_their_bytes() {
    assert_eq!(execute(include_str!("fixtures/packed_array_copy.vr")), 73);
}

#[test]
fn word_witnesses_share_scalar_values_but_keep_machine_specific_layout() {
    use verum_common::ResourceDiscipline;
    use verum_vbc::{
        VbcModule,
        array_storage::PackedElement,
        copy_plan::{self, CopyNode},
        drop_plan::{self, DropPlan},
        instruction::LayoutProperty,
        target_layout::TargetLayout,
        type_layout::query_for_target,
    };

    let module = VbcModule::new("word_storage".into());
    for (word, carrier) in [
        (TypeId::WORD_UNSIGNED, TypeId::U64),
        (TypeId::WORD_SIGNED, TypeId::I64),
    ] {
        let value = TypeRef::Concrete(word);
        let scalar = TypeRef::Concrete(carrier);
        assert_eq!(module.resource_discipline(&value), ResourceDiscipline::Unrestricted);
        assert!(matches!(copy_plan::build(&module, &value).unwrap().nodes[0], CopyNode::Identity));
        assert!(matches!(drop_plan::build(&module, &value), Ok(DropPlan::Ignore)));
        assert!(drop_plan::has_trivial_cleanup(&value));
        assert_eq!(module.type_identity(&value).unwrap(), module.type_identity(&scalar).unwrap());
        assert_eq!(module.heap_element_identity(&value).unwrap(), module.heap_element_identity(&scalar).unwrap());

        let array = TypeRef::Array { element: Box::new(value), length: 2 };
        let plan = copy_plan::build(&module, &array).unwrap();
        let CopyNode::Array { element, fixed_length: Some(2), packed } = &plan.nodes[0] else {
            panic!("expected a fixed array copy for {word:?}");
        };
        assert!(matches!(plan.nodes[element.0], CopyNode::Identity));
        assert_eq!(*packed, Some(PackedElement { width: 8, float: false }));
        for bytes in [2, 4, 8] {
            let layout = TargetLayout::new((bytes, 2), (4, 2), [1, 2, 2, 2, 2], [2, 2], 1).unwrap();
            assert_eq!(query_for_target(&module, &array, LayoutProperty::Size, &layout), Some(bytes * 2));
        }
    }
    let signed = TypeRef::Concrete(TypeId::WORD_SIGNED);
    let unsigned = TypeRef::Concrete(TypeId::WORD_UNSIGNED);
    assert_ne!(module.type_identity(&signed).unwrap(), module.type_identity(&unsigned).unwrap());
    assert_ne!(module.heap_element_identity(&signed).unwrap(), module.heap_element_identity(&unsigned).unwrap());

    for invalid in [
        TypeRef::Concrete(TypeId::PTR),
        TypeRef::Concrete(TypeId::RESERVED),
        TypeRef::Instantiated { base: TypeId::WORD_SIGNED, args: Default::default() },
        TypeRef::Instantiated { base: TypeId::WORD_UNSIGNED, args: vec![signed] },
    ] {
        assert_eq!(module.resource_discipline(&invalid), ResourceDiscipline::Unknown);
        assert!(copy_plan::build(&module, &invalid).is_err());
        assert!(drop_plan::build(&module, &invalid).is_err());
        assert!(module.type_identity(&invalid).is_err());
        assert!(module.heap_element_identity(&invalid).is_err());
        assert_eq!(PackedElement::for_element(&invalid), None);
    }
}

#[test]
fn generic_word_array_copies_preserve_the_packed_input_across_reload() {
    let module = wire(r#"
        fn snapshot<T>(input: &T) -> T {
            let copied = *input;
            copied
        }
        fn main() -> Int {
            let sizes: [USize; 2] = [13, 21];
            let offsets: [ISize; 2] = [-8, 5];
            let mut a: [USize; 2] = snapshot<[USize; 2]>(&sizes);
            let mut b: [ISize; 2] = snapshot<[ISize; 2]>(&offsets);
            a[0] = 34;
            b[1] = -1;
            if sizes[0] != 13 || offsets[1] != 5 { return -1; }
            if a[0] != 34 || a[1] != 21 || b[0] != -8 || b[1] != -1 { return -2; }
            73
        }
    "#);
    let body = decode_instructions(&module.bytecode).unwrap();
    assert!(body.iter().any(|op| matches!(op, Instruction::CloneTyped { type_ref: TypeRef::Generic(_), .. })));
    for word in [TypeId::WORD_UNSIGNED, TypeId::WORD_SIGNED] {
        assert!(body.iter().any(|op| matches!(op,
            Instruction::CallG { type_args, .. }
                if matches!(type_args.as_slice(), [TypeRef::Array { element, length: 2 }]
                    if element.as_ref() == &TypeRef::Concrete(word))
        )), "missing array witness for {word:?}");
    }
    let entry = module.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
}

#[test]
fn dereferenced_arrays_copy_the_entire_borrowed_range() {
    let source = r#"
        type Leaf is { value: Int };
        fn change(first: &[Byte; 35]) -> Byte {
            let mut second: [Byte; 35] = *first;
            second[34] = second[34] ^ 1;
            second[34]
        }
        fn change_words(first: &[UInt16; 2]) -> UInt16 {
            let mut copy = *first;
            copy[1] = copy[0];
            copy[1]
        }
        fn change_leaves(first: &[Leaf; 2]) -> Int {
            let mut copy = *first;
            copy[1].value = copy[0].value;
            copy[1].value
        }
        fn empty(first: &[Byte; 0]) -> [Byte; 0] { *first }
        fn main() -> Int {
            let bytes = [71_u8; 35];
            let words: [UInt16; 2] = [65535, 32768];
            let leaves: [Leaf; 2] = [Leaf { value: 8 }, Leaf { value: 12 }];
            let zero: [Byte; 0] = [0_u8; 0];
            if change(&bytes) != 70_u8 || bytes[34] != 71_u8 { return -1; }
            if change_words(&words) != 65535 || words[1] != 32768 { return -2; }
            if change_leaves(&leaves) != 8 || leaves[1].value != 12 { return -3; }
            if empty(&zero).len() != 0 { return -4; }
            73
        }
    "#;
    let product = VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
    for module in declared_list::source_and_wire(product) {
        let entry = module.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn borrowed_array_copies_check_the_live_owner_format_and_exact_extent() {
    use verum_vbc::value::{Capabilities, ThinRef, Value};
    let source = r#"
        fn range(xs: &[Byte; 36]) -> &[Byte] { &xs[1..] }
        fn words(xs: &[UInt32; 36]) -> &[UInt32] { &xs[1..] }
        fn copy(xs: &[Byte; 35]) -> [Byte; 35] { *xs }
        fn floats(xs: &[Float32; 35]) -> [Float32; 35] { *xs }
        fn ends(xs: &[Byte; 35]) -> Int { (xs[0] as Int) * 100 + (xs[34] as Int) }
        fn empty_words(xs: [UInt32; 0]) -> [UInt32; 0] { let copied = xs; copied }
    "#;
    let product = VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
    for module in declared_list::source_and_wire(product) {
        let copy = module.find_function_by_name("copy").unwrap();
        let range = module.find_function_by_name("range").unwrap();
        let words = module.find_function_by_name("words").unwrap();
        let floats = module.find_function_by_name("floats").unwrap();
        let ends = module.find_function_by_name("ends").unwrap();
        let empty_words = module.find_function_by_name("empty_words").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let owner = vm.state.heap.alloc_with_init(TypeId::U8, 36, |bytes| {
            for (index, byte) in bytes.iter_mut().enumerate() { *byte = index as u8; }
        }).unwrap();
        let bytes = Value::from_ptr(owner.as_ptr());
        let view = vm.execute_function_with_args(range, &[bytes]).unwrap();
        let copied = vm.execute_function_with_args(copy, &[view]).unwrap();
        assert_eq!(vm.execute_function_with_args(ends, &[copied]).unwrap().try_as_i64(), Some(135));

        let mut shorter = view.try_as_fat_ref().unwrap();
        shorter.metadata -= 1;
        let error = vm.execute_function_with_args(copy, &[Value::from_fat_ref(shorter)]).unwrap_err();
        assert!(error.to_string().contains("extent differs"), "{error}");

        let integers = vm.state.heap.alloc(TypeId::U32, 36 * 4).unwrap();
        let wrong_format = vm.execute_function_with_args(words, &[Value::from_ptr(integers.as_ptr())]).unwrap();
        let error = vm.execute_function_with_args(copy, &[wrong_format]).unwrap_err();
        assert!(error.to_string().contains("encoding or extent differs"), "{error}");
        let error = vm.execute_function_with_args(floats, &[wrong_format]).unwrap_err();
        assert!(error.to_string().contains("encoding or extent differs"), "{error}");

        let empty_bytes = vm.state.heap.alloc_array(TypeId::BYTE_LIST, 3).unwrap();
        // SAFETY: the fresh descriptor has exactly three writable Value slots.
        unsafe {
            empty_bytes.data_ptr().cast::<Value>()
                .copy_from_nonoverlapping([Value::from_i64(0); 3].as_ptr(), 3);
        }
        let error = vm.execute_function_with_args(empty_words, &[Value::from_ptr(empty_bytes.as_ptr())]).unwrap_err();
        assert!(error.to_string().contains("packed byte storage differs"), "{error}");

        let mut raw = view.try_as_fat_ref().unwrap();
        raw.offset = 0;
        let error = vm.execute_function_with_args(copy, &[Value::from_fat_ref(raw)]).unwrap_err();
        assert!(error.to_string().contains("requires its allocation owner"), "{error}");

        let mut unreadable = view.try_as_fat_ref().unwrap();
        unreadable.thin = ThinRef::new(unreadable.ptr(), unreadable.generation(), unreadable.epoch(), Capabilities(0));
        let error = vm.execute_function_with_args(copy, &[Value::from_fat_ref(unreadable)]).unwrap_err();
        assert!(matches!(error, verum_vbc::interpreter::InterpreterError::CapabilityDenied { .. }), "{error}");

        // SAFETY: this is the live allocation returned above. The next
        // invocation must validate its retired generation before reading it.
        unsafe { vm.state.heap.free(owner) };
        let error = vm.execute_function_with_args(copy, &[view]).unwrap_err();
        assert!(matches!(error, verum_vbc::interpreter::InterpreterError::CbgrViolation { .. }), "{error}");
    }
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

#[test]
fn repeated_record_owns_each_nested_field_and_evaluates_the_seed_once() {
    let source = r#"
        type Entry is { value: Int };
        type Slot is { event: Entry };
        fn next(calls: &mut Int) -> Slot {
            *calls = *calls + 1;
            Slot { event: Entry { value: *calls } }
        }
        fn main() -> Int {
            let mut calls = 0;
            let empty: [Slot; 0] = [next(&mut calls); 0];
            let one: [Slot; 1] = [next(&mut calls); 1];
            let mut many: [Slot; 2] = [next(&mut calls); 2];
            if calls != 3 || one[0].event.value != 2 || many[1].event.value != 3 { return -1; }
            many[0].event = Entry { value: 7 };
            if many[1].event.value != 3 { return -2; }
            many[1].event = Entry { value: 9 };
            many[0].event.value * 10 + many[1].event.value
        }
    "#;
    assert_eq!(execute(source), 79);
}

#[test]
fn repeated_reference_retains_the_original_referent() {
    use verum_vbc::value::{Capabilities, ThinRef, Value};
    let module = wire(r#"
        fn select_item(value: &Int, index: Int) -> &Int {
            let items: [&Int; 2] = [value; 2];
            items[index]
        }
    "#);
    let entry = module.find_function_by_name("select_item").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    let mut target = Value::from_i64(73);
    let address = std::ptr::from_mut(&mut target).cast();
    let snapshot = ThinRef::new(address, 0, 0, Capabilities::READ_ONLY);
    let original = Value::from_thin_ref(snapshot);
    for index in 0..2 {
        let result = vm.execute_function_with_args(entry, &[original, Value::from_i64(index)]).unwrap();
        let reference = result.try_as_thin_ref().expect("borrowed result");
        assert_eq!(reference.ptr, address);
        assert_eq!(reference.capabilities(), snapshot.capabilities());
    }
}

#[test]
fn array_repetitions_with_exclusive_elements_require_a_single_transfer() {
    let run = r#"
        type affine Token is { value: Int };
        fn main() -> Int {
            let values: [Token; 1] = [Token { value: 73 }; 1];
            values[0].value
        }
    "#;
    let module = wire(run);
    let entry = module.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 73);
    let invalid = run.replace("; 1]", "; 2]");
    let ast = Parser::new(&invalid).parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).expect_err("affine element cannot be duplicated");
    assert!(error.to_string().contains("cannot duplicate an exclusive element"), "{error}");
}

#[test]
fn negative_array_counts_are_rejected_before_filling() {
    use verum_vbc::value::Value;
    let source = r#"
        type Entry is { value: Int };
        fn fill(count: Int) -> Int {
            let entries = [Entry { value: 73 }; count];
            count
        }
    "#;
    let decoded = wire(source);
    let entry = decoded.find_function_by_name("fill").unwrap();
    let mut vm = Interpreter::try_new_validated(decoded.into()).unwrap();
    let error = vm.execute_function_with_args(entry, &[Value::from_i64(-1)]).unwrap_err();
    assert!(error.to_string().contains("nonnegative"), "{error}");
    let literal = source.replace("; count]", "; -1]");
    let ast = Parser::new(&literal).parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(error.to_string().contains("nonnegative"), "{error}");
}
