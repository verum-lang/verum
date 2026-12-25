use verum_mlir::{
    Context, Error,
    ir::{
        Attribute, Block, BlockLike, Location, Type, ValueLike,
        operation::{OperationBuilder, OperationLike, OperationMutLike},
    },
};

#[test]
fn a_reborrow_can_edit_the_sibling_without_replacing_either_operation() {
    let context = Context::new();
    context.set_allow_unregistered_dialects(true);
    let location = Location::unknown(&context);
    let mut block = Block::new(&[]);
    for name in ["test.first", "test.second"] {
        block.append_operation(OperationBuilder::new(name, location).build().unwrap());
    }
    let mut first = block.first_operation_mut().unwrap();
    let first_identity = first.to_raw().ptr;
    let mut next = first.next_in_block_mut().unwrap();
    let second_identity = next.to_raw().ptr;
    next.set_attribute("marker", Attribute::unit(&context))
        .unwrap();
    assert!(next.next_in_block_mut().is_none());
    assert!(!first.has_attribute("marker"));
    let first = block.first_operation().unwrap();
    let next = first.next_in_block().unwrap();
    assert_eq!(first.to_raw().ptr, first_identity);
    assert_eq!(next.to_raw().ptr, second_identity);
    assert!(next.has_attribute("marker"));
}

#[test]
fn foreign_handles_are_rejected_before_mutating_an_attached_operation_or_argument() {
    let owner = Context::new();
    owner.set_allow_unregistered_dialects(true);
    let location = Location::unknown(&owner);
    let original = Type::index(&owner);
    let mut block = Block::new(&[(original, location)]);
    block.append_operation(
        OperationBuilder::new("test.owner", location)
            .build()
            .unwrap(),
    );
    {
        let other = Context::new();
        assert!(matches!(
            block.argument(0).unwrap().set_type(Type::float32(&other)),
            Err(Error::ContextMismatch(_))
        ));
        let mut op = block.first_operation_mut().unwrap();
        assert!(matches!(
            op.set_attribute("marker", Attribute::unit(&other)),
            Err(Error::ContextMismatch(_))
        ));
    }
    let argument = block.argument(0).unwrap();
    assert_eq!(argument.r#type(), original);
    argument.set_type(Type::float32(&owner)).unwrap();
    assert_eq!(argument.r#type(), Type::float32(&owner));
    assert!(!block.first_operation().unwrap().has_attribute("marker"));
}
