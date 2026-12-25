use verum_mlir::{
    Context, Error,
    ir::{
        Attribute, Block, BlockLike, Identifier, Location, Region, RegionLike, Type, Value,
        ValueLike,
        operation::{OperationBuilder, OperationLike},
    },
};
use verum_mlir_sys::{mlirOpOperandIsNull, mlirValueGetFirstUse};

#[test]
fn reject_mixed_contexts_before_constructing_native_state() {
    let context = Context::new();
    let other = Context::new();
    context.set_allow_unregistered_dialects(true);
    let loc = Location::unknown(&context);
    let ty = Type::index(&other);
    let block = Block::new(&[(ty, Location::unknown(&other))]);
    let value = Value::from(block.argument(0).unwrap());
    let start = || OperationBuilder::new("test.new", loc);
    for builder in [
        start().add_results(&[ty]),
        start().add_operands(&[value]),
        start().add_attributes(&[(Identifier::new(&other, "x"), Attribute::unit(&context))]),
        start().add_attributes(&[(Identifier::new(&context, "x"), Attribute::unit(&other))]),
    ] {
        assert!(matches!(builder.build(), Err(Error::ContextMismatch(_))));
    }
    // SAFETY: the argument and both contexts are still alive.
    assert!(unsafe { mlirOpOperandIsNull(mlirValueGetFirstUse(value.to_raw())) });
}

#[test]
fn dropping_or_rejecting_a_builder_releases_the_regions_and_their_ssa_uses() {
    let context = Context::new();
    context.set_allow_unregistered_dialects(true);
    let loc = Location::unknown(&context);
    let ty = Type::index(&context);
    let owner = Block::new(&[(ty, loc)]);
    let value = Value::from(owner.argument(0).unwrap());
    let used = || {
        // SAFETY: the defining block stays alive throughout the test. Each
        // observation queries a fresh use handle and retains no native borrow.
        unsafe { !mlirOpOperandIsNull(mlirValueGetFirstUse(value.to_raw())) }
    };
    let region = || {
        let region = Region::new();
        let block = region.append_block(Block::new(&[]));
        block.append_operation(
            OperationBuilder::new("test.use", loc)
                .add_operands(&[value])
                .build()
                .unwrap(),
        );
        region
    };

    assert!(!used());
    let pending = OperationBuilder::new("test.pending", loc).add_regions([region()]);
    assert!(used());
    drop(pending);
    assert!(!used());

    let pending = OperationBuilder::new("test.pending", loc).add_regions_vec(vec![
        region(),
        region(),
        region(),
    ]);
    assert!(used());
    drop(pending);
    assert!(!used());

    let invalid = OperationBuilder::new("test.conflict", loc)
        .add_regions([region()])
        .enable_result_type_inference()
        .add_results(&[ty]);
    assert!(used());
    assert!(matches!(invalid.build(), Err(Error::OperationBuild)));
    assert!(!used());

    let operation = OperationBuilder::new("test.container", loc)
        .add_regions([region()])
        .add_regions_vec(vec![region(), region()])
        .build()
        .unwrap();
    assert_eq!(operation.region_count(), 3);
    for child in operation.regions() {
        let block = child.first_block().unwrap();
        assert_eq!(block.first_operation().unwrap().operand(0).unwrap(), value);
    }
    assert!(used());
    drop(operation);
    assert!(!used());
}
