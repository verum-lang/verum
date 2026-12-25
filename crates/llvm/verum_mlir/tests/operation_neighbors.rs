use verum_mlir::{
    Context,
    ir::{
        Block, BlockLike, Location,
        operation::{OperationBuilder, OperationLike},
    },
};

#[test]
fn previous_uses_block_membership_and_identity() {
    let context = Context::new();
    context.set_allow_unregistered_dialects(true);
    let location = Location::unknown(&context);
    let create = || {
        OperationBuilder::new("test.same", location)
            .build()
            .unwrap()
    };
    let first_block = Block::new(&[]);
    let second_block = Block::new(&[]);
    let unattached = create();
    assert!(unattached.previous_in_block().is_none());
    let first = first_block.append_operation(unattached);
    let second = first_block.append_operation(create());
    let third = first_block.append_operation(create());
    assert!(first.previous_in_block().is_none());
    assert_eq!(second.previous_in_block(), Some(first));
    assert_eq!(third.previous_in_block(), Some(second));
    assert!(
        second_block
            .append_operation(create())
            .previous_in_block()
            .is_none()
    );
}

#[test]
fn deferred_builder_keeps_the_selected_operation_when_a_name_buffer_is_reused() {
    use verum_mlir::{
        dialect::{DialectRegistry, func},
        ir::{
            Identifier, Module, Region, RegionLike, ValueLike,
            attribute::{StringAttribute, TypeAttribute},
            r#type::{FunctionType, IntegerType},
        },
        utility::register_all_dialects,
    };

    let context = Context::new();
    let registry = DialectRegistry::new();
    register_all_dialects(&registry);
    context.append_dialect_registry(&registry);
    context.get_or_load_dialect("arith");
    context.get_or_load_dialect("func");
    let loc = Location::unknown(&context);
    let module = Module::new(loc);
    let ty = IntegerType::new(&context, 32).into();
    let block = Block::new(&[(ty, loc), (ty, loc)]);
    let lhs = block.argument(0).unwrap();
    let rhs = block.argument(1).unwrap();
    let mut spelling = "arith.addi".to_owned();
    let storage = spelling.as_ptr();
    let builder = OperationBuilder::new(&spelling, loc)
        .add_operands(&[lhs.into(), rhs.into()])
        .enable_result_type_inference();

    // Both opcodes infer the same result type and pass verification. Reuse the
    // same allocation so a borrowed spelling deterministically selects subtraction.
    spelling.clear();
    spelling.push_str("arith.subi");
    assert_eq!(spelling.as_ptr(), storage);
    let sum = block.append_operation(builder.build().unwrap());
    block.append_operation(func::r#return(&[sum.result(0).unwrap().into()], loc));
    let region = Region::new();
    region.append_block(block);
    let function = module.body().append_operation(func::func(
        &context,
        StringAttribute::new(&context, "calculate"),
        TypeAttribute::new(FunctionType::new(&context, &[ty, ty], &[ty]).into()),
        region,
        &[],
        loc,
    ));

    assert!(module.as_operation().verify());
    let body = function.region(0).unwrap().first_block().unwrap();
    let first = body.first_operation().unwrap();
    assert_eq!(first.name(), Identifier::new(&context, "arith.addi"));
    assert_eq!(first.block(), Some(body));
    assert_eq!(first.result_count(), 1);
    let value = first.result(0).unwrap();
    assert_eq!(value.owner(), first);
    assert_eq!(value.r#type(), ty);
}
