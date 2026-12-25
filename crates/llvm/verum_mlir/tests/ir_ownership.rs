use verum_mlir::{
    Context,
    ir::{
        Attribute, Block, BlockLike, BlockRef, Location, Module, Operation, Region, RegionLike,
        Type, Value, ValueLike,
        operation::{OperationBuilder, OperationLike},
    },
};
use verum_mlir_sys::{
    mlirLocationFusedGetLocations, mlirLocationFusedGetNumLocations, mlirLocationIsAFused,
};

#[test]
fn borrowed_regions_propagate_the_owner_lifetime_through_a_visitor() {
    fn first<'c: 'a, 'a>(region: impl RegionLike<'c, 'a>) -> BlockRef<'c, 'a> {
        region.first_block().unwrap()
    }

    let region = Region::new();
    let inserted = region.append_block(Block::new(&[]));
    assert_eq!(first(&region), inserted);

    let context = Context::new();
    let module = Module::new(Location::unknown(&context));
    let body = {
        let operation = module.as_operation();
        first(operation.region(0).unwrap())
    };
    assert_eq!(body, module.body());
}

#[test]
fn successful_cast_keeps_the_same_native_operation() {
    let context = Context::new();
    let region = Region::new();
    region.append_block(Block::new(&[]));
    let op = OperationBuilder::new("builtin.module", Location::unknown(&context))
        .add_regions([region])
        .build()
        .unwrap();
    let original = op.to_raw().ptr;
    let module = Module::try_from(op).unwrap();
    assert_eq!(module.as_operation().to_raw().ptr, original);
    assert!(module.as_operation().verify());
}

#[test]
fn failed_cast_returns_the_original_owner_for_reuse() {
    let context = Context::new();
    context.set_allow_unregistered_dialects(true);
    let op = OperationBuilder::new("test.not_module", Location::unknown(&context))
        .build()
        .unwrap();
    let original = op.to_raw().ptr;
    let rejected = Module::try_from(op).unwrap_err();
    assert_eq!(rejected.to_raw().ptr, original);
    let block = Block::new(&[]);
    let inserted = block.append_operation(rejected);
    assert_eq!(inserted.to_raw().ptr, original);
}

#[test]
fn parsing_does_not_truncate_at_an_embedded_nul() {
    let context = Context::new();
    assert!(Module::parse(&context, "module {}\0trailing").is_none());
    assert!(Module::parse(&context, "module {}").is_some());
}

#[test]
fn native_builders_see_each_type_value_and_region_in_order() {
    let context = Context::new();
    context.set_allow_unregistered_dialects(true);
    let loc = Location::unknown(&context);
    let types = [Type::index(&context), Type::float32(&context)];
    let producer = OperationBuilder::new("test.producer", loc)
        .add_results(&types)
        .build()
        .unwrap();
    let values = [
        Value::from(producer.result(0).unwrap()),
        Value::from(producer.result(1).unwrap()),
    ];
    let regions = [Region::new(), Region::new()];
    regions[0].append_block(Block::new(&[]));
    regions[1].append_block(Block::new(&[(types[1], loc)]));
    let extra = Region::new();
    extra.append_block(Block::new(&[(types[0], loc), (types[1], loc)]));
    let consumer = OperationBuilder::new("test.consumer", loc)
        .add_operands(&values)
        .add_regions(regions)
        .add_regions_vec(vec![])
        .add_regions_vec(vec![extra])
        .build()
        .unwrap();
    let last = consumer.region(2).unwrap().first_block().unwrap();
    assert_eq!(last.argument_count(), 2);
    for (index, value) in values.into_iter().enumerate() {
        assert_eq!(consumer.operand(index).unwrap(), value);
        assert_eq!(value.r#type(), types[index]);
        let region = consumer.region(index).unwrap();
        let block = region.first_block().unwrap();
        assert_eq!(block.argument_count(), index);
    }
}

#[test]
fn fused_location_retains_the_order_of_both_native_handles() {
    let context = Context::new();
    let locations = [
        Location::new(&context, "first", 1, 1),
        Location::new(&context, "second", 2, 2),
    ];
    let fused = Location::fused(&context, &locations, Attribute::unit(&context));
    let mut children = [fused.to_raw(), fused.to_raw()];
    // SAFETY: all locations have the same live context. Check the kind and
    // the number of elements before giving C the fixed-size output buffer.
    unsafe {
        assert!(mlirLocationIsAFused(fused.to_raw()));
        assert_eq!(mlirLocationFusedGetNumLocations(fused.to_raw()), 2);
        mlirLocationFusedGetLocations(fused.to_raw(), children.as_mut_ptr());
    }
    for (child, source) in children.into_iter().zip(locations) {
        assert_eq!(child.ptr, source.to_raw().ptr);
    }
}

#[test]
fn foreign_block_anchor_preserves_the_detached_block_and_both_regions() {
    let source = Region::new();
    let target = Region::new();
    let anchor = source.append_block(Block::new(&[]));
    let detached = Block::new(&[]);
    let original = detached.to_raw().ptr;

    let detached = target.insert_block_after(anchor, detached).unwrap_err();
    let detached = target.insert_block_before(anchor, detached).unwrap_err();
    assert_eq!(detached.to_raw().ptr, original);
    assert!(target.first_block().is_none());
    assert_eq!(source.first_block(), Some(anchor));
    assert!(anchor.next_in_region().is_none());

    let inserted = source.insert_block_before(anchor, detached).unwrap();
    assert_eq!(inserted.to_raw().ptr, original);
    assert_eq!(source.first_block(), Some(inserted));
    assert_eq!(inserted.next_in_region(), Some(anchor));
}

fn detached<'c>(context: &'c Context) -> Operation<'c> {
    OperationBuilder::new("test.detached", Location::unknown(context))
        .build()
        .unwrap()
}

#[test]
fn foreign_and_detached_operation_anchors_preserve_the_original_operation() {
    let context = Context::new();
    context.set_allow_unregistered_dialects(true);
    let source = Block::new(&[]);
    let target = Block::new(&[]);
    let anchor = source.append_operation(detached(&context));
    let module = Module::new(Location::unknown(&context));
    let op = detached(&context);
    let original = op.to_raw().ptr;

    let op = target.insert_operation_before(anchor, op).unwrap_err();
    let op = target.insert_operation_after(anchor, op).unwrap_err();
    let op = target
        .insert_operation_after(module.as_operation(), op)
        .unwrap_err();
    assert_eq!(op.to_raw().ptr, original);
    assert!(target.first_operation().is_none());
    assert_eq!(source.first_operation(), Some(anchor));
    assert!(anchor.next_in_block().is_none());

    let inserted = source.insert_operation_after(anchor, op).unwrap();
    assert_eq!(inserted.to_raw().ptr, original);
    assert_eq!(anchor.next_in_block(), Some(inserted));
}

#[test]
fn indexed_insertion_checks_bounds_before_taking_ownership() {
    let context = Context::new();
    context.set_allow_unregistered_dialects(true);
    let block = Block::new(&[]);
    let op = detached(&context);
    let original = op.to_raw().ptr;

    let op = block.insert_operation(1, op).unwrap_err();
    assert!(block.first_operation().is_none());
    let first = block.insert_operation(0, detached(&context)).unwrap();
    let last = block.insert_operation(1, detached(&context)).unwrap();
    let op = block.insert_operation(usize::MAX, op).unwrap_err();
    let op = block.insert_operation(3, op).unwrap_err();
    assert_eq!(op.to_raw().ptr, original);
    assert_eq!(first.next_in_block(), Some(last));

    let mid = block.insert_operation(1, op).unwrap();
    assert_eq!(mid.to_raw().ptr, original);
    assert_eq!(first.next_in_block(), Some(mid));
    assert_eq!(mid.next_in_block(), Some(last));
    assert!(last.next_in_block().is_none());
}
