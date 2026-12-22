//! Exact native CBGR allocation membership and the allocating Heap element.
//! Only the allocator links a node. A candidate address is compared against
//! live nodes before the header or payload is opened.
use super::error::{BuildExt, CallSiteExt, LlvmLoweringError, OptionExt, Result};
use verum_llvm::{
    AtomicOrdering, IntPredicate,
    builder::Builder,
    context::ContextRef,
    module::{Linkage, Module},
    values::{BasicValue, IntValue, PointerValue},
};

pub(super) const NAME: &str = "verum.heap.slot.transition";
pub(super) const PREFIX: u64 = 2 * verum_common::layout::POINTER_SIZE;
pub(super) const RAW: u64 = 1;
pub(super) const TAKEN: u64 = 2;
pub(super) const BUSY: u64 = 3;
/// One native register payload and its ABI width. The latter distinguishes
/// a narrow negative word from a genuine wide value after type erasure.
pub(super) const REGISTER_BYTES: u64 = 16;
pub(super) const REGISTER_SLOT: u64 = REGISTER_BYTES + 8;
const BUCKETS: u32 = 256;

#[derive(Clone, Copy)]
pub(super) enum Action {
    Publish,
    Read,
    Exchange,
    Retire,
    Validate,
    Revoke,
    DropRead,
    DropExchange,
    /// Copy one immutable register into a compiler-owned slot and return its width.
    /// The caller supplies its output slot in `next` and its descriptor in
    /// `expected`. Only an exact live match can produce a successful read.
    CopyRegister,
}

pub(super) fn call<'ctx>(
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    action: Action,
    address: PointerValue<'ctx>,
    expected: IntValue<'ctx>,
    next: IntValue<'ctx>,
    minimum_bytes: u64,
) -> Result<IntValue<'ctx>> {
    let c = module.get_context();
    let function = module
        .get_function(NAME)
        .or_internal("Heap requires its allocation registry")?;
    builder
        .build_call(
            function,
            &[
                address.into(),
                c.i8_type().const_int(action as u64, false).into(),
                expected.into(),
                next.into(),
                c.i64_type().const_int(minimum_bytes, false).into(),
            ],
            "heap_element",
        )
        .or_llvm_err()?
        .basic_value_or("Heap slot state")
        .map(|value| value.into_int_value())
}

fn field<'ctx>(
    c: ContextRef<'ctx>,
    b: &Builder<'ctx>,
    pointer: PointerValue<'ctx>,
    offset: i64,
) -> Result<PointerValue<'ctx>> {
    // SAFETY: only the allocator, or a node reached from a private bucket,
    // supplies the base. The prefix and allocation header have fixed extents.
    unsafe {
        b.build_in_bounds_gep(
            c.i8_type(),
            pointer,
            &[c.i64_type().const_int(offset as u64, true)],
            "heap_node_field",
        )
        .or_llvm_err()
    }
}

pub(super) fn emit(module: &Module<'_>) -> Result<()> {
    if module.get_function(NAME).is_some() {
        return Ok(());
    }
    let c = module.get_context();
    let b = c.create_builder();
    let p = c.ptr_type(Default::default());
    let word = c.i64_type();
    let small = c.i32_type();
    let buckets = p.array_type(BUCKETS);
    let heads = module.add_global(buckets, None, "verum.heap.slot.buckets");
    heads.set_linkage(Linkage::Private);
    heads.set_initializer(&buckets.const_zero());
    let locks_ty = small.array_type(BUCKETS);
    let locks = module.add_global(locks_ty, None, "verum.heap.slot.locks");
    locks.set_linkage(Linkage::Private);
    locks.set_initializer(&locks_ty.const_zero());
    let f = module.add_function(
        NAME,
        word.fn_type(
            &[
                p.into(),
                c.i8_type().into(),
                word.into(),
                word.into(),
                word.into(),
            ],
            false,
        ),
        Some(Linkage::Private),
    );
    let block = |name| c.append_basic_block(f, name);
    let entry = block("entry");
    let acquire = block("acquire");
    let locked = block("locked");
    let publish = block("publish");
    let scan = block("scan");
    let compare = block("compare");
    let found = block("found");
    let validate = block("validate");
    let check_revoke = block("check_revoke");
    let revoke = block("revoke");
    let slot_action = block("slot_action");
    let retire = block("retire");
    let verify = block("verify");
    let live = block("live");
    let transition = block("transition");
    let check_copy = block("check_copy");
    let copy = block("copy_register");
    let absent = block("absent");
    let finish = block("finish");
    let early_zero = block("early_zero");
    b.position_at_end(entry);
    let address = f
        .get_first_param()
        .or_internal("Heap address")?
        .into_pointer_value();
    let operation = f
        .get_nth_param(1)
        .or_internal("Heap action")?
        .into_int_value();
    let expected = f
        .get_nth_param(2)
        .or_internal("Heap expected state")?
        .into_int_value();
    let new_value = f
        .get_nth_param(3)
        .or_internal("Heap new state")?
        .into_int_value();
    let minimum = f
        .get_nth_param(4)
        .or_internal("Heap slot extent")?
        .into_int_value();
    let action = |op: Action| {
        b.build_int_compare(
            IntPredicate::EQ,
            operation,
            c.i8_type().const_int(op as u64, false),
            "heap_action",
        )
        .or_llvm_err()
    };
    let addr = b.build_ptr_to_int(address, word, "address").or_llvm_err()?;
    let displacement = (PREFIX + verum_common::layout::ALLOCATION_HEADER_SIZE) as i64;
    let is_publish = action(Action::Publish)?;
    let low_addr = b
        .build_int_compare(
            IntPredicate::ULT,
            addr,
            word.const_int(displacement as u64, false),
            "low_address",
        )
        .or_llvm_err()?;
    let skip_lock = b
        .build_and(
            low_addr,
            b.build_not(is_publish, "not_publish").or_llvm_err()?,
            "skip_lock",
        )
        .or_llvm_err()?;
    let hash_block = block("hash");
    b.build_conditional_branch(skip_lock, early_zero, hash_block)
        .or_llvm_err()?;
    b.position_at_end(early_zero);
    b.build_return(Some(&word.const_zero())).or_llvm_err()?;

    b.position_at_end(hash_block);
    let pages = b
        .build_right_shift(addr, word.const_int(12, false), false, "pages")
        .or_llvm_err()?;
    let slots = b
        .build_right_shift(addr, word.const_int(5, false), false, "slots")
        .or_llvm_err()?;
    let hash = b.build_xor(pages, slots, "hash").or_llvm_err()?;
    let index = b
        .build_and(
            hash,
            word.const_int(u64::from(BUCKETS - 1), false),
            "bucket",
        )
        .or_llvm_err()?;
    // SAFETY: the mask bounds both indices within their private arrays.
    let (head, lock) = unsafe {
        (
            b.build_in_bounds_gep(p, heads.as_pointer_value(), &[index], "head")
                .or_llvm_err()?,
            b.build_in_bounds_gep(small, locks.as_pointer_value(), &[index], "lock")
                .or_llvm_err()?,
        )
    };
    b.build_unconditional_branch(acquire).or_llvm_err()?;
    b.position_at_end(acquire);
    let cas = b
        .build_cmpxchg(
            lock,
            small.const_zero(),
            small.const_int(1, false),
            AtomicOrdering::Acquire,
            AtomicOrdering::Monotonic,
        )
        .or_llvm_err()?;
    let acquired = b
        .build_extract_value(cas, 1, "acquired")
        .or_llvm_err()?
        .into_int_value();
    b.build_conditional_branch(acquired, locked, acquire)
        .or_llvm_err()?;
    b.position_at_end(locked);
    b.build_conditional_branch(is_publish, publish, scan)
        .or_llvm_err()?;

    b.position_at_end(publish);
    let fresh = field(c, &b, address, -displacement)?;
    let previous = b.build_load(p, head, "previous_head").or_llvm_err()?;
    b.build_store(fresh, previous).or_llvm_err()?;
    let raw = word.const_int(RAW, false);
    b.build_store(field(c, &b, fresh, 8)?, raw).or_llvm_err()?;
    b.build_store(head, fresh).or_llvm_err()?;
    b.build_unconditional_branch(finish).or_llvm_err()?;

    b.position_at_end(scan);
    let link = b.build_phi(p, "link").or_llvm_err()?;
    link.add_incoming(&[(&head, locked)]);
    let link_addr = link.as_basic_value().into_pointer_value();
    let node = b
        .build_load(p, link_addr, "node")
        .or_llvm_err()?
        .into_pointer_value();
    let present = b.build_is_not_null(node, "present").or_llvm_err()?;
    b.build_conditional_branch(present, compare, absent)
        .or_llvm_err()?;
    b.position_at_end(compare);
    let user = field(c, &b, node, displacement)?;
    let matches = b
        .build_int_compare(IntPredicate::EQ, address, user, "same_allocation")
        .or_llvm_err()?;
    link.add_incoming(&[(&node, compare)]);
    b.build_conditional_branch(matches, found, scan)
        .or_llvm_err()?;
    b.position_at_end(found);
    b.build_conditional_branch(action(Action::Validate)?, validate, check_revoke)
        .or_llvm_err()?;

    // Action::Validate — verify generation, epoch, and required capability bits
    // while holding the bucket lock so concurrent retirement cannot unmap the header.
    let generation_offset =
        (PREFIX + verum_common::layout::ALLOCATION_HEADER_GENERATION_OFFSET) as i64;
    let epoch_offset = (PREFIX + verum_common::layout::ALLOCATION_HEADER_EPOCH_OFFSET) as i64;
    let caps_offset =
        (PREFIX + verum_common::layout::ALLOCATION_HEADER_CAPABILITIES_OFFSET) as i64;
    let i16_ty = c.i16_type();
    b.position_at_end(validate);
    let expected_gen = b
        .build_int_truncate(expected, small, "expected_gen")
        .or_llvm_err()?;
    let epoch_shift = b
        .build_right_shift(
            expected,
            word.const_int(verum_common::layout::EPOCH_CAPS_BITS as u64, false),
            false,
            "epoch_shift",
        )
        .or_llvm_err()?;
    let expected_epoch = b
        .build_int_truncate(epoch_shift, i16_ty, "expected_epoch")
        .or_llvm_err()?;
    let caps_shift = b
        .build_right_shift(expected, word.const_int(48, false), false, "caps_shift")
        .or_llvm_err()?;
    let required_caps = b
        .build_int_truncate(caps_shift, i16_ty, "required_caps")
        .or_llvm_err()?;
    let actual_gen = b
        .build_load(small, field(c, &b, node, generation_offset)?, "actual_gen")
        .or_llvm_err()?;
    actual_gen
        .as_instruction_value()
        .or_internal("validate generation load")?
        .set_atomic_ordering(AtomicOrdering::Acquire)
        .map_err(|_| LlvmLoweringError::internal("validate generation ordering"))?;
    let actual_gen = actual_gen.into_int_value();
    let actual_epoch = b
        .build_load(i16_ty, field(c, &b, node, epoch_offset)?, "actual_epoch")
        .or_llvm_err()?;
    actual_epoch
        .as_instruction_value()
        .or_internal("validate epoch load")?
        .set_atomic_ordering(AtomicOrdering::Monotonic)
        .map_err(|_| LlvmLoweringError::internal("validate epoch ordering"))?;
    let actual_epoch = actual_epoch.into_int_value();
    let actual_caps = b
        .build_load(i16_ty, field(c, &b, node, caps_offset)?, "actual_caps")
        .or_llvm_err()?;
    actual_caps
        .as_instruction_value()
        .or_internal("validate caps load")?
        .set_atomic_ordering(AtomicOrdering::Acquire)
        .map_err(|_| LlvmLoweringError::internal("validate caps ordering"))?;
    let actual_caps = actual_caps.into_int_value();
    let gen_nonzero = b
        .build_int_compare(IntPredicate::NE, actual_gen, small.const_zero(), "gen_nonzero")
        .or_llvm_err()?;
    let gen_eq = b
        .build_int_compare(IntPredicate::EQ, actual_gen, expected_gen, "gen_eq")
        .or_llvm_err()?;
    let epoch_eq = b
        .build_int_compare(IntPredicate::EQ, actual_epoch, expected_epoch, "epoch_eq")
        .or_llvm_err()?;
    let caps_masked = b
        .build_and(actual_caps, required_caps, "caps_masked")
        .or_llvm_err()?;
    let caps_eq = b
        .build_int_compare(IntPredicate::EQ, caps_masked, required_caps, "caps_eq")
        .or_llvm_err()?;
    let gen_ok = b.build_and(gen_nonzero, gen_eq, "gen_ok").or_llvm_err()?;
    let meta_ok = b.build_and(gen_ok, epoch_eq, "meta_ok").or_llvm_err()?;
    let all_ok = b.build_and(meta_ok, caps_eq, "all_ok").or_llvm_err()?;
    let valid_word = b.build_int_z_extend(all_ok, word, "valid_word").or_llvm_err()?;
    b.build_unconditional_branch(finish).or_llvm_err()?;

    // Action::Revoke — atomically zero generation without unlinking or freeing.
    b.position_at_end(check_revoke);
    b.build_conditional_branch(action(Action::Revoke)?, revoke, slot_action)
        .or_llvm_err()?;
    b.position_at_end(revoke);
    b.build_store(field(c, &b, node, generation_offset)?, small.const_zero())
        .or_llvm_err()?
        .set_atomic_ordering(AtomicOrdering::SequentiallyConsistent)
        .map_err(|_| LlvmLoweringError::internal("revoke generation ordering"))?;
    let revoked_one = word.const_int(1, false);
    b.build_unconditional_branch(finish).or_llvm_err()?;

    b.position_at_end(slot_action);
    let slot = field(c, &b, node, 8)?;
    let current = b
        .build_load(word, slot, "allocated_element")
        .or_llvm_err()?
        .into_int_value();
    let retiring = action(Action::Retire)?;
    let busy = word.const_int(BUSY, false);
    let reserved = b
        .build_int_compare(IntPredicate::EQ, current, busy, "reserved")
        .or_llvm_err()?;
    let owns_transfer = b
        .build_int_compare(IntPredicate::EQ, expected, busy, "owns_transfer")
        .or_llvm_err()?;
    let permitted = b
        .build_int_compare(
            IntPredicate::EQ,
            reserved,
            owns_transfer,
            "retirement_allowed",
        )
        .or_llvm_err()?;
    let may_retire = b
        .build_and(retiring, permitted, "may_retire")
        .or_llvm_err()?;
    b.build_conditional_branch(may_retire, retire, verify)
        .or_llvm_err()?;
    b.position_at_end(retire);
    let next = b.build_load(p, node, "next").or_llvm_err()?;
    b.build_store(link_addr, next).or_llvm_err()?;
    b.build_unconditional_branch(finish).or_llvm_err()?;
    b.position_at_end(verify);
    let generation = b
        .build_load(small, field(c, &b, node, generation_offset)?, "generation")
        .or_llvm_err()?;
    let active_gen = b
        .build_int_compare(
            IntPredicate::NE,
            generation.into_int_value(),
            small.const_zero(),
            "live_allocation",
        )
        .or_llvm_err()?;
    let is_drop_read = action(Action::DropRead)?;
    let is_drop_exchange = action(Action::DropExchange)?;
    let is_drop_action = b
        .build_or(is_drop_read, is_drop_exchange, "is_drop_action")
        .or_llvm_err()?;
    // Deferred hazard-protected Heap<T>.drop runs after Action::Revoke zeroed
    // header.generation; allow DropRead/DropExchange on live bucket nodes while
    // keeping non-drop Read/Exchange/Init strictly gated on generation != 0.
    let active = b
        .build_or(active_gen, is_drop_action, "active_or_dropping")
        .or_llvm_err()?;
    let extent_offset = (PREFIX + verum_common::layout::ALLOCATION_HEADER_SIZE_OFFSET) as i64;
    let extent = b
        .build_load(
            small,
            field(c, &b, node, extent_offset)?,
            "allocation_extent",
        )
        .or_llvm_err()?
        .into_int_value();
    let extent = b.build_int_z_extend(extent, word, "extent").or_llvm_err()?;
    let fits = b
        .build_int_compare(IntPredicate::UGE, extent, minimum, "contains_slot")
        .or_llvm_err()?;
    let checked = b.build_and(active, fits, "live_complete").or_llvm_err()?;
    let use_slot = b
        .build_and(
            checked,
            b.build_not(retiring, "not_retiring").or_llvm_err()?,
            "valid_operation",
        )
        .or_llvm_err()?;
    b.build_conditional_branch(use_slot, live, absent)
        .or_llvm_err()?;
    b.position_at_end(live);
    let same = b
        .build_int_compare(IntPredicate::EQ, current, expected, "expected_state")
        .or_llvm_err()?;
    b.build_conditional_branch(action(Action::CopyRegister)?, check_copy, transition)
        .or_llvm_err()?;
    b.position_at_end(check_copy);
    let fits_register = b
        .build_int_compare(IntPredicate::UGE, extent, word.const_int(REGISTER_SLOT, false), "fits_register")
        .or_llvm_err()?;
    let readable = b.build_and(same, fits_register, "readable_register").or_llvm_err()?;
    b.build_conditional_branch(readable, copy, absent).or_llvm_err()?;
    b.position_at_end(copy);
    // Read the registered node, never the candidate address. Retirement
    // cannot remove the node until the copy completes and we unlock below.
    let payload = b.build_load(c.i128_type(), user, "register_payload").or_llvm_err()?;
    let width = b.build_load(word, field(c, &b, user, REGISTER_BYTES as i64)?, "register_width")
        .or_llvm_err()?.into_int_value();
    let output = b.build_int_to_ptr(new_value, p, "register_output").or_llvm_err()?;
    b.build_store(output, payload).or_llvm_err()?;
    b.build_unconditional_branch(finish).or_llvm_err()?;
    b.position_at_end(transition);
    let is_exchange = b
        .build_or(action(Action::Exchange)?, is_drop_exchange, "is_any_exchange")
        .or_llvm_err()?;
    let change = b
        .build_and(is_exchange, same, "change_state")
        .or_llvm_err()?;
    let result = b
        .build_select(change, new_value, current, "new_state")
        .or_llvm_err()?;
    b.build_store(slot, result).or_llvm_err()?;
    b.build_unconditional_branch(finish).or_llvm_err()?;
    b.position_at_end(absent);
    b.build_unconditional_branch(finish).or_llvm_err()?;
    b.position_at_end(finish);
    let result = b.build_phi(word, "original_state").or_llvm_err()?;
    result.add_incoming(&[
        (&raw, publish),
        (&valid_word, validate),
        (&revoked_one, revoke),
        (&current, retire),
        (&current, transition),
        (&width, copy),
        (&word.const_zero(), absent),
    ]);
    b.build_store(lock, small.const_zero())
        .or_llvm_err()?
        .set_atomic_ordering(AtomicOrdering::Release)
        .map_err(|_| LlvmLoweringError::internal("Heap registry release ordering"))?;
    b.build_return(Some(&result.as_basic_value()))
        .or_llvm_err()?;
    Ok(())
}
