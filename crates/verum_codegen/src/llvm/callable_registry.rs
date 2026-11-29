//! A late-bound native call can recover its actual formation after the carrier
//! crosses mutable storage. Only NewClosure publishes an address, after the
//! code, environment and captured owners are initialized. Lookup compares
//! addresses before reading any incoming word. Final release unlinks first.
use super::error::{BuildExt, LlvmLoweringError, OptionExt, Result};
use verum_llvm::{
    AtomicOrdering, IntPredicate,
    builder::Builder,
    context::ContextRef,
    module::{Linkage, Module},
    values::{FunctionValue, GlobalValue, PointerValue},
};

const BUCKETS: u32 = 256;
// Next node, function id (+1), issued code and environment, ownership adapter.
pub(super) const PREFIX: u64 = 5 * verum_common::layout::POINTER_SIZE;

#[derive(Clone, Copy)]
pub(super) struct Registry<'ctx> {
    pub issue: FunctionValue<'ctx>,
    pub lookup: FunctionValue<'ctx>,
    pub owned: FunctionValue<'ctx>,
    pub revoke: FunctionValue<'ctx>,
    pub lifecycle: FunctionValue<'ctx>,
}

fn at<'ctx>(
    c: ContextRef<'ctx>,
    b: &Builder<'ctx>,
    pointer: PointerValue<'ctx>,
    offset: i64,
) -> Result<PointerValue<'ctx>> {
    // SAFETY: callers supply the actual allocation or an already identified node.
    unsafe {
        b.build_in_bounds_gep(
            c.i8_type(),
            pointer,
            &[c.i64_type().const_int(offset as u64, true)],
            "closure_receipt_field",
        )
        .or_llvm_err()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Operation {
    Issue,
    Lookup,
    Owned,
    Revoke,
    Lifecycle,
}

impl<'ctx> Registry<'ctx> {
    pub(super) fn emit(module: &Module<'ctx>) -> Result<Self> {
        let c = module.get_context();
        let buckets = c.ptr_type(Default::default()).array_type(BUCKETS);
        let heads = module.add_global(buckets, None, "verum.closure.formation.buckets");
        heads.set_linkage(Linkage::Private);
        heads.set_initializer(&buckets.const_zero());
        let lock = module.add_global(c.i32_type(), None, "verum.closure.formation.lock");
        lock.set_linkage(Linkage::Private);
        lock.set_initializer(&c.i32_type().const_zero());
        Ok(Self {
            issue: emit(module, heads, lock, Operation::Issue)?,
            lookup: emit(module, heads, lock, Operation::Lookup)?,
            owned: emit(module, heads, lock, Operation::Owned)?,
            revoke: emit(module, heads, lock, Operation::Revoke)?,
            lifecycle: emit(module, heads, lock, Operation::Lifecycle)?,
        })
    }
}

fn emit<'ctx>(
    module: &Module<'ctx>,
    heads: GlobalValue<'ctx>,
    lock: GlobalValue<'ctx>,
    op: Operation,
) -> Result<FunctionValue<'ctx>> {
    let c = module.get_context();
    let ptr = c.ptr_type(Default::default());
    let word = c.i64_type();
    let (name, ty) = match op {
        Operation::Issue => (
            "issue",
            c.void_type()
                .fn_type(&[ptr.into(), word.into(), ptr.into()], false),
        ),
        Operation::Lookup => ("lookup", word.fn_type(&[ptr.into()], false)),
        Operation::Owned => ("owned", word.fn_type(&[ptr.into()], false)),
        Operation::Lifecycle => ("lifecycle", word.fn_type(&[ptr.into()], false)),
        Operation::Revoke => ("revoke", c.void_type().fn_type(&[ptr.into()], false)),
    };
    let f = module.add_function(
        &format!("verum.closure.formation.{name}"),
        ty,
        Some(Linkage::Private),
    );
    let b = c.create_builder();
    let entry = c.append_basic_block(f, "entry");
    let acquire = c.append_basic_block(f, "acquire");
    let locked = c.append_basic_block(f, "locked");
    b.position_at_end(entry);
    let carrier = f
        .get_first_param()
        .or_internal("formation carrier")?
        .into_pointer_value();
    // Allocators can return page-aligned or suballocated objects.
    let address = b.build_ptr_to_int(carrier, word, "address").or_llvm_err()?;
    let pages = b
        .build_right_shift(address, word.const_int(12, false), false, "pages")
        .or_llvm_err()?;
    let slots = b
        .build_right_shift(address, word.const_int(3, false), false, "slots")
        .or_llvm_err()?;
    let hash = b.build_xor(pages, slots, "hash").or_llvm_err()?;
    let index = b
        .build_and(
            hash,
            word.const_int(u64::from(BUCKETS - 1), false),
            "bucket",
        )
        .or_llvm_err()?;
    // SAFETY: the hash mask bounds the index in the module-owned bucket array.
    let head = unsafe {
        b.build_in_bounds_gep(ptr, heads.as_pointer_value(), &[index], "bucket_slot")
            .or_llvm_err()?
    };
    b.build_unconditional_branch(acquire).or_llvm_err()?;
    b.position_at_end(acquire);
    let integer = c.i32_type();
    let cas = b
        .build_cmpxchg(
            lock.as_pointer_value(),
            integer.const_zero(),
            integer.const_int(1, false),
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
    let finish = |result: Option<verum_llvm::values::IntValue<'ctx>>| -> Result<()> {
        b.build_store(lock.as_pointer_value(), integer.const_zero())
            .or_llvm_err()?
            .set_atomic_ordering(AtomicOrdering::Release)
            .map_err(|_| LlvmLoweringError::internal("closure registry release ordering"))?;
        if let Some(result) = result {
            b.build_return(Some(&result)).or_llvm_err()?;
        } else {
            b.build_return(None).or_llvm_err()?;
        }
        Ok(())
    };

    b.position_at_end(locked);
    if op == Operation::Issue {
        let node = at(c, &b, carrier, -(PREFIX as i64))?;
        let identity = at(c, &b, node, 8)?;
        let prior = b
            .build_load(word, identity, "prior_issue")
            .or_llvm_err()?
            .into_int_value();
        let fresh = b
            .build_int_compare(IntPredicate::EQ, prior, word.const_zero(), "first_issue")
            .or_llvm_err()?;
        let publish = c.append_basic_block(f, "publish");
        let done = c.append_basic_block(f, "published");
        b.build_conditional_branch(fresh, publish, done)
            .or_llvm_err()?;
        b.position_at_end(publish);
        let old = b.build_load(ptr, head, "previous").or_llvm_err()?;
        b.build_store(node, old).or_llvm_err()?;
        b.build_store(identity, f.get_nth_param(1).or_internal("formation id")?)
            .or_llvm_err()?;
        for offset in [0, 8] {
            let value = b
                .build_load(ptr, at(c, &b, carrier, offset)?, "issued_word")
                .or_llvm_err()?;
            b.build_store(at(c, &b, node, 16 + offset)?, value)
                .or_llvm_err()?;
        }
        b.build_store(
            at(c, &b, node, 32)?,
            f.get_nth_param(2)
                .or_internal("formation ownership adapter")?,
        )
        .or_llvm_err()?;
        b.build_store(head, node).or_llvm_err()?;
        b.build_unconditional_branch(done).or_llvm_err()?;
        b.position_at_end(done);
        finish(None)?;
        return Ok(f);
    }

    let scan = c.append_basic_block(f, "scan");
    let compare = c.append_basic_block(f, "compare");
    let found = c.append_basic_block(f, "found");
    let absent = c.append_basic_block(f, "absent");
    b.build_unconditional_branch(scan).or_llvm_err()?;
    b.position_at_end(scan);
    let slot = b.build_phi(ptr, "link").or_llvm_err()?;
    slot.add_incoming(&[(&head, locked)]);
    let slot_value = slot.as_basic_value().into_pointer_value();
    let node = b
        .build_load(ptr, slot_value, "node")
        .or_llvm_err()?
        .into_pointer_value();
    let present = b.build_is_not_null(node, "present").or_llvm_err()?;
    b.build_conditional_branch(present, compare, absent)
        .or_llvm_err()?;
    b.position_at_end(compare);
    let actual = at(c, &b, node, PREFIX as i64)?;
    let matches = b
        .build_int_compare(IntPredicate::EQ, actual, carrier, "same_carrier")
        .or_llvm_err()?;
    slot.add_incoming(&[(&node, compare)]);
    b.build_conditional_branch(matches, found, scan)
        .or_llvm_err()?;
    b.position_at_end(absent);
    finish((op != Operation::Revoke).then(|| word.const_zero()))?;
    b.position_at_end(found);
    if op == Operation::Revoke {
        let next = b.build_load(ptr, node, "next").or_llvm_err()?;
        b.build_store(slot_value, next).or_llvm_err()?;
        finish(None)?;
    } else {
        let mut valid = c.bool_type().const_int(1, false);
        for offset in [0, 8] {
            let issued = b
                .build_load(ptr, at(c, &b, node, 16 + offset)?, "issued")
                .or_llvm_err()?
                .into_pointer_value();
            let value = b
                .build_load(ptr, at(c, &b, actual, offset)?, "value")
                .or_llvm_err()?
                .into_pointer_value();
            let same = b
                .build_int_compare(IntPredicate::EQ, issued, value, "same")
                .or_llvm_err()?;
            valid = b.build_and(valid, same, "intact").or_llvm_err()?;
        }
        let field = if op == Operation::Lifecycle { 32 } else { 8 };
        let id = b
            .build_load(word, at(c, &b, node, field)?, "formation_contract")
            .or_llvm_err()?
            .into_int_value();
        // A borrowed formation authorizes a call only. The high bit stays set
        // for ownership lookups so it cannot select an owning contract.
        let id = if op == Operation::Lookup {
            b.build_and(id, word.const_int(i64::MAX as u64, false), "call_target")
                .or_llvm_err()?
        } else {
            id
        };
        let checked = b
            .build_select(valid, id, word.const_zero(), "checked")
            .or_llvm_err()?
            .into_int_value();
        finish(Some(checked))?;
    }
    Ok(f)
}
