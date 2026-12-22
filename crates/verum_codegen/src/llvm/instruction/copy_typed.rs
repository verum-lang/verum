//! Typed copying uses a heap-backed work stack. No value graph edge becomes a
//! native call to this helper; recursive source types only revisit plan nodes.
use super::*;
use verum_common::List;
use verum_llvm::{basic_block::BasicBlock, builder::Builder, context::Context, module::Linkage};
use verum_vbc::copy_plan::{CopyFailure, CopyNode, CopyPlan, NodeId};

const FRAME_BYTES: u64 = 96;
const JOURNAL_BYTES: u64 = 40;
struct Emitter<'a, 'ctx> {
    context: &'ctx Context,
    module: &'a Module<'ctx>,
    builder: Builder<'ctx>,
    function: FunctionValue<'ctx>,
    stack: PointerValue<'ctx>,
    capacity: PointerValue<'ctx>,
    depth: PointerValue<'ctx>,
    active: PointerValue<'ctx>,
    active_capacity: PointerValue<'ctx>,
    active_len: PointerValue<'ctx>,
    work: PointerValue<'ctx>,
    bytes: PointerValue<'ctx>,
    top: BasicBlock<'ctx>,
    finish: BasicBlock<'ctx>,
    fail: BasicBlock<'ctx>,
    failure: PointerValue<'ctx>,
    declarations: &'a verum_vbc::VbcModule,
    journal: PointerValue<'ctx>,
    journal_capacity: PointerValue<'ctx>,
    journal_len: PointerValue<'ctx>,
    max_work: IntValue<'ctx>,
    counters: Option<(FunctionValue<'ctx>, FunctionValue<'ctx>)>,
    registry: Option<super::super::callable_registry::Registry<'ctx>>,
    callable_targets: verum_common::Map<NodeId, List<u64>>,
    callable_roots: List<(NodeId, usize, bool)>,
    root_results: PointerValue<'ctx>,
    packed_children: verum_common::Map<usize, u64>,
}
impl<'a, 'ctx> Emitter<'a, 'ctx> {
    fn integer(&self, n: u64) -> IntValue<'ctx> {
        self.context.i64_type().const_int(n, false)
    }
    fn block(&self, name: &str) -> BasicBlock<'ctx> {
        self.context.append_basic_block(self.function, name)
    }
    fn pointer(&self, word: IntValue<'ctx>) -> Result<PointerValue<'ctx>> {
        self.builder
            .build_int_to_ptr(
                word,
                self.context.ptr_type(verum_llvm::AddressSpace::default()),
                "copy_address",
            )
            .or_llvm_err()
    }
    fn word(&self, pointer: PointerValue<'ctx>) -> Result<IntValue<'ctx>> {
        self.builder
            .build_ptr_to_int(pointer, self.context.i64_type(), "copy_address_word")
            .or_llvm_err()
    }
    fn address(
        &self,
        base: PointerValue<'ctx>,
        offset: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        // SAFETY: all callers bound the complete object/frame extent first.
        unsafe {
            self.builder
                .build_in_bounds_gep(self.context.i8_type(), base, &[offset], "copy_slot")
                .or_llvm_err()
        }
    }
    fn load(&self, base: PointerValue<'ctx>, offset: u64) -> Result<IntValue<'ctx>> {
        self.builder
            .build_load(
                self.context.i64_type(),
                self.address(base, self.integer(offset))?,
                "copy_word",
            )
            .or_llvm_err()
            .map(|v| v.into_int_value())
    }
    fn store(&self, base: PointerValue<'ctx>, offset: u64, value: IntValue<'ctx>) -> Result<()> {
        self.builder
            .build_store(self.address(base, self.integer(offset))?, value)
            .or_llvm_err()
            .map(|_| ())
    }
    fn guard(&self, predicate: IntValue<'ctx>, label: &str) -> Result<()> {
        self.guard_reason(predicate, label, CopyFailure::InvalidStorage)
    }
    fn guard_reason(
        &self,
        predicate: IntValue<'ctx>,
        label: &str,
        reason: CopyFailure,
    ) -> Result<()> {
        let next = self.block(label);
        let refused = self.block("copy_guard_refused");
        self.builder
            .build_conditional_branch(predicate, next, refused)
            .or_llvm_err()?;
        self.builder.position_at_end(refused);
        self.builder
            .build_store(
                self.failure,
                self.context.i32_type().const_int(reason as u64, false),
            )
            .or_llvm_err()?;
        self.jump(self.fail)?;
        self.builder.position_at_end(next);
        Ok(())
    }
    fn equal(&self, a: IntValue<'ctx>, b: IntValue<'ctx>) -> Result<IntValue<'ctx>> {
        self.builder
            .build_int_compare(IntPredicate::EQ, a, b, "copy_equal")
            .or_llvm_err()
    }
    fn bounded(&self, a: IntValue<'ctx>, bound: u64, label: &str) -> Result<()> {
        self.guard(
            self.builder
                .build_int_compare(IntPredicate::ULE, a, self.integer(bound), "copy_bounded")
                .or_llvm_err()?,
            label,
        )
    }
    fn charge(&self, cell: PointerValue<'ctx>, amount: IntValue<'ctx>, label: &str) -> Result<()> {
        let remaining = self.load(cell, 0)?;
        self.guard_reason(
            self.builder
                .build_int_compare(IntPredicate::ULE, amount, remaining, "copy_budget")
                .or_llvm_err()?,
            label,
            if cell == self.work {
                CopyFailure::WorkLimit
            } else {
                CopyFailure::AllocationLimit
            },
        )?;
        self.store(
            cell,
            0,
            self.builder
                .build_int_sub(remaining, amount, "copy_remaining")
                .or_llvm_err()?,
        )
    }
    fn jump(&self, block: BasicBlock<'ctx>) -> Result<()> {
        self.builder
            .build_unconditional_branch(block)
            .or_llvm_err()
            .map(|_| ())
    }
    fn memcpy(
        &self,
        target: PointerValue<'ctx>,
        source: PointerValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<()> {
        self.builder
            .build_call(
                RuntimeLowering::new(self.context).get_or_declare_memcpy(self.module),
                &[target.into(), source.into(), size.into()],
                "",
            )
            .or_llvm_err()
            .map(|_| ())
    }
    fn malloc(&self, size: IntValue<'ctx>) -> Result<PointerValue<'ctx>> {
        let f = super::super::error::get_or_declare_function(
            self.module,
            "verum_alloc",
            self.context
                .ptr_type(Default::default())
                .fn_type(&[self.context.i64_type().into()], false),
        );
        let pointer = self
            .builder
            .build_call(f, &[size.into()], "copy_storage")
            .or_llvm_err()?
            .basic_value_or("copy allocator")?
            .into_pointer_value();
        self.guard_reason(
            self.builder
                .build_is_not_null(pointer, "copy_allocated")
                .or_llvm_err()?,
            "copy_allocation_ready",
            CopyFailure::AllocationFailure,
        )?;
        Ok(pointer)
    }
    fn release(&self, value: PointerValue<'ctx>, size: IntValue<'ctx>) -> Result<()> {
        let f = super::super::error::get_or_declare_function(
            self.module,
            "verum_dealloc",
            self.context.void_type().fn_type(
                &[value.get_type().into(), self.context.i64_type().into()],
                false,
            ),
        );
        self.builder
            .build_call(f, &[value.into(), size.into()], "")
            .or_llvm_err()
            .map(|_| ())
    }
    fn workspace(
        &self,
        cell: PointerValue<'ctx>,
        capacity: PointerValue<'ctx>,
        needed: IntValue<'ctx>,
        stride: u64,
        limit: IntValue<'ctx>,
    ) -> Result<()> {
        self.guard_reason(
            self.builder
                .build_int_compare(IntPredicate::ULE, needed, limit, "copy_workspace_bound")
                .or_llvm_err()?,
            "copy_workspace_allowed",
            CopyFailure::WorkLimit,
        )?;
        let old_capacity = self.load(capacity, 0)?;
        let grow = self.block("copy_grow_workspace");
        let ready = self.block("copy_workspace_ready");
        self.builder
            .build_conditional_branch(
                self.builder
                    .build_int_compare(
                        IntPredicate::UGT,
                        needed,
                        old_capacity,
                        "copy_workspace_full",
                    )
                    .or_llvm_err()?,
                grow,
                ready,
            )
            .or_llvm_err()?;
        self.builder.position_at_end(grow);
        let doubled = self
            .builder
            .build_int_mul(old_capacity, self.integer(2), "copy_workspace_double")
            .or_llvm_err()?;
        let enlarged = self
            .builder
            .build_select(
                self.equal(old_capacity, self.integer(0))?,
                self.integer(8),
                doubled,
                "copy_workspace_enlarged",
            )
            .or_llvm_err()?
            .into_int_value();
        let count = self
            .builder
            .build_select(
                self.builder
                    .build_int_compare(IntPredicate::UGT, enlarged, limit, "copy_workspace_clamped")
                    .or_llvm_err()?,
                limit,
                enlarged,
                "copy_workspace_capacity",
            )
            .or_llvm_err()?
            .into_int_value();
        let allocation = self.malloc(
            self.builder
                .build_int_mul(count, self.integer(stride), "copy_workspace_bytes")
                .or_llvm_err()?,
        )?;
        let old = self.pointer(self.load(cell, 0)?)?;
        let old_bytes = self
            .builder
            .build_int_mul(
                old_capacity,
                self.integer(stride),
                "copy_old_workspace_bytes",
            )
            .or_llvm_err()?;
        let copy = self.block("copy_old_workspace");
        let publish = self.block("copy_workspace_publish");
        self.builder
            .build_conditional_branch(self.equal(old_capacity, self.integer(0))?, publish, copy)
            .or_llvm_err()?;
        self.builder.position_at_end(copy);
        self.memcpy(allocation, old, old_bytes)?;
        self.release(old, old_bytes)?;
        self.jump(publish)?;
        self.builder.position_at_end(publish);
        self.store(cell, 0, self.word(allocation)?)?;
        self.store(capacity, 0, count)?;
        self.jump(ready)?;
        self.builder.position_at_end(ready);
        Ok(())
    }
    fn journal_room(&self) -> Result<()> {
        let count = self
            .builder
            .build_int_add(
                self.load(self.journal_len, 0)?,
                self.integer(1),
                "copy_journal_needed",
            )
            .or_llvm_err()?;
        let limit = self
            .builder
            .build_int_mul(self.max_work, self.integer(2), "copy_journal_limit")
            .or_llvm_err()?;
        self.workspace(
            self.journal,
            self.journal_capacity,
            count,
            JOURNAL_BYTES,
            limit,
        )
    }
    fn journal_entry(&self, index: IntValue<'ctx>) -> Result<PointerValue<'ctx>> {
        self.address(
            self.pointer(self.load(self.journal, 0)?)?,
            self.builder
                .build_int_mul(index, self.integer(JOURNAL_BYTES), "copy_journal_offset")
                .or_llvm_err()?,
        )
    }
    fn record_allocation(
        &self,
        kind: u64,
        pointer: PointerValue<'ctx>,
        bytes: IntValue<'ctx>,
        counter: IntValue<'ctx>,
        units: u32,
    ) -> Result<()> {
        let index = self.load(self.journal_len, 0)?;
        let entry = self.journal_entry(index)?;
        self.store(entry, 0, self.integer(kind))?;
        self.store(entry, 8, self.word(pointer)?)?;
        self.store(entry, 16, bytes)?;
        self.store(entry, 24, counter)?;
        self.store(entry, 32, self.integer(u64::from(units)))?;
        self.store(
            self.journal_len,
            0,
            self.builder
                .build_int_add(index, self.integer(1), "copy_journal_count")
                .or_llvm_err()?,
        )
    }
    fn new_object(
        &self,
        owner: IntValue<'ctx>,
        bytes: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        let payload = self
            .builder
            .build_int_sub(
                bytes,
                self.integer(RuntimeLowering::OBJECT_HEADER_SIZE),
                "copy_payload_bytes",
            )
            .or_llvm_err()?;
        self.charge(self.bytes, payload, "copy_allocation_budget")?;
        self.journal_room()?;
        let pointer = self.malloc(bytes)?;
        // Reserve-before-allocate makes this journal publication infallible.
        self.record_allocation(0, pointer, bytes, self.integer(0), 0)?;
        let runtime = RuntimeLowering::new(self.context);
        self.builder
            .build_call(
                runtime.get_or_declare_memset(self.module)?,
                &[
                    pointer.into(),
                    self.context.i32_type().const_zero().into(),
                    bytes.into(),
                ],
                "",
            )
            .or_llvm_err()?;
        self.builder.build_store(pointer, owner).or_llvm_err()?;
        let size = self
            .builder
            .build_int_truncate(bytes, self.context.i32_type(), "copy_header_size")
            .or_llvm_err()?;
        self.builder
            .build_store(
                self.address(
                    pointer,
                    self.integer(verum_common::layout::OBJECT_HEADER_SIZE_OFFSET),
                )?,
                size,
            )
            .or_llvm_err()?;
        super::super::object_storage::stamp_os(self.context, &self.builder, pointer, bytes)?;
        Ok(pointer)
    }
    fn flat(&self, bytes: IntValue<'ctx>) -> Result<PointerValue<'ctx>> {
        self.charge(self.bytes, bytes, "copy_flat_budget")?;
        self.journal_room()?;
        let pointer = self.malloc(bytes)?;
        self.record_allocation(0, pointer, bytes, self.integer(0), 0)?;
        Ok(pointer)
    }
    fn raw(&self, bytes: IntValue<'ctx>) -> Result<PointerValue<'ctx>> {
        self.charge(self.bytes, bytes, "copy_backing_budget")?;
        self.journal_room()?;
        let allocate = super::super::error::get_or_declare_function(
            self.module,
            "verum_try_cbgr_allocate_aligned",
            self.context.ptr_type(Default::default()).fn_type(
                &[
                    self.context.i64_type().into(),
                    self.context.i64_type().into(),
                ],
                false,
            ),
        );
        let pointer = self
            .builder
            .build_call(
                allocate,
                &[bytes.into(), self.integer(8).into()],
                "copy_owned_backing",
            )
            .or_llvm_err()?
            .basic_value_or("copy backing allocation")?
            .into_pointer_value();
        self.guard_reason(
            self.builder
                .build_is_not_null(pointer, "copy_backing_allocated")
                .or_llvm_err()?,
            "copy_backing_ready",
            CopyFailure::AllocationFailure,
        )?;
        self.record_allocation(1, pointer, bytes, self.integer(0), 0)?;
        Ok(pointer)
    }
    fn workspace_release(
        &self,
        cell: PointerValue<'ctx>,
        capacity: PointerValue<'ctx>,
        stride: u64,
    ) -> Result<()> {
        let pointer = self.pointer(self.load(cell, 0)?)?;
        let release = self.block("copy_workspace_release");
        let done = self.block("copy_workspace_released");
        self.builder
            .build_conditional_branch(
                self.builder
                    .build_is_null(pointer, "copy_no_workspace")
                    .or_llvm_err()?,
                done,
                release,
            )
            .or_llvm_err()?;
        self.builder.position_at_end(release);
        self.release(
            pointer,
            self.builder
                .build_int_mul(
                    self.load(capacity, 0)?,
                    self.integer(stride),
                    "copy_workspace_extent",
                )
                .or_llvm_err()?,
        )?;
        self.jump(done)?;
        self.builder.position_at_end(done);
        Ok(())
    }
    fn counter_units(&self, row: PointerValue<'ctx>) -> Result<IntValue<'ctx>> {
        self.builder.build_int_truncate(self.load(row, 32)?, self.context.i32_type(), "copy_counter_units")
            .or_llvm_err()
    }
    fn commit(&self) -> Result<()> {
        let top = self.block("copy_commit");
        let probe = self.block("copy_commit_entry");
        let acquire = self.block("copy_commit_retain");
        let acquired = self.block("copy_commit_acquired");
        let next = self.block("copy_commit_next");
        let done = self.block("copy_committed");
        let entry = self
            .builder
            .get_insert_block()
            .or_internal("copy commit predecessor")?;
        self.jump(top)?;
        self.builder.position_at_end(top);
        let index = self
            .builder
            .build_phi(self.context.i64_type(), "copy_commit_index")
            .or_llvm_err()?;
        index.add_incoming(&[(&self.integer(0), entry)]);
        let selected = index.as_basic_value().into_int_value();
        self.builder
            .build_conditional_branch(
                self.equal(selected, self.load(self.journal_len, 0)?)?,
                done,
                probe,
            )
            .or_llvm_err()?;
        self.builder.position_at_end(probe);
        let row = self.journal_entry(selected)?;
        self.builder
            .build_conditional_branch(
                self.equal(self.load(row, 0)?, self.integer(2))?,
                acquire,
                next,
            )
            .or_llvm_err()?;
        self.builder.position_at_end(acquire);
        if let Some((retain, _)) = self.counters {
            let counter = self.pointer(self.load(row, 24)?)?;
            let success = self
                .builder
                .build_call(retain, &[counter.into(), self.counter_units(row)?.into()], "copy_retained")
                .or_llvm_err()?
                .basic_value_or("checked retain")?
                .into_int_value();
            self.guard_reason(success, "copy_retain_accepted", CopyFailure::RetainRefused)?;
            self.jump(acquired)?;
        } else {
            self.jump(self.fail)?;
        }
        self.builder.position_at_end(acquired);
        self.store(row, 0, self.integer(3))?;
        self.jump(next)?;
        self.builder.position_at_end(next);
        let after = self
            .builder
            .build_int_add(selected, self.integer(1), "copy_commit_after")
            .or_llvm_err()?;
        self.jump(top)?;
        index.add_incoming(&[(&after, next)]);
        self.builder.position_at_end(done);
        Ok(())
    }
    fn rollback(&self) -> Result<IntValue<'ctx>> {
        let valid = self
            .builder
            .build_alloca(self.context.bool_type(), "copy_rollback_valid")
            .or_llvm_err()?;
        self.builder
            .build_store(valid, self.context.bool_type().const_int(1, false))
            .or_llvm_err()?;
        let top = self.block("copy_rollback");
        let probe = self.block("copy_rollback_entry");
        let undo = self.block("copy_rollback_retain");
        let storage = self.block("copy_rollback_storage");
        let raw = self.block("copy_rollback_raw");
        let object = self.block("copy_rollback_object");
        let next = self.block("copy_rollback_next");
        let done = self.block("copy_rolled_back");
        self.jump(top)?;
        self.builder.position_at_end(top);
        let count = self.load(self.journal_len, 0)?;
        self.builder
            .build_conditional_branch(self.equal(count, self.integer(0))?, done, probe)
            .or_llvm_err()?;
        self.builder.position_at_end(probe);
        let index = self
            .builder
            .build_int_sub(count, self.integer(1), "copy_rollback_index")
            .or_llvm_err()?;
        self.store(self.journal_len, 0, index)?;
        let row = self.journal_entry(index)?;
        let kind = self.load(row, 0)?;
        let pointer = self.pointer(self.load(row, 8)?)?;
        self.builder
            .build_conditional_branch(self.equal(kind, self.integer(3))?, undo, storage)
            .or_llvm_err()?;
        self.builder.position_at_end(undo);
        if let Some((_, release)) = self.counters {
            let counter = self.pointer(self.load(row, 24)?)?;
            // The operation still owns the original: this subtracts exactly
            // one successful local retain, never overwrites a previous count.
            let success = self
                .builder
                .build_call(release, &[counter.into(), self.counter_units(row)?.into()], "copy_retain_released")
                .or_llvm_err()?
                .basic_value_or("rollback result")?
                .into_int_value();
            let previous = self
                .builder
                .build_load(self.context.bool_type(), valid, "copy_rollback_so_far")
                .or_llvm_err()?
                .into_int_value();
            self.builder
                .build_store(
                    valid,
                    self.builder
                        .build_and(previous, success, "copy_rollback_complete")
                        .or_llvm_err()?,
                )
                .or_llvm_err()?;
        } else {
            self.builder
                .build_store(valid, self.context.bool_type().const_zero())
                .or_llvm_err()?;
        }
        self.jump(storage)?;
        self.builder.position_at_end(storage);
        // A closure capture records only its existing counter. There is no
        // wrapper allocation to reclaim when its staged retain rolls back.
        let free_storage = self.block("copy_rollback_allocation");
        let no_wrapper = self.builder.build_is_null(pointer, "copy_counter_only").or_llvm_err()?;
        self.builder.build_conditional_branch(no_wrapper, next, free_storage).or_llvm_err()?;
        self.builder.position_at_end(free_storage);
        self.builder
            .build_conditional_branch(self.equal(kind, self.integer(1))?, raw, object)
            .or_llvm_err()?;
        self.builder.position_at_end(raw);
        let release = super::super::error::get_or_declare_function(
            self.module,
            "verum_cbgr_deallocate",
            self.context
                .void_type()
                .fn_type(&[self.context.ptr_type(Default::default()).into()], false),
        );
        self.builder
            .build_call(release, &[pointer.into()], "")
            .or_llvm_err()?;
        self.jump(next)?;
        self.builder.position_at_end(object);
        self.release(pointer, self.load(row, 16)?)?;
        self.jump(next)?;
        self.builder.position_at_end(next);
        self.jump(top)?;
        self.builder.position_at_end(done);
        Ok(self
            .builder
            .build_load(self.context.bool_type(), valid, "copy_rollback_succeeded")
            .or_llvm_err()?
            .into_int_value())
    }
    fn frame(&self, index: IntValue<'ctx>) -> Result<PointerValue<'ctx>> {
        let base = self.pointer(self.load(self.stack, 0)?)?;
        self.address(
            base,
            self.builder
                .build_int_mul(index, self.integer(FRAME_BYTES), "copy_frame_offset")
                .or_llvm_err()?,
        )
    }
    fn initialize(
        &self,
        frame: PointerValue<'ctx>,
        source: IntValue<'ctx>,
        target: PointerValue<'ctx>,
        node: NodeId,
    ) -> Result<()> {
        self.store(frame, 0, source)?;
        self.store(frame, 8, self.word(target)?)?;
        self.store(frame, 16, self.integer(node.0 as u64))?;
        self.store(frame, 24, self.integer(u64::MAX))?;
        self.store(frame, 80, self.integer(0))?;
        self.store(frame, 88, self.integer(0))
    }
    fn child(
        &self,
        frame: PointerValue<'ctx>,
        source: PointerValue<'ctx>,
        target: PointerValue<'ctx>,
        node: NodeId,
    ) -> Result<()> {
        let value = self.load(source, 0)?;
        let index = self.load(frame, 24)?;
        self.store(
            frame,
            24,
            self.builder
                .build_int_add(index, self.integer(1), "copy_next_child")
                .or_llvm_err()?,
        )?;
        let depth = self.load(self.depth, 0)?;
        let next = self
            .builder
            .build_int_add(depth, self.integer(1), "copy_push_depth")
            .or_llvm_err()?;
        self.workspace(self.stack, self.capacity, next, FRAME_BYTES, self.max_work)?;
        self.initialize(self.frame(depth)?, value, target, node)?;
        self.store(self.depth, 0, next)?;
        self.jump(self.top)
    }
    fn owned(&self, frame: PointerValue<'ctx>, owner: TypeId) -> Result<PointerValue<'ctx>> {
        let source = self.load(frame, 0)?;
        self.guard(
            self.builder
                .build_int_compare(IntPredicate::NE, source, self.integer(0), "copy_nonnull")
                .or_llvm_err()?,
            "copy_live",
        )?;
        let pointer = self.pointer(source)?;
        let id = self
            .builder
            .build_load(self.context.i32_type(), pointer, "copy_type")
            .or_llvm_err()?
            .into_int_value();
        self.guard(
            self.builder
                .build_int_compare(
                    IntPredicate::EQ,
                    id,
                    self.context.i32_type().const_int(u64::from(owner.0), false),
                    "copy_owner",
                )
                .or_llvm_err()?,
            "copy_owner_valid",
        )?;
        self.acyclic(frame, source)?;
        Ok(pointer)
    }
    fn active_bucket(
        &self,
        table: PointerValue<'ctx>,
        capacity: IntValue<'ctx>,
        source: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        // Mix all address bits: native object allocations can be page-aligned.
        let mut hash = source;
        for factor in [0xff51afd7ed558ccdu64, 0xc4ceb9fe1a85ec53] {
            let shifted = self
                .builder
                .build_right_shift(hash, self.integer(33), false, "copy_address_shift")
                .or_llvm_err()?;
            hash = self
                .builder
                .build_xor(hash, shifted, "copy_address_mix")
                .or_llvm_err()?;
            hash = self
                .builder
                .build_int_mul(hash, self.integer(factor), "copy_address_hash")
                .or_llvm_err()?;
        }
        let shifted = self
            .builder
            .build_right_shift(hash, self.integer(33), false, "copy_address_shift")
            .or_llvm_err()?;
        hash = self
            .builder
            .build_xor(hash, shifted, "copy_address_mix")
            .or_llvm_err()?;
        let mask = self
            .builder
            .build_int_sub(capacity, self.integer(1), "copy_active_mask")
            .or_llvm_err()?;
        let bucket = self
            .builder
            .build_and(hash, mask, "copy_active_bucket")
            .or_llvm_err()?;
        let offset = self
            .builder
            .build_int_mul(bucket, self.integer(8), "copy_active_offset")
            .or_llvm_err()?;
        self.address(table, offset)
    }
    fn active_room(&self) -> Result<()> {
        let count = self.load(self.active_len, 0)?;
        let needed = self
            .builder
            .build_int_add(count, self.integer(1), "copy_active_needed")
            .or_llvm_err()?;
        self.guard_reason(
            self.builder
                .build_int_compare(
                    IntPredicate::ULE,
                    needed,
                    self.max_work,
                    "copy_active_bound",
                )
                .or_llvm_err()?,
            "copy_active_allowed",
            CopyFailure::WorkLimit,
        )?;
        let capacity = self.load(self.active_capacity, 0)?;
        let twice = self
            .builder
            .build_int_mul(needed, self.integer(2), "copy_active_load")
            .or_llvm_err()?;
        let grow = self.block("copy_active_grow");
        let ready = self.block("copy_active_ready");
        self.builder
            .build_conditional_branch(
                self.builder
                    .build_int_compare(IntPredicate::UGT, twice, capacity, "copy_active_full")
                    .or_llvm_err()?,
                grow,
                ready,
            )
            .or_llvm_err()?;
        self.builder.position_at_end(grow);
        let doubled = self
            .builder
            .build_int_mul(capacity, self.integer(2), "copy_active_double")
            .or_llvm_err()?;
        let enlarged = self
            .builder
            .build_select(
                self.equal(capacity, self.integer(0))?,
                self.integer(8),
                doubled,
                "copy_active_capacity",
            )
            .or_llvm_err()?
            .into_int_value();
        let bytes = self
            .builder
            .build_int_mul(enlarged, self.integer(8), "copy_active_bytes")
            .or_llvm_err()?;
        let table = self.malloc(bytes)?;
        self.builder
            .build_call(
                RuntimeLowering::new(self.context).get_or_declare_memset(self.module)?,
                &[
                    table.into(),
                    self.context.i32_type().const_zero().into(),
                    bytes.into(),
                ],
                "",
            )
            .or_llvm_err()?;
        // Rehash only live DFS frames. The table is private, and no fallible
        // operation occurs between allocation and publication of the new table.
        let old = self.pointer(self.load(self.active, 0)?)?;
        let depth = self.load(self.depth, 0)?;
        let scan = self.block("copy_active_rehash");
        let row = self.block("copy_active_rehash_row");
        let insert = self.block("copy_active_rehash_insert");
        let next = self.block("copy_active_rehash_next");
        let publish = self.block("copy_active_publish");
        let entry = self
            .builder
            .get_insert_block()
            .or_internal("copy active predecessor")?;
        self.jump(scan)?;
        self.builder.position_at_end(scan);
        let phi = self
            .builder
            .build_phi(self.context.i64_type(), "copy_rehash_index")
            .or_llvm_err()?;
        phi.add_incoming(&[(&self.integer(0), entry)]);
        let index = phi.as_basic_value().into_int_value();
        self.builder
            .build_conditional_branch(self.equal(index, depth)?, publish, row)
            .or_llvm_err()?;
        self.builder.position_at_end(row);
        let frame = self.frame(index)?;
        self.builder
            .build_conditional_branch(
                self.equal(self.load(frame, 88)?, self.integer(0))?,
                next,
                insert,
            )
            .or_llvm_err()?;
        self.builder.position_at_end(insert);
        let slot = self.active_bucket(table, enlarged, self.load(frame, 0)?)?;
        self.store(frame, 80, self.load(slot, 0)?)?;
        self.store(
            slot,
            0,
            self.builder
                .build_int_add(index, self.integer(1), "copy_rehash_link")
                .or_llvm_err()?,
        )?;
        self.jump(next)?;
        self.builder.position_at_end(next);
        let following = self
            .builder
            .build_int_add(index, self.integer(1), "copy_rehash_next")
            .or_llvm_err()?;
        self.jump(scan)?;
        phi.add_incoming(&[(&following, next)]);
        self.builder.position_at_end(publish);
        self.store(self.active, 0, self.word(table)?)?;
        self.store(self.active_capacity, 0, enlarged)?;
        let release = self.block("copy_active_release_old");
        self.builder
            .build_conditional_branch(self.equal(capacity, self.integer(0))?, ready, release)
            .or_llvm_err()?;
        self.builder.position_at_end(release);
        let old_bytes = self
            .builder
            .build_int_mul(capacity, self.integer(8), "copy_active_old_bytes")
            .or_llvm_err()?;
        self.release(old, old_bytes)?;
        self.jump(ready)?;
        self.builder.position_at_end(ready);
        Ok(())
    }
    fn acyclic(&self, frame: PointerValue<'ctx>, source: IntValue<'ctx>) -> Result<()> {
        // Bucket chains are links in the active DFS stack. Removal is LIFO,
        // so a finished node is always its bucket head: no tombstones or stale
        // graph-wide identities remain to reject a repeated independent copy.
        self.active_room()?;
        let table = self.pointer(self.load(self.active, 0)?)?;
        let slot = self.active_bucket(table, self.load(self.active_capacity, 0)?, source)?;
        let head = self.load(slot, 0)?;
        let depth = self.load(self.depth, 0)?;
        let scan = self.block("copy_active_lookup");
        let row = self.block("copy_active_probe");
        let insert = self.block("copy_active_insert");
        let entry = self
            .builder
            .get_insert_block()
            .or_internal("copy active entry")?;
        self.jump(scan)?;
        self.builder.position_at_end(scan);
        let link = self
            .builder
            .build_phi(self.context.i64_type(), "copy_active_link")
            .or_llvm_err()?;
        let examined = self
            .builder
            .build_phi(self.context.i64_type(), "copy_active_examined")
            .or_llvm_err()?;
        link.add_incoming(&[(&head, entry)]);
        examined.add_incoming(&[(&self.integer(0), entry)]);
        let selected = link.as_basic_value().into_int_value();
        let steps = examined.as_basic_value().into_int_value();
        self.builder
            .build_conditional_branch(self.equal(selected, self.integer(0))?, insert, row)
            .or_llvm_err()?;
        self.builder.position_at_end(row);
        self.guard(
            self.builder
                .build_int_compare(IntPredicate::ULE, selected, depth, "copy_active_link_bound")
                .or_llvm_err()?,
            "copy_active_link_valid",
        )?;
        self.guard(
            self.builder
                .build_int_compare(IntPredicate::ULT, steps, depth, "copy_active_probe_bound")
                .or_llvm_err()?,
            "copy_active_probe_valid",
        )?;
        let index = self
            .builder
            .build_int_sub(selected, self.integer(1), "copy_active_index")
            .or_llvm_err()?;
        let ancestor = self.frame(index)?;
        self.guard_reason(
            self.builder
                .build_int_compare(
                    IntPredicate::NE,
                    self.load(ancestor, 0)?,
                    source,
                    "copy_acyclic",
                )
                .or_llvm_err()?,
            "copy_ancestor_distinct",
            CopyFailure::OwnedCycle,
        )?;
        let following = self.load(ancestor, 80)?;
        let next_steps = self
            .builder
            .build_int_add(steps, self.integer(1), "copy_active_next_probe")
            .or_llvm_err()?;
        let predecessor = self
            .builder
            .get_insert_block()
            .or_internal("copy active probe predecessor")?;
        self.jump(scan)?;
        link.add_incoming(&[(&following, predecessor)]);
        examined.add_incoming(&[(&next_steps, predecessor)]);
        self.builder.position_at_end(insert);
        self.store(frame, 80, head)?;
        self.store(frame, 88, self.integer(1))?;
        self.store(slot, 0, depth)?;
        self.store(
            self.active_len,
            0,
            self.builder
                .build_int_add(
                    self.load(self.active_len, 0)?,
                    self.integer(1),
                    "copy_active_count",
                )
                .or_llvm_err()?,
        )
    }
    fn active_remove(&self, frame: PointerValue<'ctx>) -> Result<()> {
        let remove = self.block("copy_active_remove");
        let done = self.block("copy_active_removed");
        self.builder
            .build_conditional_branch(
                self.equal(self.load(frame, 88)?, self.integer(0))?,
                done,
                remove,
            )
            .or_llvm_err()?;
        self.builder.position_at_end(remove);
        let table = self.pointer(self.load(self.active, 0)?)?;
        let slot = self.active_bucket(
            table,
            self.load(self.active_capacity, 0)?,
            self.load(frame, 0)?,
        )?;
        self.guard(
            self.equal(self.load(slot, 0)?, self.load(self.depth, 0)?)?,
            "copy_active_lifo",
        )?;
        self.store(slot, 0, self.load(frame, 80)?)?;
        self.store(frame, 88, self.integer(0))?;
        let count = self.load(self.active_len, 0)?;
        self.guard(
            self.builder
                .build_int_compare(
                    IntPredicate::UGT,
                    count,
                    self.integer(0),
                    "copy_active_nonempty",
                )
                .or_llvm_err()?,
            "copy_active_count_valid",
        )?;
        self.store(
            self.active_len,
            0,
            self.builder
                .build_int_sub(count, self.integer(1), "copy_active_count")
                .or_llvm_err()?,
        )?;
        self.jump(done)?;
        self.builder.position_at_end(done);
        Ok(())
    }
    fn duplicate(
        &self,
        source: PointerValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        let owner = self
            .builder
            .build_load(self.context.i32_type(), source, "copy_declared_owner")
            .or_llvm_err()?
            .into_int_value();
        let target = self.new_object(owner, size)?;
        let header = self.integer(RuntimeLowering::OBJECT_HEADER_SIZE);
        self.memcpy(
            self.address(target, header)?,
            self.address(source, header)?,
            self.builder
                .build_int_sub(size, header, "copy_owned_payload")
                .or_llvm_err()?,
        )?;
        Ok(target)
    }
    fn shape(&self, source: PointerValue<'ctx>, bytes: u64) -> Result<()> {
        let size = self
            .builder
            .build_load(
                self.context.i32_type(),
                self.address(source, self.integer(12))?,
                "copy_object_size",
            )
            .or_llvm_err()?
            .into_int_value();
        self.guard(
            self.builder
                .build_int_compare(
                    IntPredicate::EQ,
                    size,
                    self.context.i32_type().const_int(bytes, false),
                    "copy_exact_extent",
                )
                .or_llvm_err()?,
            "copy_shape_valid",
        )
    }
    fn entered(
        &self,
        frame: PointerValue<'ctx>,
        result: PointerValue<'ctx>,
        input: PointerValue<'ctx>,
        output: PointerValue<'ctx>,
        count: IntValue<'ctx>,
    ) -> Result<()> {
        self.store(frame, 32, self.word(result)?)?;
        self.store(frame, 40, self.word(input)?)?;
        self.store(frame, 48, self.word(output)?)?;
        self.store(frame, 56, count)?;
        self.store(frame, 24, self.integer(0))?;
        self.jump(self.top)
    }
    fn record(
        &self,
        frame: PointerValue<'ctx>,
        owner: TypeId,
        fields: &[NodeId],
        offset: u64,
    ) -> Result<()> {
        let source = self.owned(frame, owner)?;
        let slots = fields.len();
        let bytes = RuntimeLowering::OBJECT_HEADER_SIZE + offset + slots as u64 * 8;
        super::super::object_storage::check_extent(bytes)?;
        // Copy borrows the input view; only its newly allocated output acquires
        // a destruction receipt. The input can be external live record storage.
        self.shape(source, bytes)?;
        let output = self.duplicate(source, self.integer(bytes))?;
        self.entered(
            frame,
            output,
            self.address(source, self.integer(24 + offset))?,
            self.address(output, self.integer(24 + offset))?,
            self.integer(fields.len() as u64),
        )
    }
    fn field_child(&self, frame: PointerValue<'ctx>, fields: &[NodeId]) -> Result<()> {
        let index = self.load(frame, 24)?;
        let cases: List<_> = fields
            .iter()
            .enumerate()
            .map(|(i, _)| (self.integer(i as u64), self.block("copy_field")))
            .collect();
        self.builder
            .build_switch(index, self.fail, cases.as_slice())
            .or_llvm_err()?;
        for ((_, block), node) in cases.iter().zip(fields) {
            self.builder.position_at_end(*block);
            let offset = self
                .builder
                .build_int_mul(index, self.integer(8), "copy_field_offset")
                .or_llvm_err()?;
            let input = self.address(self.pointer(self.load(frame, 40)?)?, offset)?;
            let output = self.address(self.pointer(self.load(frame, 48)?)?, offset)?;
            self.child(frame, input, output, *node)?;
        }
        Ok(())
    }
    fn list(
        &self,
        frame: PointerValue<'ctx>,
        element: NodeId,
        length: Option<u64>,
        plan: &CopyPlan,
    ) -> Result<()> {
        let source = self.pointer(self.load(frame, 0)?)?;
        self.guard(
            self.builder
                .build_is_not_null(source, "copy_list_present")
                .or_llvm_err()?,
            "copy_list_live",
        )?;
        self.shape(source, 48)?;
        let len = self.load(source, verum_common::layout::LIST_LEN_OFFSET)?;
        let cap = self.load(source, verum_common::layout::LIST_CAP_OFFSET)?;
        self.guard(
            self.builder
                .build_int_compare(IntPredicate::ULE, len, cap, "copy_list_length")
                .or_llvm_err()?,
            "copy_list_initialized",
        )?;
        if let Some(length) = length {
            self.guard(self.equal(len, self.integer(length))?, "copy_array_length")?;
        }
        let checked = self
            .module
            .get_function("verum_list_storage_address_checked")
            .or_missing_fn("verum_list_storage_address_checked")?;
        let result = self
            .builder
            .build_call(
                checked,
                &[source.into(), self.integer(0).into(), len.into()],
                "copy_list_shape",
            )
            .or_llvm_err()?
            .basic_value_or("checked List storage")?
            .into_struct_value();
        let valid = self
            .builder
            .build_extract_value(result, 0, "copy_list_valid")
            .or_llvm_err()?
            .into_int_value();
        self.guard(valid, "copy_list_storage_valid")?;
        self.acyclic(frame, self.load(frame, 0)?)?;
        let input = self
            .builder
            .build_extract_value(result, 1, "copy_list_input")
            .or_llvm_err()?
            .into_pointer_value();
        let width = self
            .builder
            .build_extract_value(result, 2, "copy_list_width")
            .or_llvm_err()?
            .into_int_value();
        let scalar = matches!(plan.nodes[element.0], CopyNode::Identity);
        if !scalar {
            self.guard(
                self.equal(width, self.integer(8))?,
                "copy_compound_encoding",
            )?;
        }
        let encoding = self
            .builder
            .build_load(self.context.i32_type(), source, "copy_list_encoding")
            .or_llvm_err()?
            .into_int_value();
        let output = self.new_object(encoding, self.integer(48))?;
        self.store(output, verum_common::layout::LIST_LEN_OFFSET, len)?;
        self.store(output, verum_common::layout::LIST_CAP_OFFSET, cap)?;
        let empty = self.block("copy_list_empty");
        let nonempty = self.block("copy_list_backing");
        let ready = self.block("copy_list_ready");
        self.builder
            .build_conditional_branch(self.equal(cap, self.integer(0))?, empty, nonempty)
            .or_llvm_err()?;
        self.builder.position_at_end(empty);
        self.jump(ready)?;
        self.builder.position_at_end(nonempty);
        let target = self.raw(
            self.builder
                .build_int_mul(cap, width, "copy_list_backing_extent")
                .or_llvm_err()?,
        )?;
        let filled = self.block("copy_list_filled");
        let copy = self.block("copy_list_initialized_prefix");
        self.builder
            .build_conditional_branch(self.equal(len, self.integer(0))?, filled, copy)
            .or_llvm_err()?;
        self.builder.position_at_end(copy);
        self.memcpy(
            target,
            input,
            self.builder
                .build_int_mul(len, width, "copy_list_initialized_bytes")
                .or_llvm_err()?,
        )?;
        self.jump(filled)?;
        self.builder.position_at_end(filled);
        self.store(
            output,
            verum_common::layout::LIST_PTR_OFFSET,
            self.word(target)?,
        )?;
        self.jump(ready)?;
        self.builder.position_at_end(ready);
        let address = self
            .builder
            .build_phi(target.get_type(), "copy_list_output")
            .or_llvm_err()?;
        address.add_incoming(&[(&target.get_type().const_null(), empty), (&target, filled)]);
        self.entered(
            frame,
            output,
            input,
            address.as_basic_value().into_pointer_value(),
            if scalar { self.integer(0) } else { len },
        )
    }
    fn container(&self, frame: PointerValue<'ctx>, owner: TypeId, map: bool) -> Result<()> {
        let source = self.owned(frame, owner)?;
        self.shape(source, 56)?;
        let cap = self.load(source, if map { 32 } else { 48 })?;
        let len = self.load(source, if map { 24 } else { 40 })?;
        let stride = if map { 32 } else { 8 };
        self.bounded(
            cap,
            u32::MAX as u64 / stride as u64,
            "copy_container_capacity",
        )?;
        self.guard(
            self.builder
                .build_int_compare(IntPredicate::ULE, len, cap, "copy_container_length")
                .or_llvm_err()?,
            "copy_container_length_valid",
        )?;
        let pointer_offset = if map { 40 } else { 24 };
        let input = self.pointer(self.load(source, pointer_offset)?)?;
        let extent = self
            .builder
            .build_int_mul(cap, self.integer(stride as u64), "copy_container_extent")
            .or_llvm_err()?;
        let output = self.duplicate(source, self.integer(56))?;
        let empty = self.block("copy_empty_container");
        let nonempty = self.block("copy_container_backing");
        let ready = self.block("copy_container_ready");
        self.builder
            .build_conditional_branch(self.equal(cap, self.integer(0))?, empty, nonempty)
            .or_llvm_err()?;
        self.builder.position_at_end(empty);
        self.guard(
            self.equal(self.word(input)?, self.integer(0))?,
            "copy_empty_backing",
        )?;
        let empty_predecessor = self.builder.get_insert_block().or_internal("empty copy")?;
        self.jump(ready)?;
        self.builder.position_at_end(nonempty);
        self.guard(
            self.builder
                .build_is_not_null(input, "copy_backing_present")
                .or_llvm_err()?,
            "copy_backing_live",
        )?;
        let runtime = RuntimeLowering::new(self.context);
        let header = runtime.emit_cbgr_get_header(&self.builder, input)?;
        let actual = self
            .builder
            .build_load(
                self.context.i32_type(),
                self.address(
                    header,
                    self.integer(verum_common::layout::ALLOCATION_HEADER_SIZE_OFFSET),
                )?,
                "copy_backing_size",
            )
            .or_llvm_err()?
            .into_int_value();
        let actual = self
            .builder
            .build_int_z_extend(actual, self.context.i64_type(), "copy_backing_extent")
            .or_llvm_err()?;
        self.guard(self.equal(actual, extent)?, "copy_owned_backing_valid")?;
        if map {
            self.map_occupancy(input, cap, len)?;
        }
        let target = self.raw(extent)?;
        self.memcpy(target, input, extent)?;
        let filled_predecessor = self.builder.get_insert_block().or_internal("filled copy")?;
        self.jump(ready)?;
        self.builder.position_at_end(ready);
        let joined = self
            .builder
            .build_phi(input.get_type(), "copy_container_target")
            .or_llvm_err()?;
        joined.add_incoming(&[(&input, empty_predecessor), (&target, filled_predecessor)]);
        let target = joined.as_basic_value().into_pointer_value();
        self.store(output, pointer_offset, self.word(target)?)?;
        self.store(frame, 64, cap)?;
        if !map {
            let head = self.load(source, 32)?;
            let empty = self.equal(cap, self.integer(0))?;
            let valid_head = self
                .builder
                .build_int_compare(IntPredicate::ULT, head, cap, "copy_ring_head")
                .or_llvm_err()?;
            let zero_head = self.equal(head, self.integer(0))?;
            self.guard(
                self.builder
                    .build_select(empty, zero_head, valid_head, "copy_ring_valid")
                    .or_llvm_err()?
                    .into_int_value(),
                "copy_ring_head_valid",
            )?;
            self.store(frame, 72, head)?;
        }
        let count = if map {
            self.builder
                .build_int_mul(cap, self.integer(2), "copy_map_slots")
                .or_llvm_err()?
        } else {
            len
        };
        self.entered(frame, output, input, target, count)
    }
    fn map_occupancy(
        &self,
        input: PointerValue<'ctx>,
        capacity: IntValue<'ctx>,
        length: IntValue<'ctx>,
    ) -> Result<()> {
        let scan = self.block("copy_map_scan");
        let probe = self.block("copy_map_probe");
        let done = self.block("copy_map_checked");
        let entry = self
            .builder
            .get_insert_block()
            .or_internal("map scan entry")?;
        self.jump(scan)?;
        self.builder.position_at_end(scan);
        let index = self
            .builder
            .build_phi(self.context.i64_type(), "copy_map_bucket")
            .or_llvm_err()?;
        let occupied = self
            .builder
            .build_phi(self.context.i64_type(), "copy_map_occupied")
            .or_llvm_err()?;
        index.add_incoming(&[(&self.integer(0), entry)]);
        occupied.add_incoming(&[(&self.integer(0), entry)]);
        let selected = index.as_basic_value().into_int_value();
        let count = occupied.as_basic_value().into_int_value();
        self.builder
            .build_conditional_branch(self.equal(selected, capacity)?, done, probe)
            .or_llvm_err()?;
        self.builder.position_at_end(probe);
        self.charge(self.work, self.integer(1), "copy_map_scan_budget")?;
        let offset = self
            .builder
            .build_int_mul(selected, self.integer(32), "copy_map_bucket_offset")
            .or_llvm_err()?;
        let hash = self.load(self.address(input, offset)?, 16)?;
        self.guard(
            self.builder
                .build_int_compare(
                    IntPredicate::SGE,
                    hash,
                    self.integer(u64::MAX),
                    "copy_map_hash_valid",
                )
                .or_llvm_err()?,
            "copy_map_hash_checked",
        )?;
        let used = self
            .builder
            .build_int_compare(IntPredicate::SGT, hash, self.integer(0), "copy_map_used")
            .or_llvm_err()?;
        let next_count = self
            .builder
            .build_int_add(
                count,
                self.builder
                    .build_int_z_extend(used, self.context.i64_type(), "copy_map_used_count")
                    .or_llvm_err()?,
                "copy_map_next_count",
            )
            .or_llvm_err()?;
        let next_index = self
            .builder
            .build_int_add(selected, self.integer(1), "copy_map_next_bucket")
            .or_llvm_err()?;
        let predecessor = self
            .builder
            .get_insert_block()
            .or_internal("map scan predecessor")?;
        self.jump(scan)?;
        index.add_incoming(&[(&next_index, predecessor)]);
        occupied.add_incoming(&[(&next_count, predecessor)]);
        self.builder.position_at_end(done);
        self.guard(
            self.equal(count, length)?,
            "copy_map_occupancy_matches_length",
        )
    }
    fn children(&self, frame: PointerValue<'ctx>, node: &CopyNode) -> Result<()> {
        let index = self.load(frame, 24)?;
        let input = self.pointer(self.load(frame, 40)?)?;
        let output = self.pointer(self.load(frame, 48)?)?;
        match node {
            CopyNode::Record { fields, .. } => self.field_child(frame, fields),
            CopyNode::Sum { variants, .. } => {
                let source = self.pointer(self.load(frame, 0)?)?;
                let tag = self
                    .builder
                    .build_load(
                        self.context.i32_type(),
                        self.address(source, self.integer(24))?,
                        "copy_tag",
                    )
                    .or_llvm_err()?
                    .into_int_value();
                let cases: List<_> = variants
                    .iter()
                    .map(|(tag, _)| {
                        (
                            self.context.i32_type().const_int(u64::from(*tag), false),
                            self.block("copy_variant_fields"),
                        )
                    })
                    .collect();
                self.builder
                    .build_switch(tag, self.fail, cases.as_slice())
                    .or_llvm_err()?;
                for ((_, block), (_, fields)) in cases.iter().zip(variants) {
                    self.builder.position_at_end(*block);
                    self.field_child(frame, fields)?;
                }
                Ok(())
            }
            CopyNode::List { element, .. } | CopyNode::Array { element, .. } => {
                let offset = self
                    .builder
                    .build_int_mul(index, self.integer(8), "copy_element_offset")
                    .or_llvm_err()?;
                self.child(
                    frame,
                    self.address(input, offset)?,
                    self.address(output, offset)?,
                    *element,
                )
            }
            CopyNode::Deque { element, .. } => {
                let cap = self.load(frame, 64)?;
                let selected = self
                    .builder
                    .build_int_unsigned_rem(
                        self.builder
                            .build_int_add(index, self.load(frame, 72)?, "copy_ring_unwrapped")
                            .or_llvm_err()?,
                        cap,
                        "copy_ring_index",
                    )
                    .or_llvm_err()?;
                let offset = self
                    .builder
                    .build_int_mul(selected, self.integer(8), "copy_ring_offset")
                    .or_llvm_err()?;
                self.child(
                    frame,
                    self.address(input, offset)?,
                    self.address(output, offset)?,
                    *element,
                )
            }
            CopyNode::Map { key, value, .. } => {
                let bucket = self
                    .builder
                    .build_int_unsigned_div(index, self.integer(2), "copy_bucket")
                    .or_llvm_err()?;
                let offset = self
                    .builder
                    .build_int_mul(bucket, self.integer(32), "copy_bucket_offset")
                    .or_llvm_err()?;
                let hash = self.load(self.address(input, offset)?, 16)?;
                let occupied = self
                    .builder
                    .build_int_compare(IntPredicate::SGT, hash, self.integer(0), "copy_occupied")
                    .or_llvm_err()?;
                let next = self.block("copy_skip_empty");
                let child = self.block("copy_occupied_entry");
                self.builder
                    .build_conditional_branch(occupied, child, next)
                    .or_llvm_err()?;
                self.builder.position_at_end(next);
                self.charge(self.work, self.integer(2), "copy_map_vacant_budget")?;
                self.store(
                    frame,
                    24,
                    self.builder
                        .build_int_mul(
                            self.builder
                                .build_int_add(bucket, self.integer(1), "copy_next_bucket")
                                .or_llvm_err()?,
                            self.integer(2),
                            "copy_next_key",
                        )
                        .or_llvm_err()?,
                )?;
                self.jump(self.top)?;
                self.builder.position_at_end(child);
                let part = self
                    .builder
                    .build_and(index, self.integer(1), "copy_entry_part")
                    .or_llvm_err()?;
                let key_block = self.block("copy_key");
                let value_block = self.block("copy_value");
                self.builder
                    .build_conditional_branch(
                        self.equal(part, self.integer(0))?,
                        key_block,
                        value_block,
                    )
                    .or_llvm_err()?;
                self.builder.position_at_end(key_block);
                self.child(
                    frame,
                    self.address(input, offset)?,
                    self.address(output, offset)?,
                    *key,
                )?;
                self.builder.position_at_end(value_block);
                let offset = self
                    .builder
                    .build_int_add(offset, self.integer(8), "copy_value_offset")
                    .or_llvm_err()?;
                self.child(
                    frame,
                    self.address(input, offset)?,
                    self.address(output, offset)?,
                    *value,
                )
            }
            _ => self.jump(self.fail),
        }
    }
    fn retained(
        &self,
        frame: PointerValue<'ctx>,
        owner: TypeId,
        contract: &verum_vbc::retain_forward::RetainForward,
    ) -> Result<()> {
        let source = self.pointer(self.load(frame, 0)?)?;
        self.guard(
            self.builder
                .build_is_not_null(source, "copy_handle_present")
                .or_llvm_err()?,
            "copy_handle_live",
        )?;
        let actual = self
            .builder
            .build_load(self.context.i32_type(), source, "copy_handle_owner")
            .or_llvm_err()?
            .into_int_value();
        self.guard(
            self.builder
                .build_int_compare(
                    IntPredicate::EQ,
                    actual,
                    self.context.i32_type().const_int(u64::from(owner.0), false),
                    "copy_handle_exact",
                )
                .or_llvm_err()?,
            "copy_handle_declared",
        )?;
        let layout = verum_vbc::retain_copy::layout(self.declarations, contract.owner())
            .map_err(LlvmLoweringError::Internal)?;
        let bytes = RuntimeLowering::OBJECT_HEADER_SIZE + layout.fields as u64 * 8;
        self.shape(source, bytes)?;
        let mut current = source;
        let mut raw = false;
        let mut counter = None;
        for (index, field) in contract.counter_path().iter().enumerate() {
            self.charge(self.work, self.integer(1), "copy_counter_path_budget")?;
            self.guard(
                self.builder
                    .build_is_not_null(current, "copy_counter_owner_present")
                    .or_llvm_err()?,
                "copy_counter_owner_live",
            )?;
            let id = match &field.record {
                TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => *id,
                _ => {
                    return Err(LlvmLoweringError::internal(
                        "retained field lacks its record owner",
                    ));
                }
            };
            let descriptor = self
                .declarations
                .get_type(id)
                .or_internal("retained field descriptor")?;
            let size = descriptor.fields.len().max(1) as u64 * 8;
            let base = if raw {
                let header = RuntimeLowering::new(self.context)
                    .emit_cbgr_get_header(&self.builder, current)?;
                let extent = self
                    .builder
                    .build_load(
                        self.context.i32_type(),
                        self.address(
                            header,
                            self.integer(verum_common::layout::ALLOCATION_HEADER_SIZE_OFFSET),
                        )?,
                        "copy_counter_extent",
                    )
                    .or_llvm_err()?
                    .into_int_value();
                self.guard(
                    self.builder
                        .build_int_compare(
                            IntPredicate::EQ,
                            extent,
                            self.context.i32_type().const_int(size, false),
                            "copy_counter_extent_exact",
                        )
                        .or_llvm_err()?,
                    "copy_counter_extent_valid",
                )?;
                current
            } else {
                let actual = self
                    .builder
                    .build_load(
                        self.context.i32_type(),
                        current,
                        "copy_counter_record_owner",
                    )
                    .or_llvm_err()?
                    .into_int_value();
                self.guard(
                    self.builder
                        .build_int_compare(
                            IntPredicate::EQ,
                            actual,
                            self.context.i32_type().const_int(u64::from(id.0), false),
                            "copy_counter_record_exact",
                        )
                        .or_llvm_err()?,
                    "copy_counter_record_valid",
                )?;
                self.shape(current, size + RuntimeLowering::OBJECT_HEADER_SIZE)?;
                self.address(current, self.integer(RuntimeLowering::OBJECT_HEADER_SIZE))?
            };
            let slot = self.address(base, self.integer(u64::from(field.index) * 8))?;
            if index + 1 == contract.counter_path().len() {
                counter = Some(slot);
                break;
            }
            raw = match &field.field {
                TypeRef::Reference {
                    tier: verum_vbc::types::CbgrTier::Tier2,
                    ..
                } => true,
                TypeRef::Reference { .. } => {
                    return Err(LlvmLoweringError::internal(
                        "native retained path needs its declared safe reference carrier",
                    ));
                }
                _ => false,
            };
            current = self.pointer(self.load(slot, 0)?)?;
        }
        let counter = counter.or_internal("retained counter field path")?;
        let low = self
            .builder
            .build_and(
                self.word(counter)?,
                self.integer(3),
                "copy_counter_alignment",
            )
            .or_llvm_err()?;
        self.guard(self.equal(low, self.integer(0))?, "copy_counter_aligned")?;
        self.charge(
            self.bytes,
            self.integer(layout.fields as u64 * 8),
            "copy_allocation_budget",
        )?;
        self.journal_room()?;
        let output = super::retain_copy::prepare_wrapper(
            self.context,
            &self.builder,
            self.module,
            source,
            layout,
        )?;
        self.guard_reason(
            self.builder
                .build_is_not_null(output, "copy_retained_wrapper_prepared")
                .or_llvm_err()?,
            "copy_retained_wrapper_ready",
            CopyFailure::AllocationFailure,
        )?;
        // Journal capacity preceded allocation, so this publication cannot fail.
        self.record_allocation(2, output, self.integer(bytes), self.word(counter)?, layout.units)?;
        self.store(frame, 32, self.word(output)?)?;
        self.jump(self.finish)
    }
    fn text(&self, frame: PointerValue<'ctx>) -> Result<()> {
        use super::super::runtime::{TEXT_CAP_OFFSET, TEXT_LEN_OFFSET, TEXT_PTR_OFFSET};
        use super::super::text_storage::{self, Receipt};

        let source_word = self.load(frame, 0)?;
        let empty = self.block("copy_null_text");
        let record = self.block("copy_text_record");
        self.builder.build_conditional_branch(
            self.equal(source_word, self.integer(0))?, empty, record,
        ).or_llvm_err()?;
        self.builder.position_at_end(empty);
        self.store(frame, 32, self.integer(0))?;
        self.jump(self.finish)?;
        self.builder.position_at_end(record);

        // The native Text producer establishes a live flat record. It does not
        // establish a CBGR header before its byte pointer: static, OS and CBGR
        // buffers all use this codec. Never infer a source allocator from cap.
        let source = self.pointer(source_word)?;
        let data = self.load(source, TEXT_PTR_OFFSET)?;
        let len = self.load(source, TEXT_LEN_OFFSET)?;
        let cap = self.load(source, TEXT_CAP_OFFSET)?;
        self.bounded(len, u32::MAX as u64 - 1, "copy_text_length")?;
        self.bounded(cap, u32::MAX as u64 - 1, "copy_text_capacity")?;
        let borrowed = self.equal(cap, self.integer(0))?;
        let fits = self.builder.build_int_compare(IntPredicate::ULE, len, cap, "copy_text_fits")
            .or_llvm_err()?;
        self.guard(self.builder.build_or(borrowed, fits, "copy_text_shape").or_llvm_err()?,
            "copy_text_shape_valid")?;
        // Text's value is its initialized bytes, not its spare reservation.
        // The declared Clone likewise allocates capacity equal to byte length.
        let capacity = len;
        let no_backing = self.equal(capacity, self.integer(0))?;
        let present = self.builder.build_int_compare(IntPredicate::NE, data, self.integer(0), "copy_text_bytes_present")
            .or_llvm_err()?;
        let unallocated = self.builder.build_and(no_backing, borrowed, "copy_text_unallocated").or_llvm_err()?;
        self.guard(self.builder.build_or(unallocated, present, "copy_text_pointer_valid").or_llvm_err()?,
            "copy_text_pointer_ready")?;
        let last_start = self.builder.build_int_sub(self.integer(u64::MAX), len, "copy_text_last_start")
            .or_llvm_err()?;
        self.guard(self.builder.build_int_compare(IntPredicate::ULE, data, last_start, "copy_text_range").or_llvm_err()?,
            "copy_text_range_valid")?;

        let output = self.flat(self.integer(text_storage::DESCRIPTOR_SIZE))?;
        text_storage::stamp(self.context, &self.builder, output, Receipt::ArenaCbgr)?;
        self.store(output, TEXT_PTR_OFFSET, self.integer(0))?;
        self.store(output, TEXT_LEN_OFFSET, len)?;
        self.store(output, TEXT_CAP_OFFSET, capacity)?;
        let allocate = self.block("copy_text_backing");
        let ready = self.block("copy_text_ready");
        self.builder.build_conditional_branch(no_backing, ready, allocate).or_llvm_err()?;
        self.builder.position_at_end(allocate);
        let extent = self.builder.build_int_add(capacity, self.integer(1), "copy_text_extent")
            .or_llvm_err()?;
        let target = self.raw(extent)?;
        let copy = self.block("copy_text_prefix");
        let filled = self.block("copy_text_terminated");
        self.builder.build_conditional_branch(self.equal(len, self.integer(0))?, filled, copy)
            .or_llvm_err()?;
        self.builder.position_at_end(copy);
        self.memcpy(target, self.pointer(data)?, len)?;
        self.jump(filled)?;
        self.builder.position_at_end(filled);
        self.builder.build_store(self.address(target, len)?, self.context.i8_type().const_zero())
            .or_llvm_err()?;
        self.store(output, TEXT_PTR_OFFSET, self.word(target)?)?;
        self.jump(ready)?;
        self.builder.position_at_end(ready);
        self.store(frame, 32, self.word(output)?)?;
        self.jump(self.finish)
    }
    fn root_callable_ownership(&self, frame: PointerValue<'ctx>, node: NodeId) -> Result<IntValue<'ctx>> {
        let mut roots = self.callable_roots.iter().filter(|(id, _, _)| *id == node).peekable();
        if roots.peek().is_none() {
            return Err(LlvmLoweringError::unsupported(
                "native nested callable copy requires its producer-issued environment receipt"));
        }
        // Older images supply lexical capture receipts only for these roots.
        let target = self.load(frame, 8)?;
        let mut allowed = self.context.bool_type().const_zero();
        let mut owned = allowed;
        for &(_, index, has_owner) in roots {
            let root = self.address(self.root_results, self.integer(index as u64 * 8))?;
            let matches = self.equal(target, self.word(root)?)?;
            allowed = self.builder.build_or(allowed, matches, "capture_receipt").or_llvm_err()?;
            if has_owner {
                owned = self.builder.build_or(owned, matches, "capture_owner").or_llvm_err()?;
            }
        }
        self.guard(allowed, "capture_exact_root")?;
        Ok(owned)
    }

    fn callable(&self, frame: PointerValue<'ctx>, node: NodeId) -> Result<()> {
        let source = self.load(frame, 0)?;
        let pointer = self.pointer(source)?;
        let owned = if let Some(registry) = self.registry {
            // Lookup compares registry addresses before reading any incoming
            // carrier. Borrow-only formations cannot match an owning signature.
            let issued = self.builder.build_call(registry.owned, &[pointer.into()], "copy_callable_formation")
                .or_llvm_err()?.basic_value_or("callable formation")?.into_int_value();
            let valid = self.block("copy_callable_valid");
            let targets = self.callable_targets.get(&node).or_internal("missing callable copy declaration")?;
            let cases: List<_> = targets.iter().map(|&target| (self.integer(target), valid)).collect();
            self.builder.build_switch(issued, self.fail, &cases).or_llvm_err()?;
            self.builder.position_at_end(valid);
            // Only an owning NewClosure with captures issues a lifecycle
            // adapter and an initialized owner counter. Stage that counter so
            // all fields retain together, including rollback on refusal.
            let adapter = self.builder.build_call(registry.lifecycle, &[pointer.into()], "copy_callable_lifecycle")
                .or_llvm_err()?.basic_value_or("callable lifecycle")?.into_int_value();
            self.builder.build_int_compare(IntPredicate::NE, adapter, self.integer(0), "copy_callable_owned")
                .or_llvm_err()?
        } else {
            self.root_callable_ownership(frame, node)?
        };
        let retain = self.block("capture_stage_retain");
        let done = self.block("capture_ready");
        self.builder.build_conditional_branch(owned, retain, done).or_llvm_err()?;
        self.builder.position_at_end(retain);
        self.guard(self.builder.build_is_not_null(pointer, "capture_present").or_llvm_err()?, "capture_live")?;
        let counter = self.address(pointer, self.integer(RuntimeLowering::CLOSURE_OWNER_OFFSET))?;
        self.journal_room()?;
        let no_allocation = self.context.ptr_type(Default::default()).const_null();
        self.record_allocation(2, no_allocation, self.integer(0), self.word(counter)?, 1)?;
        self.jump(done)?;
        self.builder.position_at_end(done);
        self.store(frame, 32, source)?;
        self.jump(self.finish)
    }
    fn enter(
        &self,
        frame: PointerValue<'ctx>,
        node: &CopyNode,
        id: usize,
        plan: &CopyPlan,
    ) -> Result<()> {
        match node {
            CopyNode::Identity => {
                self.store(frame, 32, self.load(frame, 0)?)?;
                self.jump(self.finish)
            }
            CopyNode::TensorStorage => {
                let source = self.load(frame, 0)?;
                let check = super::super::error::get_or_declare_function(self.module, "verum_tensor_storage_live",
                    self.context.bool_type().fn_type(&[self.context.i64_type().into()], false));
                let live = self.builder.build_call(check, &[source.into()], "live_tensor_storage")
                    .or_llvm_err()?.basic_value_or("tensor storage receipt")?.into_int_value();
                self.guard(live, "copy_tensor_storage")?;
                self.journal_room()?;
                // The refcount is the first 32-bit word of the issued tensor header.
                let empty = self.context.ptr_type(Default::default()).const_null();
                self.record_allocation(2, empty, self.integer(0), source, 1)?;
                self.store(frame, 32, source)?;
                self.jump(self.finish)
            }
            CopyNode::Text => self.text(frame),
            CopyNode::Callable(_) => self.callable(frame, NodeId(id)),
            CopyNode::Alias(next) => {
                self.store(frame, 16, self.integer(next.0 as u64))?;
                self.jump(self.top)
            }
            CopyNode::Record { owner, fields } => self.record(frame, *owner, fields, 0),
            CopyNode::Sum { owner, variants } => {
                let source = self.pointer(self.load(frame, 0)?)?;
                self.guard(
                    self.builder
                        .build_int_compare(
                            IntPredicate::NE,
                            self.word(source)?,
                            self.integer(0),
                            "copy_sum_present",
                        )
                        .or_llvm_err()?,
                    "copy_sum_tag_read",
                )?;
                let tag = self
                    .builder
                    .build_load(
                        self.context.i32_type(),
                        self.address(source, self.integer(24))?,
                        "copy_tag",
                    )
                    .or_llvm_err()?
                    .into_int_value();
                let cases: List<_> = variants
                    .iter()
                    .map(|(tag, _)| {
                        (
                            self.context.i32_type().const_int(u64::from(*tag), false),
                            self.block("copy_variant"),
                        )
                    })
                    .collect();
                self.builder
                    .build_switch(tag, self.fail, cases.as_slice())
                    .or_llvm_err()?;
                for ((_, block), (_, fields)) in cases.iter().zip(variants) {
                    self.builder.position_at_end(*block);
                    self.record(frame, *owner, fields, 8)?;
                }
                Ok(())
            }
            CopyNode::List { element, .. } => self.list(frame, *element, None, plan),
            CopyNode::Array { .. } if self.packed_children.contains_key(&id) => {
                // A raw primitive child is a leaf. Use the same work, byte
                // budget and rollback journal as its enclosing record.
                let bytes = self.integer(self.packed_children[&id]);
                let source = self.pointer(self.load(frame, 0)?)?;
                self.guard(
                    self.builder.build_is_not_null(source, "copy_child_present").or_llvm_err()?,
                    "copy_child_live",
                )?;
                let target = self.raw(bytes)?;
                self.memcpy(target, source, bytes)?;
                self.store(frame, 32, self.word(target)?)?;
                self.jump(self.finish)
            }
            CopyNode::Array { element, fixed_length, .. } => self.list(frame, *element, *fixed_length, plan),
            CopyNode::Map { owner, .. } => self.container(frame, *owner, true),
            CopyNode::Deque { owner, .. } => self.container(frame, *owner, false),
            CopyNode::Shared {
                owner, contract, ..
            } => self.retained(frame, *owner, contract),
        }
    }
}

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    src: Reg,
    ty: &TypeRef,
) -> Result<()> {
    let module = ctx
        .vbc_module()
        .or_internal("CloneTyped requires declaration metadata")?;
    let plan = match verum_vbc::copy_plan::build(module, ty) {
        Ok(plan) => plan,
        Err(reason) if !ty.is_generic() => return Err(LlvmLoweringError::Internal(reason)),
        Err(reason) => {
            ctx.clear_callable_producers();
            emit_runtime_abort(ctx, &reason, "copy_unresolved")?;
            ctx.set_register(dst.0, ctx.types().i64_type().const_zero().into());
            return Ok(());
        }
    };
    let source = ctx.get_register(src.0)?;
    // Alias nodes preserve the target operation. Keep an identity carrier in
    // its native width instead of passing it through the owned-storage helper's
    // 64-bit slots. The checked plan rejects alias cycles before this walk.
    let mut root = NodeId(0);
    for depth in 0..plan.nodes.len() {
        match &plan.nodes[root.0] {
            CopyNode::Identity => {
                ctx.clear_callable_producers();
                return super::lower_value_identity(ctx, dst, src);
            }
            CopyNode::Callable(signature) => {
                if ctx.callable_producer(src).is_some() {
                    ctx.require_callable_copy(src, signature)?;
                    super::callable_lifecycle::retain(ctx, src)?;
                } else {
                    super::callable_lifecycle::transition(ctx, source, signature, true)?;
                }
                return super::lower_mov(ctx, dst, src);
            }
            CopyNode::Array { fixed_length, packed, .. } => match ctx.array_storage_fact(src) {
                Some(ArrayResultFact::Packed { width, float, count }) => {
                    if fixed_length.is_some_and(|expected| count != expected) || *packed != Some(verum_vbc::array_storage::PackedElement { width, float }) {
                        return Err(LlvmLoweringError::UnprovenArrayStorage(
                            "packed array encoding or extent differs from its declaration".into(),
                        ));
                    }
                    let bytes = count.checked_mul(width as u64)
                        .or_internal("packed array copy extent overflow")?;
                    let limits = ctx.typed_copy_limits;
                    let failure = if limits.max_work <= depth {
                        Some(CopyFailure::WorkLimit)
                    } else if bytes > limits.max_allocation_bytes as u64 {
                        Some(CopyFailure::AllocationLimit)
                    } else { None };
                    if let Some(failure) = failure {
                        emit_runtime_abort(ctx, failure.message(), "packed_copy_limit")?;
                        ctx.set_register(dst.0, ctx.types().ptr_type().const_null().into());
                        return Ok(());
                    }
                    // The selected raw producer is a CBGR allocation. Keep
                    // that ABI so destruction and subsequent indexing agree.
                    let size = ctx.types().i64_type().const_int(bytes, false);
                    let module = ctx.get_module();
                    let allocate = module.get_function("verum_cbgr_allocate")
                        .or_missing_fn("verum_cbgr_allocate")?;
                    let copy = ctx.builder().build_call(allocate, &[size.into()], "packed_copy")
                        .or_llvm_err()?.basic_value_or("packed array allocation")?.into_pointer_value();
                    if bytes != 0 {
                        let input = as_ptr(ctx, source, "packed_copy_source")?;
                        ctx.builder().build_call(RuntimeLowering::new(ctx.llvm_context()).get_or_declare_memcpy(module),
                            &[copy.into(), input.into(), size.into()], "").or_llvm_err()?;
                    }
                    if let Some(proof) = ctx.array_storage.byte_copy
                        && proof.source_pc + 1 == ctx.current_vbc_instr_idx()
                        && proof.output == dst && proof.raw == src
                        && proof.count == count && width == 1 && !float
                    {
                        ctx.record_reference_site(crate::llvm::native_call::ReferenceSiteKind::OwnedByteCopy(proof));
                    }
                    ctx.set_register(dst.0, copy.into());
                    return Ok(());
                }
                Some(ArrayResultFact::List) => break,
                _ if packed.is_some() => return Err(LlvmLoweringError::UnprovenArrayStorage(
                    if fixed_length.is_some() {
                        "fixed-array copy needs its selected storage representation"
                    } else {
                        "runtime-sized array copy needs its selected storage representation"
                    }.into(),
                )),
                _ => break,
            },
            CopyNode::Alias(next) => root = *next,
            _ => break,
        }
    }
    // Text copy reads the source descriptor even when its shared reference
    // arrived as a projected field cell. Keep the original reference intact.
    let source = if matches!(plan.nodes[root.0], CopyNode::Text) {
        ctx.reference_value_view(src.0, source)?
    } else {
        source
    };
    // A structural copy can invoke declared retain code, whose writes are
    // outside the local environment producer proof.
    ctx.clear_callable_producers();
    let mut children = verum_common::Map::new();
    let copy_pc = ctx.current_vbc_instr_idx();
    if let Some(tr) = ctx.array_storage.field_transfers.get(&copy_pc)
    {
        if tr.copy.dst != dst || tr.needs.iter().any(|need| need.parameter != src) {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                "structural array copy operands differ from their selected plan".into(),
            ));
        }
        children = crate::llvm::vbc_lowering::instruction_flow::field_transfer::packed_children(
            module, &plan, tr,
        ).ok_or_else(|| LlvmLoweringError::UnprovenArrayStorage(
            "structural array copy differs from its field declarations".into(),
        ))?;
        ctx.array_storage.emitted_transfers.insert(copy_pc);
    }
    let sealed_fields = &ctx.array_returns().sealed_record_fields;
    if !sealed_fields.is_empty() {
        for node in &plan.nodes {
            if let CopyNode::Record { owner, fields } = node {
                for (field_idx, field_node) in fields.iter().enumerate() {
                    if !children.contains_key(&field_node.0)
                        && let Some(count) = sealed_fields.get(*owner, field_idx as u32)
                        && let Some(CopyNode::Array {
                            element,
                            fixed_length: Some(fixed),
                            packed:
                                Some(verum_vbc::array_storage::PackedElement {
                                    width: 1,
                                    float: false,
                                }),
                        }) = plan.nodes.get(field_node.0)
                        && *fixed == count
                        && matches!(plan.nodes.get(element.0), Some(CopyNode::Identity))
                    {
                        children.insert(field_node.0, count);
                    }
                }
            }
        }
    }
    let site = if matches!(plan.nodes[root.0], CopyNode::List { .. }) {
        CopySite::List { src, dst }
    } else {
        CopySite::Other
    };
    let values = lower_roots(ctx, &[source], &plan, &[NodeId(0)], List::new(), site, children)?;
    let value = ctx.builder().build_int_to_ptr(values[0], ctx.types().ptr_type(),
        "typed_copy_result").or_llvm_err()?;
    ctx.set_register(dst.0, value.into());
    // The fresh header is not an alias of the input. Only certify its
    // payload when every possible branch copies raw words, with no child
    // allocation, retain operation or call to user code.
    let identity = |fields: &[NodeId]| fields.iter().all(|field| {
        matches!(plan.nodes.get(field.0), Some(CopyNode::Identity))
    });
    let owner = match &plan.nodes[root.0] {
        CopyNode::Record { owner, fields } if identity(fields) => Some(*owner),
        CopyNode::Sum { owner, variants } if variants.iter().all(|(_, fields)| identity(fields)) => Some(*owner),
        _ => None,
    };
    if let Some(owner) = owner {
        ctx.record_reference_site(crate::llvm::native_call::ReferenceSiteKind::FlatAggregateCopy {
            source: src.0, register: dst.0, owner,
        });
    }
    // A packed array returned above. The copy machine produced a List
    // here, even if the archive names the generic Array descriptor.
    // Publishing that descriptor as a record selects custom iterator
    // dispatch instead of the length and element cursor of this allocation.
    if matches!(plan.nodes[root.0], CopyNode::Array { .. }) {
        ctx.mark_list_register(dst.0);
        match ty {
            TypeRef::Instantiated { base: TypeId::ARRAY, args } => {
                ctx.set_generic_type_args(dst.0, args.clone());
            }
            TypeRef::Array { element, .. } => {
                ctx.set_generic_type_args(dst.0, vec![(**element).clone()]);
            }
            _ => {}
        }
    } else if matches!(ty, TypeRef::Concrete(_) | TypeRef::Instantiated { .. }) {
        mark_register_from_return_type(ctx, dst.0, ty);
    }
    if matches!(plan.nodes[root.0], CopyNode::Text) { ctx.mark_text_register(dst.0); }
    Ok(())
}

/// The capture telescope uses the same transaction, limits and rollback ledger
/// as a single typed copy. No synthetic tuple allocation is required.
pub(super) fn capture_values<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>,
    sources: &[BasicValueEnum<'ctx>], declarations: &[TypeRef], producers: &super::super::callable_entries::Inputs,
    allocation: PointerValue<'ctx>,
) -> Result<List<BasicValueEnum<'ctx>>> {
    if sources.len() != declarations.len() {
        return Err(LlvmLoweringError::internal("capture telescope arity mismatch"));
    }
    if sources.is_empty() { return Ok(List::new()); }
    let module = ctx.vbc_module().or_internal("capture copy requires declarations")?;
    let plan = verum_vbc::copy_plan::build(module, &TypeRef::Tuple(declarations.to_vec()))
        .map_err(LlvmLoweringError::UnprovenCallableEnvironment)?;
    let Some(CopyNode::Record { fields, .. }) = plan.nodes.first() else {
        return Err(LlvmLoweringError::internal("capture telescope lacks structural fields"));
    };
    let mut callable_roots = List::new();
    for &(register, producer) in producers {
        let index = usize::from(register.0);
        let node = *fields.get(index).or_internal("capture receipt outside its telescope")?;
        let owner = ctx.callable_entries.or_internal("capture has no producer inventory")?
            .borrow().producer(producer).owned_captures.is_some();
        callable_roots.push((node, index, owner));
    }
    let prefix = if ctx.callable_entries.is_some_and(|entries| entries.borrow().registry.is_some()) {
        super::super::callable_registry::PREFIX
    } else { 0 };
    // SAFETY: rollback owns the complete unpublished formation, including
    // the receipt prefix allocated immediately before its public carrier.
    let base = unsafe { ctx.builder().build_in_bounds_gep(ctx.types().i8_type(), allocation,
        &[ctx.types().i64_type().const_int(0u64.wrapping_sub(prefix), true)], "capture_allocation").or_llvm_err()? };
    let size = prefix + RuntimeLowering::OWNED_CLOSURE_PREFIX + 8 * fields.len() as u64;
    let site = CopySite::Captures { allocation: base, bytes: size };
    Ok(lower_roots(ctx, sources, &plan, fields, callable_roots, site, Default::default())?
        .into_iter().map(Into::into).collect())
}

// The caller owns the diagnostic. Keep the checked helper's status, rollback
// and output ABI independent of the VBC site that selected its copy plan.
#[derive(Clone, Copy)]
enum CopySite<'ctx> {
    List {
        src: Reg,
        dst: Reg,
    },
    Captures {
        allocation: PointerValue<'ctx>,
        bytes: u64,
    },
    Other,
}

impl CopySite<'_> {
    fn abort(self, ctx: &FunctionContext<'_, '_>, reason: &str) -> Result<()> {
        // Format constants while constructing the refusal blocks. No site
        // operands or diagnostic instructions are needed on a successful copy.
        if let Self::List { src, dst } = self {
            let message = format!(
                "{reason} in {} at VBC instruction {} (CloneTyped, r{} -> r{}, List)",
                ctx.function_name(),
                ctx.current_vbc_instr_idx(),
                src.0,
                dst.0,
            );
            emit_runtime_abort(ctx, &message, "typed_copy_failure")
        } else {
            emit_runtime_abort(ctx, reason, "typed_copy_failure")
        }
    }
}

fn lower_roots<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>,
    sources: &[BasicValueEnum<'ctx>], plan: &CopyPlan, roots: &[NodeId],
    callable_roots: List<(NodeId, usize, bool)>,
    site: CopySite<'ctx>,
    packed_children: verum_common::Map<usize, u64>,
) -> Result<List<IntValue<'ctx>>> {
    let module = ctx.vbc_module().or_internal("typed copy requires declarations")?;
    let registry = ctx.callable_entries.and_then(|entries| entries.borrow().registry);
    let mut callable_targets = verum_common::Map::new();
    if registry.is_some() {
        for (index, node) in plan.nodes.iter().enumerate() {
            if let CopyNode::Callable(signature) = node {
                callable_targets.insert(NodeId(index), super::compatible_stored_targets(ctx, signature, None)?);
            }
        }
    }
    let counters = if !callable_targets.is_empty() || callable_roots.iter().any(|(_, _, owns)| *owns) || plan
        .nodes
        .iter()
        .any(|node| matches!(node, CopyNode::Shared { .. } | CopyNode::TensorStorage))
    {
        Some(
            ctx.retained_counters
                .as_ref()
                .or_internal("typed copy needs module-owned counters")?
                .get_counted()?,
        )
    } else {
        None
    };
    let context = ctx.llvm_context();
    let llvm_module = ctx.get_module();
    let i64_type = context.i64_type();
    let ptr_type = context.ptr_type(Default::default());
    let single_root = roots.len() == 1;
    let function = llvm_module.add_function(
        "verum_typed_value_copy",
        context.i32_type().fn_type(
            &[
                if single_root { i64_type.into() } else { ptr_type.into() },
                ptr_type.into(),
                i64_type.into(),
                i64_type.into(),
            ],
            false,
        ),
        Some(Linkage::Internal),
    );
    let builder = context.create_builder();
    let entry = context.append_basic_block(function, "entry");
    let top = context.append_basic_block(function, "copy_top");
    let finish = context.append_basic_block(function, "copy_finish");
    let fail = context.append_basic_block(function, "copy_refused");
    builder.position_at_end(entry);
    let stack = builder.build_alloca(i64_type, "copy_stack").or_llvm_err()?;
    let capacity = builder
        .build_alloca(i64_type, "copy_capacity")
        .or_llvm_err()?;
    let depth = builder.build_alloca(i64_type, "copy_depth").or_llvm_err()?;
    let active = builder
        .build_alloca(i64_type, "copy_active")
        .or_llvm_err()?;
    let active_capacity = builder
        .build_alloca(i64_type, "copy_active_capacity")
        .or_llvm_err()?;
    let active_len = builder
        .build_alloca(i64_type, "copy_active_len")
        .or_llvm_err()?;
    let work = builder.build_alloca(i64_type, "copy_work").or_llvm_err()?;
    let bytes = builder.build_alloca(i64_type, "copy_bytes").or_llvm_err()?;
    let failure = builder
        .build_alloca(context.i32_type(), "copy_failure")
        .or_llvm_err()?;
    builder
        .build_store(
            failure,
            context
                .i32_type()
                .const_int(CopyFailure::InvalidStorage as u64, false),
        )
        .or_llvm_err()?;
    let result = builder
        .build_alloca(i64_type.array_type(roots.len() as u32), "copy_results")
        .or_llvm_err()?;
    let journal = builder
        .build_alloca(i64_type, "copy_journal")
        .or_llvm_err()?;
    let journal_capacity = builder
        .build_alloca(i64_type, "copy_journal_capacity")
        .or_llvm_err()?;
    let journal_len = builder
        .build_alloca(i64_type, "copy_journal_len")
        .or_llvm_err()?;
    let max_work = function
        .get_nth_param(2)
        .or_internal("copy work policy")?
        .into_int_value();
    let e = Emitter {
        context,
        module: llvm_module,
        builder,
        function,
        stack,
        capacity,
        depth,
        active,
        active_capacity,
        active_len,
        work,
        bytes,
        top,
        finish,
        fail,
        failure,
        declarations: module,
        journal,
        journal_capacity,
        journal_len,
        max_work,
        counters,
        registry,
        callable_targets,
        callable_roots,
        root_results: result,
        packed_children,
    };
    for cell in [
        stack,
        capacity,
        active,
        active_capacity,
        active_len,
        journal,
        journal_capacity,
        journal_len,
        result,
    ] {
        e.store(cell, 0, e.integer(0))?;
    }
    e.store(depth, 0, e.integer(roots.len() as u64))?;
    e.store(work, 0, max_work)?;
    e.store(
        bytes,
        0,
        function
            .get_nth_param(3)
            .or_internal("copy allocation policy")?
            .into_int_value(),
    )?;
    e.bounded(
        max_work,
        u64::MAX / (FRAME_BYTES.max(JOURNAL_BYTES) * 4),
        "copy_workspace_representable",
    )?;
    e.workspace(stack, capacity, e.integer(roots.len() as u64), FRAME_BYTES, max_work)?;
    let input = function.get_first_param().or_internal("copy source telescope")?;
    for (index, root) in roots.iter().enumerate() {
        e.store(result, index as u64 * 8, e.integer(0))?;
        let frame = e.frame(e.integer((roots.len() - index - 1) as u64))?;
        let source = if single_root { input.into_int_value() }
            else { e.load(input.into_pointer_value(), index as u64 * 8)? };
        e.initialize(frame, source,
            e.address(result, e.integer(index as u64 * 8))?, *root)?;
    }
    e.jump(top)?;
    e.builder.position_at_end(top);
    let index = e
        .builder
        .build_int_sub(e.load(depth, 0)?, e.integer(1), "copy_top_index")
        .or_llvm_err()?;
    let frame = e.frame(index)?;
    let node = e.load(frame, 16)?;
    let phase = e.load(frame, 24)?;
    let enter = e.block("copy_enter");
    let children = e.block("copy_children");
    e.builder
        .build_conditional_branch(e.equal(phase, e.integer(u64::MAX))?, enter, children)
        .or_llvm_err()?;
    e.builder.position_at_end(enter);
    e.charge(work, e.integer(1), "copy_work_available")?;
    let cases: List<_> = plan
        .nodes
        .iter()
        .enumerate()
        .map(|(i, _)| (e.integer(i as u64), e.block("copy_node")))
        .collect();
    e.builder
        .build_switch(node, fail, cases.as_slice())
        .or_llvm_err()?;
    for ((_, block), (index, node)) in cases.iter().zip(plan.nodes.iter().enumerate()) {
        e.builder.position_at_end(*block);
        e.enter(frame, node, index, &plan)?;
    }
    e.builder.position_at_end(children);
    let child = e.block("copy_select_child");
    e.builder
        .build_conditional_branch(e.equal(phase, e.load(frame, 56)?)?, finish, child)
        .or_llvm_err()?;
    e.builder.position_at_end(child);
    let cases: List<_> = plan
        .nodes
        .iter()
        .enumerate()
        .map(|(i, _)| (e.integer(i as u64), e.block("copy_child_node")))
        .collect();
    e.builder
        .build_switch(node, fail, cases.as_slice())
        .or_llvm_err()?;
    for ((_, block), node) in cases.iter().zip(&plan.nodes) {
        e.builder.position_at_end(*block);
        e.children(frame, node)?;
    }
    e.builder.position_at_end(finish);
    e.active_remove(frame)?;
    e.store(e.pointer(e.load(frame, 8)?)?, 0, e.load(frame, 32)?)?;
    e.store(depth, 0, index)?;
    let done = e.block("copy_done");
    e.builder
        .build_conditional_branch(e.equal(index, e.integer(0))?, done, top)
        .or_llvm_err()?;
    e.builder.position_at_end(done);
    e.commit()?;
    // No allocation, user callback, or fallible publication follows retain.
    let output = function
        .get_nth_param(1)
        .or_internal("copy output")?
        .into_pointer_value();
    for index in 0..roots.len() {
        e.store(output, index as u64 * 8, e.load(result, index as u64 * 8)?)?;
    }
    e.workspace_release(active, active_capacity, 8)?;
    e.workspace_release(stack, capacity, FRAME_BYTES)?;
    e.workspace_release(journal, journal_capacity, JOURNAL_BYTES)?;
    e.builder
        .build_return(Some(&context.i32_type().const_zero()))
        .or_llvm_err()?;
    e.builder.position_at_end(fail);
    let rolled_back = e.rollback()?;
    let failure = e
        .builder
        .build_load(context.i32_type(), e.failure, "copy_failure_reason")
        .or_llvm_err()?
        .into_int_value();
    let failure = e
        .builder
        .build_select(
            rolled_back,
            failure,
            context
                .i32_type()
                .const_int(CopyFailure::RollbackFailure as u64, false),
            "copy_final_failure",
        )
        .or_llvm_err()?
        .into_int_value();
    e.workspace_release(active, active_capacity, 8)?;
    e.workspace_release(stack, capacity, FRAME_BYTES)?;
    e.workspace_release(journal, journal_capacity, JOURNAL_BYTES)?;
    e.builder.build_return(Some(&failure)).or_llvm_err()?;
    let input = ctx.builder().build_alloca(i64_type.array_type(roots.len() as u32),
        "typed_copy_sources").or_llvm_err()?;
    let output = ctx.builder().build_alloca(i64_type.array_type(roots.len() as u32),
        "typed_copy_outputs").or_llvm_err()?;
    for (index, value) in sources.iter().enumerate() {
        // SAFETY: each static slot belongs to the exact alloca telescope.
        let slot = unsafe { ctx.builder().build_in_bounds_gep(context.i8_type(), input,
            &[i64_type.const_int(index as u64 * 8, false)], "typed_copy_input_slot").or_llvm_err()? };
        ctx.builder().build_store(slot, native_slot_value(ctx, *value, "typed_copy_input")?).or_llvm_err()?;
    }
    let limits = ctx.typed_copy_limits;
    let source_argument: BasicMetadataValueEnum<'ctx> = if single_root {
        native_slot_value(ctx, sources[0], "typed_copy_source")?.into()
    } else { input.into() };
    let success = ctx
        .builder()
        .build_call(
            function,
            &[
                source_argument,
                output.into(),
                i64_type.const_int(limits.max_work as u64, false).into(),
                i64_type
                    .const_int(limits.max_allocation_bytes as u64, false)
                    .into(),
            ],
            "typed_copy",
        )
        .or_llvm_err()?
        .basic_value_or("typed copy status")?
        .into_int_value();
    let accepted = ctx
        .builder()
        .build_int_compare(
            IntPredicate::EQ,
            success,
            context.i32_type().const_zero(),
            "typed_copy_succeeded",
        )
        .or_llvm_err()?;
    let done = context.append_basic_block(ctx.function(), "typed_copy_published");
    let refused = context.append_basic_block(ctx.function(), "typed_copy_refused");
    ctx.builder()
        .build_conditional_branch(accepted, done, refused)
        .or_llvm_err()?;
    ctx.builder().position_at_end(refused);
    if let CopySite::Captures { allocation, bytes } = site {
        // The transaction already rolled back its captures. No other owner
        // can see this closure until its environment is fully initialized.
        super::super::object_storage::release_os(context, ctx.builder(), llvm_module, allocation, bytes)?;
    }
    let unknown = context.append_basic_block(ctx.function(), "typed_copy_unknown_failure");
    let cases: List<_> = CopyFailure::ALL
        .iter()
        .map(|reason| {
            (
                context.i32_type().const_int(*reason as u64, false),
                context.append_basic_block(ctx.function(), "typed_copy_failure"),
            )
        })
        .collect();
    ctx.builder()
        .build_switch(success, unknown, &cases)
        .or_llvm_err()?;
    for ((_, block), reason) in cases.iter().zip(CopyFailure::ALL) {
        ctx.builder().position_at_end(*block);
        site.abort(ctx, reason.message())?;
        ctx.builder().build_unreachable().or_llvm_err()?;
    }
    ctx.builder().position_at_end(unknown);
    site.abort(ctx, "typed copy returned an invalid failure code")?;
    ctx.builder().build_unreachable().or_llvm_err()?;
    ctx.builder().position_at_end(done);
    let mut outputs = List::with_capacity(roots.len());
    for index in 0..roots.len() {
        // SAFETY: a successful transaction initialized this exact output slot.
        let slot = unsafe { ctx.builder().build_in_bounds_gep(context.i8_type(), output,
            &[i64_type.const_int(index as u64 * 8, false)], "typed_copy_output_slot").or_llvm_err()? };
        outputs.push(ctx.builder().build_load(i64_type, slot, "typed_copy_result_word")
            .or_llvm_err()?.into_int_value());
    }
    Ok(outputs)
}
