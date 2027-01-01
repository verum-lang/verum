//! CFG last-use and escape-driven typed copy and move elision (T6964).
//!
//! Runs once per finalized function on its structured `Vec<Instruction>` right
//! before both VBC wire encoding (`RelocationLayout::append`) and AOT LLVM
//! lowering (`descriptor.instructions`), guaranteeing single-source parity.
//!
//! # Soundness Model (No Narrow Shape Matchers)
//!
//! Every rewrite is justified by general, bounded CFG dataflow facts:
//! 1. **Complete CFG** covering normal branches, `Switch`, `Guard`, `CtxProvide`,
//!    `ProvideContextMethods`, and active `TryBegin..TryEnd` unwind edges.
//! 2. **Exhaustive register def/use classification** across all `Instruction`
//!    variants (no wildcard `_ =>` arm; unknown `*Extended` envelopes assume all
//!    registers may be read and address-taken).
//! 3. **Backward value liveness (`live_in`/`live_out`)** treating `DropTyped` as
//!    a retirement barrier rather than a value read, plus **backward mandatory
//!    destruction (`must_drop`)** proving that `src` holds an independently owned
//!    value dropped on every normal and exceptional exit path.
//! 4. **Escape & borrow tracking**: rejects any register with mutable/unsafe
//!    borrows or escaping immutable borrows; permits elision after strictly local
//!    non-escaping immutable borrows (`Ref -> ChkRef -> Deref`) that are dead at
//!    the copy site, while keeping `DropTyped` intact to bump CBGR generation.
//! 5. **Reaching-def literal guard**: prevents moving a `LoadK(String)` RODATA
//!    literal into a potentially mutating consumer in AOT.
//! 6. **Declaration-contract check** (`copy_plan` + `drop_plan`): excludes
//!    generic types, `Callable`, `Shared`/`TensorStorage`, user `Drop` glue, and
//!    packed byte arrays expected by AOT `array_storage` passes.
//! 7. **Unwind-leak guard**: elides `CloneTyped` into `Mov + LoadUnit` only when
//!    no may-throw instruction intervenes before the consuming transfer.

use crate::bytecode::map_control_offsets;
use crate::copy_plan::{self, CopyNode, CopyPlan};
use crate::drop_plan::{self, DropPlan};
use crate::encoding;
use crate::instruction::{
    BinaryIntOp, Instruction, MemSubOpcode, Reg, RegRange, TextSubOpcode,
};
use crate::module::{FunctionDescriptor, VbcModule};
use crate::types::{TypeId, TypeRef};
use crate::value_use::{ValueUsePlan, ValueUseReceipt};
use verum_common::value_use::{DuplicationOperation, ValueUseOperation as Op};
use verum_common::well_known_types::WellKnownType;
use verum_common::List;

use super::context::ConstantEntry;

const MAX_REGS: usize = 512;
const MAX_INSNS: usize = 8192;
const WORDS: usize = MAX_REGS / 64;

/// Summary counters tracked inside a single function rewrite pass.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
struct CopyElisionStats {
    copies_elided: usize,
    moves_coalesced: usize,
}

/// Remap record returned when a function body was rewritten so `codegen/mod.rs`
/// can update `ValueUsePlan` receipts deterministically.
pub(super) struct RewriteMap {
    old_to_new: Vec<usize>,
    elided_copies: Vec<usize>,
}

impl RewriteMap {
    /// Update `ValueUsePlan` instructions after rewriting a function body.
    /// Returns `None` (invalidating the plan cleanly) if any receipt no longer
    /// matches its rewritten instruction.
    pub(super) fn remap_value_uses(
        &self,
        plan: &mut ValueUsePlan,
        descriptor: &FunctionDescriptor,
        new_body: &[Instruction],
    ) -> Option<()> {
        for receipt in &mut plan.uses {
            let old_pc = receipt.instruction as usize;
            let new_pc = *self.old_to_new.get(old_pc)?;
            receipt.instruction = u32::try_from(new_pc).ok()?;
            if self.elided_copies.binary_search(&old_pc).is_ok()
                && receipt.event.operation == Op::Copy(DuplicationOperation::ValueCopy)
            {
                receipt.event.operation = Op::Unknown;
            }
            // Verify receipt still matches rewritten body; otherwise drop plan cleanly.
            if !receipt_matches_rewritten(receipt, new_body.get(new_pc)?) {
                return None;
            }
        }
        plan.signature_hash = ValueUsePlan::signature_hash(descriptor, &plan.uses)?;
        Some(())
    }
}

fn receipt_matches_rewritten(receipt: &ValueUseReceipt, instr: &Instruction) -> bool {
    use verum_common::value_use::ValueUseSite as Site;
    let site_ok = match (receipt.event.site, instr) {
        (Site::Local, Instruction::Mov { src, .. } | Instruction::Clone { src, .. }) => {
            *src == receipt.operand
        }
        (Site::Local, Instruction::CloneTyped { src, type_ref, .. }) => {
            *src == receipt.operand && receipt.declaration_type.as_ref() == Some(type_ref)
        }
        (Site::Argument(index), Instruction::Call { args, .. } | Instruction::CallG { args, .. }) => {
            receipt.event.destination.is_none()
                && index < u16::from(args.count)
                && args.start.0.checked_add(index) == Some(receipt.operand.0)
        }
        (Site::Return, Instruction::Ret { value }) => {
            receipt.event.destination.is_none() && *value == receipt.operand
        }
        _ => false,
    };
    site_ok
        && match receipt.event.operation {
            Op::Unknown | Op::Borrow => true,
            Op::Copy(DuplicationOperation::ValueCopy) => {
                matches!(instr, Instruction::Clone { .. } | Instruction::CloneTyped { .. })
            }
            Op::Copy(DuplicationOperation::Carrier) | Op::Transfer => false,
        }
}

/// Compact fixed-size bitset for up to `MAX_REGS` registers.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct RegBits([u64; WORDS]);

impl RegBits {
    #[inline]
    fn empty() -> Self {
        Self([0; WORDS])
    }

    #[inline]
    fn full(reg_count: usize) -> Self {
        let mut bits = Self::empty();
        for r in 0..reg_count.min(MAX_REGS) {
            bits.insert_raw(r);
        }
        bits
    }

    #[inline]
    fn insert(&mut self, r: Reg) {
        let idx = r.0 as usize;
        if idx < MAX_REGS {
            self.0[idx / 64] |= 1u64 << (idx % 64);
        }
    }

    #[inline]
    fn insert_raw(&mut self, idx: usize) {
        if idx < MAX_REGS {
            self.0[idx / 64] |= 1u64 << (idx % 64);
        }
    }

    #[inline]
    fn insert_range(&mut self, range: RegRange) {
        for r in range.iter() {
            self.insert(r);
        }
    }

    #[inline]
    fn remove(&mut self, r: Reg) {
        let idx = r.0 as usize;
        if idx < MAX_REGS {
            self.0[idx / 64] &= !(1u64 << (idx % 64));
        }
    }

    #[inline]
    fn contains(&self, r: Reg) -> bool {
        let idx = r.0 as usize;
        idx < MAX_REGS && (self.0[idx / 64] & (1u64 << (idx % 64))) != 0
    }

    #[inline]
    fn union_with(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for i in 0..WORDS {
            let next = self.0[i] | other.0[i];
            if next != self.0[i] {
                self.0[i] = next;
                changed = true;
            }
        }
        changed
    }

    #[inline]
    fn subtract(&mut self, other: &Self) {
        for i in 0..WORDS {
            self.0[i] &= !other.0[i];
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }
}

/// Per-instruction operand and side-effect facts.
struct InstrFacts {
    uses: RegBits,
    defs: RegBits,
    /// Immutable borrow creation `dst = &src` (tracked for local non-escaping check).
    imm_borrow: Option<(Reg, Reg)>,
    /// Any mutable, unsafe, or opaque address-taking on these registers.
    hard_addr_taken: RegBits,
    /// True if the instruction can raise a catchable VBC exception / unwind.
    may_throw: bool,
    /// True if the instruction is a consuming transfer boundary for its read operands.
    is_consumer: bool,
    /// True if this instruction writes a fresh owned (non-RODATA-literal) value to its def.
    produces_owned_fresh: bool,
    /// True if this instruction loads a `Constant::String` literal into its def.
    loads_string_literal: bool,
    /// True if this instruction is a `DropTyped { src, .. }`.
    is_drop_typed: bool,
}

impl InstrFacts {
    fn new() -> Self {
        Self {
            uses: RegBits::empty(),
            defs: RegBits::empty(),
            imm_borrow: None,
            hard_addr_taken: RegBits::empty(),
            may_throw: true,
            is_consumer: false,
            produces_owned_fresh: false,
            loads_string_literal: false,
            is_drop_typed: false,
        }
    }
}

/// Entry point wired from `VbcCodegen::finalize_module` (strictly outside `emit_array_repeat`).
pub(super) fn elide_copies_and_moves(
    module: &mut VbcModule,
    func_index: usize,
    constants: &[ConstantEntry],
    existing_value_uses: Option<&ValueUsePlan>,
) -> Option<RewriteMap> {
    let reg_count = module.functions[func_index].register_count as usize;
    let body_len = module.functions[func_index]
        .instructions
        .as_ref()
        .map_or(0, Vec::len);
    if body_len == 0 || body_len > MAX_INSNS || reg_count == 0 || reg_count > MAX_REGS {
        return None;
    }

    // Fast pre-scan: skip functions with no CloneTyped and no Mov, or unsupported control ops.
    let mut has_candidate = false;
    {
        let body = module.functions[func_index].instructions.as_deref()?;
        for instr in body {
            match instr {
                Instruction::CloneTyped { .. } | Instruction::Mov { .. } => has_candidate = true,
                Instruction::Yield { .. }
                | Instruction::Await { .. }
                | Instruction::AsyncYield
                | Instruction::TailCall { .. }
                | Instruction::Select { .. }
                | Instruction::GradBegin { .. }
                | Instruction::GradEnd { .. }
                | Instruction::GradCheckpoint { .. }
                | Instruction::GradAccumulate { .. }
                | Instruction::GradStop { .. }
                | Instruction::Raw { .. } => return None,
                _ => {}
            }
        }
    }
    if !has_candidate {
        return None;
    }

    let body = module.functions[func_index].instructions.as_deref()?;

    // Collect instruction indices pinned by ValueUsePlan receipts so coalescing
    // never deletes a receipt-bearing instruction.
    let mut receipt_pcs = vec![false; body_len];
    if let Some(plan) = existing_value_uses {
        for r in &plan.uses {
            let pc = r.instruction as usize;
            if pc < body_len {
                receipt_pcs[pc] = true;
            }
        }
    }

    // Stage 1: Classify every instruction exhaustively.
    let mut facts = Vec::with_capacity(body_len);
    for instr in body {
        facts.push(classify_instruction(instr, reg_count, constants));
    }

    // Stage 2: Build complete CFG (normal + active TryBegin unwind edges).
    let cfg = build_cfg(body, &facts)?;

    // Stage 3: Compute backward liveness (value uses only; DropTyped is def/retirement).
    let (_live_in, live_out) = compute_liveness(body_len, &facts, &cfg)?;

    // Stage 4: Compute borrow/escape facts and RODATA literal reaching defs.
    let mut ever_addr_taken = RegBits::empty();
    let mut escaped_borrow = RegBits::empty();
    // A Mov copy can outlive the original reference register. Keep the union
    // per owner, allocated only on the first local borrow (at most 32 KiB).
    let mut local_imm_borrows = List::<RegBits>::new();
    for (pc, f) in facts.iter().enumerate() {
        ever_addr_taken.union_with(&f.hard_addr_taken);
        escaped_borrow.union_with(&f.hard_addr_taken);
        if let Some((ref_reg, referent)) = f.imm_borrow {
            ever_addr_taken.insert(referent);
            if let Some(aliases) = local_ref_aliases(body, &facts, &cfg, pc, ref_reg, reg_count) {
                if local_imm_borrows.is_empty() {
                    local_imm_borrows.resize(reg_count, RegBits::empty());
                }
                local_imm_borrows
                    .get_mut(usize::from(referent.0))?
                    .union_with(&aliases);
            } else {
                escaped_borrow.insert(referent);
            }
        }
    }

    let param_count = module.functions[func_index].params.len();
    let may_be_literal = compute_may_be_literal(body, &facts, &cfg, param_count)?;

    // Stage 5: Decide CloneTyped -> Mov + LoadUnit elisions.
    #[derive(Clone, Copy)]
    enum Action {
        Keep,
        /// Replace `CloneTyped { dst, src }` (at `pc`) + `Mov { dst: arg, src: dst }` (at `pc+1`)
        /// in-place with `Mov { dst: arg, src }; LoadUnit { dst: src }`.
        FoldCloneMov { arg: Reg, src: Reg },
        /// Replace `CloneTyped { dst, src }` at `pc` with `Mov { dst, src }; LoadUnit { dst: src }`.
        ElideClone { dst: Reg, src: Reg },
        /// Skip instruction because it was folded into the preceding instruction.
        FoldedSecond,
        /// Rewrite producer at `pc` to write directly into `new_dst` and drop `Mov` at `pc+1`.
        CoalesceProducer { new_dst: Reg },
    }

    let mut actions = vec![Action::Keep; body_len];
    let mut elided_copies = Vec::new();
    let mut stats = CopyElisionStats::default();

    for pc in 0..body_len {
        let Instruction::CloneTyped { dst, src, type_ref } = &body[pc] else {
            continue;
        };
        if dst == src || dst.0 as usize >= reg_count || src.0 as usize >= reg_count {
            continue;
        }
        // 1. Value must be strictly dead after `pc` on ALL paths (branches, loops, unwinds).
        if live_out[pc].contains(*src) {
            continue;
        }
        // 2. Borrow/escape safety: no mutable/escaping borrow, and no live local immutable ref.
        if escaped_borrow.contains(*src) {
            continue;
        }
        if local_imm_borrows
            .get(usize::from(src.0))
            .is_some_and(|aliases| !bits_intersect(aliases, &live_out[pc]).is_empty())
        {
            continue;
        }
        // 3. Type contract: concrete, heap-owning, no Callable/Shared/Tensor/user-Drop/packed-array.
        let Some(kind) = classify_elidable_type(module, type_ref) else {
            continue;
        };
        // 4. AOT RODATA literal guard for Text: never move from LoadK(String) or param.
        if kind == ElidableKind::MayContainText && may_be_literal[pc].contains(*src) {
            continue;
        }
        // 5. Mandatory ownership proof: every path from `pc+1` to exit (normal + unwind)
        //    must retire `src` with a matching `DropTyped { src, type_ref }` before any
        //    overwrite of `src` or function exit.
        if !must_drop_on_all_paths(body, &facts, &cfg, pc, *src, type_ref) {
            continue;
        }
        // 6. Unwind-leak safety: verify `dst` reaches its consuming transfer along
        //    straight-line non-throwing instructions without touching `src`.
        if !consumer_is_unwind_safe(body, &facts, &cfg, pc, *dst, *src) {
            continue;
        }

        // Check if `pc + 1` is an immediate staging `Mov { dst: arg, src: *dst }` that can be
        // folded 2-for-2 into `(Mov { dst: arg, src }, LoadUnit { dst: src })`.
        if pc + 1 < body_len
            && !cfg.is_jump_target[pc + 1]
            && !receipt_pcs[pc + 1]
            && !live_out[pc + 1].contains(*dst)
            && !ever_addr_taken.contains(*dst)
            && !has_any_drop(body, *dst)
            && let Instruction::Mov {
                dst: arg,
                src: mov_src,
            } = body[pc + 1]
            && mov_src == *dst
            && arg != *src
            && !ever_addr_taken.contains(arg)
        {
            actions[pc] = Action::FoldCloneMov { arg, src: *src };
            actions[pc + 1] = Action::FoldedSecond;
            elided_copies.push(pc);
            stats.copies_elided += 1;
            stats.moves_coalesced += 1;
            continue;
        }

        // Never insert LoadUnit if pc+1 is bound tightly to pc (CloneTyped never binds,
        // so inserting LoadUnit after Mov is always structurally valid).
        actions[pc] = Action::ElideClone {
            dst: *dst,
            src: *src,
        };
        elided_copies.push(pc);
        stats.copies_elided += 1;
    }

    // Stage 6: Dead-temp `Mov` coalescing for remaining straight-line producers.
    for pc in 0..body_len.saturating_sub(1) {
        if !matches!(actions[pc], Action::Keep) || !matches!(actions[pc + 1], Action::Keep) {
            continue;
        }
        if cfg.is_jump_target[pc + 1]
            || cfg.in_unwind_handler[pc]
            || cfg.in_unwind_handler[pc + 1]
            || receipt_pcs[pc + 1]
        {
            continue;
        }
        let Instruction::Mov {
            dst: r_final,
            src: r_tmp,
        } = body[pc + 1]
        else {
            continue;
        };
        if r_tmp == r_final {
            continue;
        }
        let Some(prod_dst) = single_coalesceable_dst(&body[pc]) else {
            continue;
        };
        if prod_dst != r_tmp {
            continue;
        }
        if live_out[pc + 1].contains(r_tmp)
            || ever_addr_taken.contains(r_tmp)
            || ever_addr_taken.contains(r_final)
            || has_any_drop(body, r_tmp)
            || has_any_drop(body, r_final)
            || facts[pc].uses.contains(r_final)
        {
            continue;
        }
        // Preserve AOT `list_loans` / `field_transfer` / `byte_copies` patterns:
        // do not coalesce `GetF/GetE -> CloneTyped(List/Array) -> Mov`.
        if matches!(&body[pc], Instruction::CloneTyped { type_ref, .. } if is_list_or_array_type(module, type_ref))
        {
            continue;
        }
        // Preserve `ValueUseReceipt` on `pc` if `CloneTyped` has a receipt referencing `src`
        // (changing `dst` on `CloneTyped` keeps `src` & `type_ref` identical, so receipt still matches!).
        actions[pc] = Action::CoalesceProducer { new_dst: r_final };
        actions[pc + 1] = Action::FoldedSecond;
        stats.moves_coalesced += 1;
    }

    if stats.copies_elided == 0 && stats.moves_coalesced == 0 {
        return None;
    }

    // Stage 7: Materialize rewritten body and compute exact `old_to_new` map.
    let mut old_to_new = Vec::with_capacity(body_len + 1);
    let mut new_body = Vec::with_capacity(body_len + stats.copies_elided);
    for pc in 0..body_len {
        old_to_new.push(new_body.len());
        match actions[pc] {
            Action::Keep => new_body.push(body[pc].clone()),
            Action::FoldCloneMov { arg, src } => {
                new_body.push(Instruction::Mov { dst: arg, src });
                new_body.push(Instruction::LoadUnit { dst: src });
            }
            Action::ElideClone { dst, src } => {
                new_body.push(Instruction::Mov { dst, src });
                new_body.push(Instruction::LoadUnit { dst: src });
            }
            Action::FoldedSecond => {
                // Folded into previous instruction; never a jump target.
            }
            Action::CoalesceProducer { new_dst } => {
                let mut rewritten = body[pc].clone();
                set_single_coalesceable_dst(&mut rewritten, new_dst);
                new_body.push(rewritten);
            }
        }
    }
    old_to_new.push(new_body.len());

    if new_body.len() > i32::MAX as usize {
        return None;
    }

    // Remap all relative control offsets using exact `old_to_new` mapping.
    let mut legal = true;
    for old_pc in 0..body_len {
        if matches!(actions[old_pc], Action::FoldedSecond) {
            continue;
        }
        let new_pc = old_to_new[old_pc];
        map_control_offsets(&mut new_body[new_pc], |old_off| {
            let Some(old_target) = old_pc
                .checked_add_signed(old_off as isize)
                .filter(|&t| t <= body_len)
            else {
                legal = false;
                return old_off;
            };
            // Never allow any control edge to land on a folded second instruction.
            if old_target < body_len && matches!(actions[old_target], Action::FoldedSecond) {
                legal = false;
                return old_off;
            }
            let new_target = old_to_new[old_target];
            new_target as i32 - new_pc as i32
        });
        if !legal {
            return None;
        }
    }

    // Remap debug variable PC scopes.
    let descriptor = &mut module.functions[func_index];
    let mut debug = descriptor.debug_variables.clone();
    for slot in &mut debug {
        let start = (slot.scope_start as usize).min(body_len);
        let end = (slot.scope_end as usize).min(body_len);
        slot.scope_start = u32::try_from(old_to_new[start]).ok()?;
        slot.scope_end = u32::try_from(old_to_new[end]).ok()?;
    }
    descriptor.debug_variables = debug;
    descriptor.instructions = Some(new_body);

    elided_copies.sort_unstable();
    Some(RewriteMap {
        old_to_new,
        elided_copies,
    })
}

// ============================================================================
// CFG & Dataflow Analyses (Bounded Iterative Worklists, Zero Host Recursion)
// ============================================================================

struct Cfg {
    succs: Vec<Vec<usize>>,
    preds: Vec<Vec<usize>>,
    is_jump_target: Vec<bool>,
    in_unwind_handler: Vec<bool>,
}

fn push_branch_target(
    pc: usize,
    off: i32,
    n: usize,
    is_jump_target: &mut [bool],
    edges: &mut Vec<usize>,
) -> Option<()> {
    let t = pc.checked_add_signed(off as isize)?;
    if t > n {
        return None;
    }
    if t < n {
        is_jump_target[t] = true;
        edges.push(t);
    }
    Some(())
}

fn build_cfg(body: &[Instruction], facts: &[InstrFacts]) -> Option<Cfg> {
    let n = body.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut is_jump_target = vec![false; n];
    let mut try_handler_targets = vec![false; n];

    // Step 1: Collect normal/control edges and identify TryBegin handler targets.
    for (pc, instr) in body.iter().enumerate() {
        let edges = &mut succs[pc];
        match instr {
            Instruction::Jmp { offset } => {
                push_branch_target(pc, *offset, n, &mut is_jump_target, edges)?;
            }
            Instruction::JmpIf { offset, .. }
            | Instruction::JmpNot { offset, .. }
            | Instruction::JmpCmp { offset, .. } => {
                if pc + 1 < n {
                    edges.push(pc + 1);
                }
                push_branch_target(pc, *offset, n, &mut is_jump_target, edges)?;
            }
            Instruction::Switch {
                default_offset,
                cases,
                ..
            } => {
                push_branch_target(pc, *default_offset, n, &mut is_jump_target, edges)?;
                for &(_, off) in cases {
                    push_branch_target(pc, off, n, &mut is_jump_target, edges)?;
                }
            }
            Instruction::TryBegin { handler_offset } => {
                if pc + 1 < n {
                    edges.push(pc + 1);
                }
                let h = pc.checked_add_signed(*handler_offset as isize)?;
                if h >= n {
                    return None;
                }
                is_jump_target[h] = true;
                try_handler_targets[h] = true;
                edges.push(h);
            }
            Instruction::Guard { deopt_offset, .. } => {
                if pc + 1 < n {
                    edges.push(pc + 1);
                }
                push_branch_target(pc, *deopt_offset, n, &mut is_jump_target, edges)?;
            }
            Instruction::CtxProvide { body_offset, .. }
            | Instruction::ProvideContextMethods { body_offset, .. } => {
                if pc + 1 < n {
                    edges.push(pc + 1);
                }
                push_branch_target(pc, *body_offset, n, &mut is_jump_target, edges)?;
            }
            Instruction::Ret { .. }
            | Instruction::RetV
            | Instruction::Throw { .. }
            | Instruction::Panic { .. }
            | Instruction::PanicValue { .. }
            | Instruction::PanicAt { .. }
            | Instruction::Trap
            | Instruction::Unreachable
            | Instruction::RethrowException => {}
            _ => {
                if pc + 1 < n {
                    edges.push(pc + 1);
                }
            }
        }
    }

    // Step 2: Forward worklist to compute exact active `TryBegin` handler stack at every PC.
    let mut stacks: Vec<Option<Vec<usize>>> = vec![None; n];
    let mut worklist = Vec::with_capacity(n);
    stacks[0] = Some(Vec::new());
    worklist.push(0usize);

    let mut steps = 0usize;
    let step_limit = n.saturating_mul(16).max(64);
    while let Some(pc) = worklist.pop() {
        steps += 1;
        if steps > step_limit {
            return None;
        }
        let cur_stack = stacks[pc].as_ref().cloned().unwrap_or_default();
        match &body[pc] {
            Instruction::TryBegin { handler_offset } => {
                let h = pc.checked_add_signed(*handler_offset as isize)?;
                if h >= n {
                    return None;
                }
                // Fallthrough enters try body with `h` pushed on top of handler stack.
                if pc + 1 < n {
                    let mut pushed = cur_stack.clone();
                    pushed.push(h);
                    if !merge_handler_stack(&mut stacks[pc + 1], pushed, &mut worklist, pc + 1) {
                        return None;
                    }
                }
                // Handler runs with the outer handler stack (before this TryBegin).
                if !merge_handler_stack(&mut stacks[h], cur_stack, &mut worklist, h) {
                    return None;
                }
            }
            Instruction::TryEnd => {
                let mut popped = cur_stack;
                popped.pop();
                if pc + 1 < n
                    && !merge_handler_stack(&mut stacks[pc + 1], popped, &mut worklist, pc + 1)
                {
                    return None;
                }
            }
            _ => {
                for &s in &succs[pc] {
                    if !merge_handler_stack(&mut stacks[s], cur_stack.clone(), &mut worklist, s) {
                        return None;
                    }
                }
                // May-throw instruction can jump directly to top active handler.
                if facts[pc].may_throw
                    && let Some(&h) = cur_stack.last()
                {
                    let mut outer = cur_stack.clone();
                    outer.pop();
                    if !merge_handler_stack(&mut stacks[h], outer, &mut worklist, h) {
                        return None;
                    }
                }
            }
        }
    }

    // Step 3: Attach exceptional edges from every may-throw PC to its active handler.
    for pc in 0..n {
        if let Some(stack) = &stacks[pc]
            && let Some(&h) = stack.last()
            && facts[pc].may_throw
            && !succs[pc].contains(&h)
        {
            succs[pc].push(h);
        }
    }

    // Mark instructions inside TryBegin unwind handler prefixes (DropTyped* .. RethrowException).
    let mut in_unwind_handler = vec![false; n];
    for h in 0..n {
        if !try_handler_targets[h] {
            continue;
        }
        let mut cursor = h;
        while cursor < n {
            in_unwind_handler[cursor] = true;
            if matches!(body[cursor], Instruction::RethrowException) {
                break;
            }
            if !matches!(
                body[cursor],
                Instruction::DropTyped { .. }
                    | Instruction::NurseryAwaitAll { .. }
                    | Instruction::NurseryExit { .. }
            ) {
                break;
            }
            cursor += 1;
        }
    }

    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, edges) in succs.iter().enumerate() {
        for &v in edges {
            preds[v].push(u);
        }
    }

    Some(Cfg {
        succs,
        preds,
        is_jump_target,
        in_unwind_handler,
    })
}

fn merge_handler_stack(
    slot: &mut Option<Vec<usize>>,
    incoming: Vec<usize>,
    worklist: &mut Vec<usize>,
    target: usize,
) -> bool {
    match slot {
        None => {
            *slot = Some(incoming);
            worklist.push(target);
            true
        }
        Some(existing) => *existing == incoming,
    }
}

fn compute_liveness(
    n: usize,
    facts: &[InstrFacts],
    cfg: &Cfg,
) -> Option<(Vec<RegBits>, Vec<RegBits>)> {
    let mut live_in = vec![RegBits::empty(); n];
    let mut live_out = vec![RegBits::empty(); n];
    let mut in_queue = vec![true; n];
    let mut queue: Vec<usize> = (0..n).collect();

    let mut iters = 0usize;
    let limit = n.saturating_mul(32).max(128);
    while let Some(pc) = queue.pop() {
        in_queue[pc] = false;
        iters += 1;
        if iters > limit {
            return None;
        }
        let mut out = RegBits::empty();
        for &s in &cfg.succs[pc] {
            out.union_with(&live_in[s]);
        }
        let mut next_in = out;
        next_in.subtract(&facts[pc].defs);
        next_in.union_with(&facts[pc].uses);

        live_out[pc] = out;
        if next_in != live_in[pc] {
            live_in[pc] = next_in;
            for &p in &cfg.preds[pc] {
                if !in_queue[p] {
                    in_queue[p] = true;
                    queue.push(p);
                }
            }
        }
    }
    Some((live_in, live_out))
}

fn compute_may_be_literal(
    body: &[Instruction],
    facts: &[InstrFacts],
    cfg: &Cfg,
    param_count: usize,
) -> Option<Vec<RegBits>> {
    let n = body.len();
    let mut state_in = vec![RegBits::empty(); n];
    // Incoming parameters are conservatively treated as potentially holding a literal.
    for p in 0..param_count.min(MAX_REGS) {
        state_in[0].insert_raw(p);
    }
    // A reachable predecessor can contribute the empty set. Its successor
    // can still introduce a literal, so distinguish first visits from joins.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Visit {
        Unseen,
        Queued,
        Processed,
    }
    let mut visit = vec![Visit::Unseen; n];
    let mut queue = Vec::with_capacity(n);
    visit[0] = Visit::Queued;
    queue.push(0);

    let mut iters = 0usize;
    let limit = n.saturating_mul(32).max(128);
    while let Some(pc) = queue.pop() {
        visit[pc] = Visit::Processed;
        iters += 1;
        if iters > limit {
            return None;
        }
        let mut out = state_in[pc];
        if let Instruction::Mov { dst, src } = body[pc] {
            if out.contains(src) {
                out.insert(dst);
            } else {
                out.remove(dst);
            }
        } else if facts[pc].loads_string_literal {
            out.union_with(&facts[pc].defs);
        } else if facts[pc].produces_owned_fresh {
            out.subtract(&facts[pc].defs);
        } else {
            // Any unknown/other definition conservatively marks its dst as may_be_literal.
            out.union_with(&facts[pc].defs);
        }

        for &s in &cfg.succs[pc] {
            let changed = state_in[s].union_with(&out);
            if visit[s] == Visit::Unseen || (changed && visit[s] == Visit::Processed) {
                visit[s] = Visit::Queued;
                queue.push(s);
            }
        }
    }
    Some(state_in)
}

#[cfg(test)]
#[path = "../../tests/codegen/trim_literal_flow.rs"]
mod trim_literal_flow;

/// Return the reference and all reachable Mov copies only if every use
/// is local and read-only. Liveness at each clone decides when they expire.
fn local_ref_aliases(
    body: &[Instruction],
    facts: &[InstrFacts],
    cfg: &Cfg,
    def_pc: usize,
    ref_reg: Reg,
    reg_count: usize,
) -> Option<RegBits> {
    if usize::from(ref_reg.0) >= reg_count {
        return None;
    }
    let n = body.len();
    let mut tracked = RegBits::empty();
    tracked.insert(ref_reg);

    // Bounded forward reachability from `def_pc + 1` until `tracked` registers are all overwritten.
    let mut visited = vec![false; n];
    let mut stack = Vec::new();
    for &s in &cfg.succs[def_pc] {
        stack.push(s);
    }

    while let Some(pc) = stack.pop() {
        if visited[pc] {
            continue;
        }
        visited[pc] = true;
        let uses_tracked = !bits_intersect(&facts[pc].uses, &tracked).is_empty();
        if uses_tracked {
            match &body[pc] {
                Instruction::ChkRef { .. }
                | Instruction::Deref { .. }
                | Instruction::DropRef { .. } => {}
                Instruction::TextExtended { sub_op, .. }
                    if is_readonly_text_sub_op(*sub_op) => {}
                Instruction::Mov { dst, src } if tracked.contains(*src) => {
                    // Every restart must add a representable register to tracked.
                    if usize::from(dst.0) >= reg_count {
                        return None;
                    }
                    if !tracked.contains(*dst) {
                        tracked.insert(*dst);
                        visited.fill(false);
                        stack.clear();
                        for &s in &cfg.succs[def_pc] {
                            stack.push(s);
                        }
                        continue;
                    }
                }
                _ => return None,
            }
        }
        if facts[pc].is_drop_typed
            && let Instruction::DropTyped { src, type_ref } = &body[pc]
            && tracked.contains(*src)
            && !matches!(type_ref, TypeRef::Reference { .. })
        {
            return None;
        }
        // If this instruction redefines `ref_reg` (and no other tracked aliases exist), stop along this edge.
        if tracked == single_bit(ref_reg) && facts[pc].defs.contains(ref_reg) {
            continue;
        }
        for &s in &cfg.succs[pc] {
            if !visited[s] {
                stack.push(s);
            }
        }
    }
    Some(tracked)
}

#[inline]
fn single_bit(r: Reg) -> RegBits {
    let mut b = RegBits::empty();
    b.insert(r);
    b
}

#[inline]
fn bits_intersect(a: &RegBits, b: &RegBits) -> RegBits {
    let mut out = RegBits::empty();
    for i in 0..WORDS {
        out.0[i] = a.0[i] & b.0[i];
    }
    out
}

/// Proves that EVERY path from `pc + 1` (and exceptional edge of `pc` if any) to any
/// function exit reaches a matching `DropTyped { src, type_ref }` BEFORE any write to
/// `src` and BEFORE returning/exiting the function.
fn must_drop_on_all_paths(
    body: &[Instruction],
    facts: &[InstrFacts],
    cfg: &Cfg,
    clone_pc: usize,
    src: Reg,
    expected_ty: &TypeRef,
) -> bool {
    let n = body.len();
    // Bounded DFS over CFG starting from `clone_pc + 1` (the normal continuation of CloneTyped).
    if clone_pc + 1 >= n {
        return false;
    }
    let mut visited = vec![false; n];
    let mut stack = vec![clone_pc + 1];

    while let Some(pc) = stack.pop() {
        if visited[pc] {
            continue;
        }
        visited[pc] = true;

        match &body[pc] {
            Instruction::DropTyped {
                src: drop_src,
                type_ref,
            } if *drop_src == src => {
                if type_ref == expected_ty {
                    // Path satisfied! Do not continue past the matching DropTyped.
                    continue;
                }
                return false;
            }
            Instruction::DropRef { src: drop_src } if *drop_src == src => {
                // Scope-exit retirement barrier for owned storage containers.
                continue;
            }
            _ => {}
        }

        // Any other write to `src` before dropping means `src` was not exclusively owned/dropped!
        if facts[pc].defs.contains(src) {
            return false;
        }
        // Any exit without having passed a matching DropTyped fails the ownership proof.
        if cfg.succs[pc].is_empty() {
            return false;
        }
        for &s in &cfg.succs[pc] {
            // A loop backedge returning to `clone_pc` or earlier without dropping is rejected!
            if s <= clone_pc {
                return false;
            }
            if !visited[s] {
                stack.push(s);
            }
        }
    }
    true
}

/// Verifies that `dst` produced by `CloneTyped { dst, src }` at `clone_pc` reaches a
/// consuming transfer along straight-line, non-throwing instructions without reading or
/// overwriting `src`, guaranteeing zero leak on unwind even inside `TryBegin..TryEnd`.
fn consumer_is_unwind_safe(
    body: &[Instruction],
    facts: &[InstrFacts],
    cfg: &Cfg,
    clone_pc: usize,
    dst: Reg,
    src: Reg,
) -> bool {
    let n = body.len();
    let mut cur_reg = dst;
    let mut pc = clone_pc + 1;
    let mut steps = 0usize;

    while pc < n && steps < 64 {
        steps += 1;
        if cfg.is_jump_target[pc] {
            return false;
        }
        if facts[pc].defs.contains(src) || facts[pc].uses.contains(src) {
            return false;
        }
        // Check if this instruction consumes `cur_reg`.
        if facts[pc].uses.contains(cur_reg) {
            if facts[pc].is_consumer {
                return true;
            }
            // Follow straight-line staging `Mov { dst: next, src: cur_reg }`.
            if let Instruction::Mov {
                dst: next,
                src: mov_src,
            } = body[pc]
                && mov_src == cur_reg
            {
                cur_reg = next;
                pc += 1;
                continue;
            }
            return false;
        }
        // Overwriting `cur_reg` before consuming it means dead copy, not transfer.
        if facts[pc].defs.contains(cur_reg) {
            return false;
        }
        // Must be single straight-line non-throwing instruction while `cur_reg` is in flight.
        if facts[pc].may_throw
            || cfg.succs[pc].len() != 1
            || cfg.succs[pc][0] != pc + 1
        {
            return false;
        }
        pc += 1;
    }
    false
}

fn has_any_drop(body: &[Instruction], reg: Reg) -> bool {
    body.iter().any(|op| {
        matches!(
            op,
            Instruction::DropTyped { src, .. } | Instruction::DropRef { src } if *src == reg
        )
    })
}

fn is_readonly_text_sub_op(sub_op_byte: u8) -> bool {
    matches!(
        TextSubOpcode::from_byte(sub_op_byte),
        Some(
            TextSubOpcode::HasPrefix
                | TextSubOpcode::HasSuffix
                | TextSubOpcode::Eq
                | TextSubOpcode::Cmp
                | TextSubOpcode::Trim
                | TextSubOpcode::Split
                | TextSubOpcode::Slice
                | TextSubOpcode::FxHash
                | TextSubOpcode::ByteLen
                | TextSubOpcode::CharLen
                | TextSubOpcode::IsEmpty
                | TextSubOpcode::Capacity
                | TextSubOpcode::IsUtf8
                | TextSubOpcode::ParseInt
                | TextSubOpcode::ParseFloat
                | TextSubOpcode::Copy
        )
    )
}

// ============================================================================
// Type-Contract Eligibility (`copy_plan` + `drop_plan`)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum ElidableKind {
    HeapOwnedNoText,
    MayContainText,
}

fn classify_elidable_type(module: &VbcModule, type_ref: &TypeRef) -> Option<ElidableKind> {
    if type_ref.is_generic() {
        return None;
    }
    let cplan = copy_plan::build(module, type_ref).ok()?;
    let dplan = drop_plan::build(module, type_ref).ok()?;

    let mut has_heap_storage = false;
    let mut has_text = false;
    if !check_copy_plan_elidable(&cplan, &mut has_heap_storage, &mut has_text) {
        return None;
    }
    if !has_heap_storage {
        return None;
    }
    if !check_drop_plan_elidable(module, &dplan) {
        return None;
    }
    Some(if has_text {
        ElidableKind::MayContainText
    } else {
        ElidableKind::HeapOwnedNoText
    })
}

fn check_copy_plan_elidable(
    plan: &CopyPlan,
    has_heap_storage: &mut bool,
    has_text: &mut bool,
) -> bool {
    for node in &plan.nodes {
        match node {
            CopyNode::Identity => {}
            CopyNode::Text => {
                *has_heap_storage = true;
                *has_text = true;
            }
            CopyNode::List { .. }
            | CopyNode::Map { .. }
            | CopyNode::Deque { .. } => {
                *has_heap_storage = true;
            }
            CopyNode::Array { packed, .. } => {
                if packed.is_some() {
                    return false;
                }
                *has_heap_storage = true;
            }
            CopyNode::Alias(_) | CopyNode::Record { .. } | CopyNode::Sum { .. } => {}
            CopyNode::Callable(_)
            | CopyNode::TensorStorage
            | CopyNode::Shared { .. } => return false,
        }
    }
    true
}

fn check_drop_plan_elidable(module: &VbcModule, root: &DropPlan) -> bool {
    // Explicit bounded worklist (zero host recursion!).
    let mut stack: List<&DropPlan> = List::new();
    stack.push(root);
    let mut steps = 0usize;
    while let Some(plan) = stack.pop() {
        steps += 1;
        if steps > 1024 {
            return false;
        }
        match plan {
            DropPlan::Ignore | DropPlan::Text => {}
            DropPlan::Callable { .. } | DropPlan::TensorStorage => return false,
            DropPlan::SequenceStorage { element, .. } => stack.push(element.as_ref()),
            DropPlan::Glue {
                standard_record,
                owner_args,
                ..
            } => {
                // Only pure stdlib storage containers have non-observable cleanup when
                // moving instead of cloning; any user Drop glue changes drop call count!
                match standard_record {
                    Some(
                        WellKnownType::List
                        | WellKnownType::Map
                        | WellKnownType::Set
                        | WellKnownType::Deque,
                    ) => {
                        for arg in owner_args {
                            let Ok(arg_drop) = drop_plan::build(module, arg) else {
                                return false;
                            };
                            if !check_drop_plan_owned_arg(module, &arg_drop) {
                                return false;
                            }
                        }
                    }
                    _ => return false,
                }
            }
            DropPlan::Record { fields, .. } => {
                for f in fields {
                    stack.push(f);
                }
            }
            DropPlan::Sum { variants, .. } => {
                for (_, fields) in variants {
                    for f in fields {
                        stack.push(f);
                    }
                }
            }
        }
    }
    true
}

fn check_drop_plan_owned_arg(module: &VbcModule, root: &DropPlan) -> bool {
    let mut stack: Vec<DropPlan> = vec![root.clone()];
    let mut steps = 0usize;
    while let Some(plan) = stack.pop() {
        steps += 1;
        if steps > 256 {
            return false;
        }
        match plan {
            DropPlan::Ignore | DropPlan::Text => {}
            DropPlan::Callable { .. } | DropPlan::TensorStorage => return false,
            DropPlan::SequenceStorage { element, .. } => stack.push((*element).clone()),
            DropPlan::Glue {
                standard_record,
                owner_args,
                ..
            } => match standard_record {
                Some(
                    WellKnownType::List
                    | WellKnownType::Map
                    | WellKnownType::Set
                    | WellKnownType::Deque,
                ) => {
                    for arg in owner_args {
                        let Ok(sub) = drop_plan::build(module, &arg) else {
                            return false;
                        };
                        stack.push(sub);
                    }
                }
                _ => return false,
            },
            DropPlan::Record { fields, .. } => {
                for f in fields {
                    stack.push(f);
                }
            }
            DropPlan::Sum { variants, .. } => {
                for (_, fields) in variants {
                    for f in fields {
                        stack.push(f);
                    }
                }
            }
        }
    }
    true
}

fn is_list_or_array_type(module: &VbcModule, type_ref: &TypeRef) -> bool {
    match type_ref {
        TypeRef::Array { .. } => true,
        TypeRef::Concrete(TypeId::LIST | TypeId::ARRAY | TypeId::BYTE_LIST) => true,
        TypeRef::Instantiated { base, .. } | TypeRef::Concrete(base) => {
            module.get_type(*base).is_some_and(|td| {
                let name = module.get_string(td.name).unwrap_or("");
                name == "List" || name.ends_with(".List")
            })
        }
        _ => false,
    }
}

// ============================================================================
// Single-Destination Coalescing Helpers
// ============================================================================

fn single_coalesceable_dst(instr: &Instruction) -> Option<Reg> {
    match instr {
        Instruction::CloneTyped { dst, .. }
        | Instruction::Call { dst, .. }
        | Instruction::CallM { dst, .. }
        | Instruction::CallG { dst, .. }
        | Instruction::Concat { dst, .. }
        | Instruction::ToString { dst, .. }
        | Instruction::CharToStr { dst, .. }
        | Instruction::New { dst, .. }
        | Instruction::NewList { dst, .. }
        | Instruction::NewMap { dst, .. }
        | Instruction::LoadK { dst, .. }
        | Instruction::LoadI { dst, .. }
        | Instruction::LoadF { dst, .. }
        | Instruction::LoadSmallI { dst, .. }
        | Instruction::LoadTrue { dst }
        | Instruction::LoadFalse { dst }
        | Instruction::BinaryI { dst, .. }
        | Instruction::BinaryF { dst, .. }
        | Instruction::UnaryI { dst, .. }
        | Instruction::UnaryF { dst, .. }
        | Instruction::CmpI { dst, .. }
        | Instruction::CmpF { dst, .. } => Some(*dst),
        Instruction::TextExtended { sub_op, operands } => {
            let (dst, _, _) = decode_text_extended_regs(*sub_op, operands)?;
            dst
        }
        _ => None,
    }
}

fn set_single_coalesceable_dst(instr: &mut Instruction, new_dst: Reg) {
    match instr {
        Instruction::CloneTyped { dst, .. }
        | Instruction::Call { dst, .. }
        | Instruction::CallM { dst, .. }
        | Instruction::CallG { dst, .. }
        | Instruction::Concat { dst, .. }
        | Instruction::ToString { dst, .. }
        | Instruction::CharToStr { dst, .. }
        | Instruction::New { dst, .. }
        | Instruction::NewList { dst, .. }
        | Instruction::NewMap { dst, .. }
        | Instruction::LoadK { dst, .. }
        | Instruction::LoadI { dst, .. }
        | Instruction::LoadF { dst, .. }
        | Instruction::LoadSmallI { dst, .. }
        | Instruction::LoadTrue { dst }
        | Instruction::LoadFalse { dst }
        | Instruction::BinaryI { dst, .. }
        | Instruction::BinaryF { dst, .. }
        | Instruction::UnaryI { dst, .. }
        | Instruction::UnaryF { dst, .. }
        | Instruction::CmpI { dst, .. }
        | Instruction::CmpF { dst, .. } => *dst = new_dst,
        Instruction::TextExtended { sub_op, operands } => {
            if let Some((_, uses, _)) = decode_text_extended_regs(*sub_op, operands) {
                let mut reencoded = Vec::with_capacity(operands.len() + 1);
                encoding::encode_reg(new_dst, &mut reencoded);
                for r in uses {
                    encoding::encode_reg(r, &mut reencoded);
                }
                *operands = reencoded;
            }
        }
        _ => unreachable!("only called after single_coalesceable_dst returned Some"),
    }
}

/// Decodes exact `(dst, use_regs, produces_fresh_text)` for known `TextExtended` ops.
fn decode_text_extended_regs(
    sub_op_byte: u8,
    operands: &[u8],
) -> Option<(Option<Reg>, Vec<Reg>, bool)> {
    let sub = TextSubOpcode::from_byte(sub_op_byte)?;
    match sub {
        TextSubOpcode::HasPrefix
        | TextSubOpcode::HasSuffix
        | TextSubOpcode::Eq
        | TextSubOpcode::Cmp => {
            let [dst, a, b] = encoding::decode_text_ternary(operands, "text") .ok()?;
            Some((Some(dst), vec![a, b], false))
        }
        TextSubOpcode::Trim | TextSubOpcode::Split => {
            let [dst, a, b] = encoding::decode_text_ternary(operands, "text").ok()?;
            Some((Some(dst), vec![a, b], true))
        }
        TextSubOpcode::Slice => {
            let [dst, a, b, c] = encoding::decode_text_slice(operands).ok()?;
            Some((Some(dst), vec![a, b, c], true))
        }
        TextSubOpcode::AppendReserved => {
            let [dst, a, b] = encoding::decode_text_append(operands).ok()?;
            Some((Some(dst), vec![a, b], false))
        }
        TextSubOpcode::FxHash
        | TextSubOpcode::ByteLen
        | TextSubOpcode::CharLen
        | TextSubOpcode::IsEmpty
        | TextSubOpcode::Capacity
        | TextSubOpcode::IsUtf8
        | TextSubOpcode::ParseInt
        | TextSubOpcode::ParseFloat => {
            let [dst, src] = encoding::decode_text_binary(operands, "text").ok()?;
            Some((Some(dst), vec![src], false))
        }
        TextSubOpcode::Copy
        | TextSubOpcode::IntToText
        | TextSubOpcode::UIntToText
        | TextSubOpcode::FloatToText => {
            let [dst, src] = encoding::decode_text_binary(operands, "text").ok()?;
            Some((Some(dst), vec![src], true))
        }
        _ => None,
    }
}

/// Decodes exact `(defs, uses)` for known `MemExtended` ops (`MapProbeHash`, `ListFill`).
fn decode_mem_extended_regs(sub_op_byte: u8, operands: &[u8]) -> Option<(Vec<Reg>, Vec<Reg>)> {
    let sub = MemSubOpcode::from_byte(sub_op_byte)?;
    match sub {
        MemSubOpcode::ListFill => {
            let mut cursor = 0usize;
            let list = encoding::decode_reg(operands, &mut cursor).ok()?;
            let val = encoding::decode_reg(operands, &mut cursor).ok()?;
            let count = encoding::decode_reg(operands, &mut cursor).ok()?;
            if cursor != operands.len() {
                return None;
            }
            Some((Vec::new(), vec![list, val, count]))
        }
        MemSubOpcode::MapProbeHash => {
            let mut cursor = 0usize;
            let dst = encoding::decode_reg(operands, &mut cursor).ok()?;
            let entries = encoding::decode_reg(operands, &mut cursor).ok()?;
            let cap = encoding::decode_reg(operands, &mut cursor).ok()?;
            let idx = encoding::decode_reg(operands, &mut cursor).ok()?;
            let hash = encoding::decode_reg(operands, &mut cursor).ok()?;
            let _ = encoding::decode_varint(operands, &mut cursor).ok()?;
            let _ = encoding::decode_varint(operands, &mut cursor).ok()?;
            if cursor != operands.len() {
                return None;
            }
            Some((vec![dst], vec![entries, cap, idx, hash]))
        }
        _ => None,
    }
}

// ============================================================================
// Exhaustive Instruction Classifier (ZERO wildcards on `Instruction`!)
// ============================================================================

fn classify_instruction(
    instr: &Instruction,
    reg_count: usize,
    constants: &[ConstantEntry],
) -> InstrFacts {
    let mut f = InstrFacts::new();
    match instr {
        // ---- Data Movement ----
        Instruction::Mov { dst, src } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            f.may_throw = false;
        }
        Instruction::LoadK { dst, const_id } => {
            f.defs.insert(*dst);
            f.may_throw = false;
            if matches!(
                constants.get(*const_id as usize),
                Some(ConstantEntry::String(_))
            ) {
                f.loads_string_literal = true;
            } else {
                f.produces_owned_fresh = true;
            }
        }
        Instruction::LoadI { dst, .. }
        | Instruction::LoadF { dst, .. }
        | Instruction::LoadTrue { dst }
        | Instruction::LoadFalse { dst }
        | Instruction::LoadUnit { dst }
        | Instruction::LoadT { dst, .. }
        | Instruction::LoadSmallI { dst, .. }
        | Instruction::LoadNil { dst } => {
            f.defs.insert(*dst);
            f.may_throw = false;
            f.produces_owned_fresh = true;
        }
        Instruction::InitMemory { dst, .. }
        | Instruction::TypeIdentity { dst, .. }
        | Instruction::TypeInspect { dst, .. }
        | Instruction::TypeLayout { dst, .. }
        | Instruction::ProgramStaticGet { dst, .. }
        | Instruction::TypeResource { dst, .. }
        | Instruction::TargetHasAtomic { dst, .. }
        | Instruction::RandomU64 { dst }
        | Instruction::GlobalAllocator { dst }
        | Instruction::MemNewId { dst }
        | Instruction::PermissionStatsClear { dst }
        | Instruction::GetException { dst }
        | Instruction::DiscardException { dst }
        | Instruction::MetaQuote { dst, .. }
        | Instruction::MetaReflect { dst, .. }
        | Instruction::CtxGet { dst, .. }
        | Instruction::NurseryInit { dst }
        | Instruction::Pop { dst }
        | Instruction::New { dst, .. }
        | Instruction::NewList { dst, .. }
        | Instruction::NewMap { dst, .. }
        | Instruction::NewSet { dst, .. }
        | Instruction::NewDeque { dst, .. }
        | Instruction::MakeVariant { dst, .. }
        | Instruction::MakeVariantTyped { dst, .. }
        | Instruction::GpuGetDevice { dst }
        | Instruction::GpuGetDeviceCount { dst }
        | Instruction::GpuGraphCreate { dst }
        | Instruction::GpuStreamCreate { dst }
        | Instruction::GpuStreamCreateNonBlocking { dst }
        | Instruction::GpuEventCreate { dst }
        | Instruction::GpuEventCreateWithFlags { dst, .. }
        | Instruction::GpuEnumerateDevices { dst, .. } => {
            f.defs.insert(*dst);
            f.produces_owned_fresh = true;
        }
        Instruction::StaticSlotRef { dst, .. } => {
            f.defs.insert(*dst);
        }
        Instruction::ProgramStaticSet { value, .. } => {
            f.uses.insert(*value);
            f.is_consumer = true;
        }
        Instruction::LocalStorage { local, .. } => {
            f.hard_addr_taken.insert(*local);
            f.may_throw = false;
        }
        Instruction::TargetHasFeature { dst, feature }
        | Instruction::Exp10 { dst, src: feature, .. }
        | Instruction::ScalarBitcast { dst, src: feature, .. }
        | Instruction::CvtIC { dst, src: feature }
        | Instruction::CvtToI { dst, src: feature }
        | Instruction::CvtToF { dst, src: feature }
        | Instruction::CvtFI { dst, src: feature, .. }
        | Instruction::Len { dst, arr: feature, .. }
        | Instruction::ListPop { dst, list: feature }
        | Instruction::IterNew { dst, iterable: feature }
        | Instruction::Iter { dst, iterable: feature }
        | Instruction::GenNext { dst, generator: feature }
        | Instruction::GenHasNext { dst, generator: feature }
        | Instruction::Await { dst, task: feature }
        | Instruction::FutureReady { dst, future: feature }
        | Instruction::FutureGet { dst, future: feature }
        | Instruction::AsyncNext { dst, iter: feature }
        | Instruction::NurseryGetError { dst, nursery: feature }
        | Instruction::GradAccumulate { dst, src: feature }
        | Instruction::GradStop { dst, src: feature }
        | Instruction::IsVar { dst, value: feature, .. }
        | Instruction::IsType { dst, value: feature, .. }
        | Instruction::AsVar { dst, value: feature, .. }
        | Instruction::GetTag { dst, variant: feature }
        | Instruction::GetF { dst, obj: feature, .. }
        | Instruction::GetFieldNamed { dst, obj: feature, .. }
        | Instruction::GetVariantData { dst, variant: feature, .. }
        | Instruction::GetVariantDataRef { dst, variant: feature, .. }
        | Instruction::MakePi { dst, param: feature, .. }
        | Instruction::MakeWitness { dst, value: feature, .. }
        | Instruction::Deref { dst, ref_reg: feature }
        | Instruction::DerefWideRef { dst, reference: feature }
        | Instruction::Attenuate { dst, context: feature, .. }
        | Instruction::MetaEval { dst, expr: feature }
        | Instruction::TensorContiguousView { dst, src: feature }
        | Instruction::MemAllocTensor { dst, shape: feature, .. }
        | Instruction::PermissionStatsRead { dst, selector: feature }
        | Instruction::TlsGet { dst, slot: feature }
        | Instruction::AtomicLoad { dst, ptr: feature, .. }
        | Instruction::TensorClone { dst, src: feature }
        | Instruction::TensorIdentity { dst, size: feature, .. }
        | Instruction::TensorSqueeze { dst, src: feature, .. }
        | Instruction::TensorCast { dst, src: feature, .. }
        | Instruction::TensorCholesky { dst, src: feature, .. }
        | Instruction::TensorArgmax { dst, src: feature, .. }
        | Instruction::TensorArgmin { dst, src: feature, .. }
        | Instruction::TensorCumulative { dst, src: feature, .. }
        | Instruction::TensorSoftmax { dst, src: feature, .. }
        | Instruction::TensorFft { dst, src: feature, .. }
        | Instruction::TensorPool { dst, src: feature, .. }
        | Instruction::TensorPermute { dst, src: feature, .. }
        | Instruction::TensorDet { dst, src: feature }
        | Instruction::TensorTrace { dst, src: feature }
        | Instruction::TensorNorm { dst, src: feature, .. }
        | Instruction::GpuMemcpy { dst, src: feature, .. }
        | Instruction::GpuStreamCreateWithPriority { dst, priority: feature }
        | Instruction::GpuStreamQuery { dst, stream: feature }
        | Instruction::GpuStreamGetPriority { dst, stream: feature }
        | Instruction::GpuEventQuery { dst, event: feature }
        | Instruction::GpuGetDeviceProperty { dst, device: feature, .. }
        | Instruction::GpuMemGetAttribute { dst, ptr: feature, .. }
        | Instruction::GpuGraphEndCapture { dst, stream: feature }
        | Instruction::GpuGraphInstantiate { dst, graph: feature }
        | Instruction::NurseryAwaitAll { nursery: feature, success: dst }
        | Instruction::GpuMallocManaged { dst, size: feature, .. } => {
            f.defs.insert(*dst);
            f.uses.insert(*feature);
        }
        Instruction::ToString { dst, src }
        | Instruction::CharToStr { dst, src }
        | Instruction::Clone { dst, src } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            f.produces_owned_fresh = true;
        }
        Instruction::CloneTyped { dst, src, .. } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            f.produces_owned_fresh = true;
        }
        Instruction::RetainCopy {
            dst,
            src,
            counter,
            ..
        } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            f.uses.insert(*counter);
        }
        Instruction::DropTyped { src, .. } => {
            // Retirement barrier: overwrites `src` with Unit, does NOT count as a value read!
            f.defs.insert(*src);
            f.is_drop_typed = true;
        }
        Instruction::DropRef { src } => {
            // Retirement barrier (no-op on Unit): ends scope lifetime, NOT a value read!
            f.defs.insert(*src);
        }
        Instruction::CvtIF { dst, src }
        | Instruction::CvtCI { dst, src }
        | Instruction::CvtBI { dst, src }
        | Instruction::UnaryI { dst, src, .. }
        | Instruction::UnaryF { dst, src, .. }
        | Instruction::Not { dst, src } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            f.may_throw = false;
            f.produces_owned_fresh = true;
        }
        Instruction::BinaryI { op, dst, a, b } => {
            f.defs.insert(*dst);
            f.uses.insert(*a);
            f.uses.insert(*b);
            f.may_throw = matches!(
                op,
                BinaryIntOp::Div
                    | BinaryIntOp::Mod
                    | BinaryIntOp::UDiv
                    | BinaryIntOp::UMod
                    | BinaryIntOp::Pow
            );
            f.produces_owned_fresh = true;
        }
        Instruction::BinaryF { dst, a, b, .. }
        | Instruction::Bitwise { dst, a, b, .. }
        | Instruction::CmpI { dst, a, b, .. }
        | Instruction::CmpF { dst, a, b, .. }
        | Instruction::CmpU { dst, a, b, .. } => {
            f.defs.insert(*dst);
            f.uses.insert(*a);
            f.uses.insert(*b);
            f.may_throw = false;
            f.produces_owned_fresh = true;
        }
        Instruction::Concat { dst, a, b } => {
            f.defs.insert(*dst);
            f.uses.insert(*a);
            f.uses.insert(*b);
            f.produces_owned_fresh = true;
        }
        Instruction::RemQuo { dst, a, b, .. }
        | Instruction::BinaryG { dst, a, b, .. }
        | Instruction::CmpG { dst, a, b, .. }
        | Instruction::BoundedInteger { dst, a, b, .. }
        | Instruction::GetE { dst, arr: a, idx: b }
        | Instruction::MapGet { dst, map: a, key: b }
        | Instruction::MapContains { dst, map: a, key: b }
        | Instruction::SetContains { dst, set: a, elem: b }
        | Instruction::NewRange { dst, start: a, end: b, .. }
        | Instruction::MakeSigma { dst, witness: a, payload: b }
        | Instruction::RandomFloat { dst, low: a, high: b }
        | Instruction::PermissionCheckWire { dst, scope_tag: a, target_id: b }
        | Instruction::Munmap { dst, addr: a, len: b }
        | Instruction::IoSubmit { dst, engine: a, ops: b }
        | Instruction::IoPoll { dst, engine: a, timeout: b }
        | Instruction::NurserySpawn { dst, nursery: a, task: b }
        | Instruction::GpuAlloc { dst, size: a, device: b }
        | Instruction::GpuMemcpyH2D { dst, src: a, size: b }
        | Instruction::GpuMemcpyD2H { dst, src: a, size: b }
        | Instruction::GpuMemcpyD2D { dst, src: a, size: b }
        | Instruction::GpuEventElapsed { dst, start_event: a, end_event: b }
        | Instruction::GpuCanAccessPeer { dst, device: a, peer_device: b }
        | Instruction::TensorIndex { dst, src: a, indices: b, .. }
        | Instruction::TensorCmp { dst, a, b, .. }
        | Instruction::TensorDot { dst, a, b, .. }
        | Instruction::TensorBatchMatmul { dst, a, b }
        | Instruction::TensorOuter { dst, a, b }
        | Instruction::TensorTriSolve { dst, a, b, .. }
        | Instruction::TensorSolve { dst, a, b }
        | Instruction::TensorGather { dst, src: a, index: b, .. } => {
            f.defs.insert(*dst);
            f.uses.insert(*a);
            f.uses.insert(*b);
            if matches!(instr, Instruction::MakeSigma { .. } | Instruction::NurserySpawn { .. }) {
                f.is_consumer = true;
            }
        }
        Instruction::IterNext { dst, has_next, iter } => {
            f.defs.insert(*dst);
            f.defs.insert(*has_next);
            f.uses.insert(*iter);
        }
        Instruction::TakePanic {
            message,
            file,
            line,
            column,
        } => {
            f.defs.insert(*message);
            f.defs.insert(*file);
            f.defs.insert(*line);
            f.defs.insert(*column);
            f.produces_owned_fresh = true;
        }
        Instruction::GpuGetMemoryInfo { free, total, device } => {
            f.defs.insert(*free);
            f.defs.insert(*total);
            f.uses.insert(*device);
        }
        // ---- Control Flow & Hints ----
        Instruction::Nop
        | Instruction::Jmp { .. }
        | Instruction::RetV
        | Instruction::TryBegin { .. }
        | Instruction::TryEnd
        | Instruction::CtxEnd
        | Instruction::CtxCheckNegative { .. }
        | Instruction::BindMethodReceiver { .. }
        | Instruction::BindProtocolReceiver { .. }
        | Instruction::SetCallWitness { .. }
        | Instruction::LoopHint { .. }
        | Instruction::BranchHint { .. }
        | Instruction::AtomicFence { .. }
        | Instruction::AsyncYield
        | Instruction::GpuProfileRangeStart { .. }
        | Instruction::GpuProfileRangeEnd
        | Instruction::GpuProfileMarkerPush { .. }
        | Instruction::GpuProfileMarkerPop
        | Instruction::GpuSetDeviceFlags { .. }
        | Instruction::GpuDeviceSync => {
            f.may_throw = matches!(instr, Instruction::CtxCheckNegative { .. });
        }
        Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
            f.uses.insert(*cond);
            f.may_throw = false;
        }
        Instruction::JmpCmp { a, b, .. } => {
            f.uses.insert(*a);
            f.uses.insert(*b);
            f.may_throw = false;
        }
        Instruction::Switch { value, .. } => {
            f.uses.insert(*value);
            f.may_throw = false;
        }
        Instruction::Ret { value } => {
            f.uses.insert(*value);
            f.is_consumer = true;
            f.may_throw = false;
        }
        Instruction::Throw { error } => {
            f.uses.insert(*error);
            f.is_consumer = true;
        }
        Instruction::Panic { .. }
        | Instruction::Trap
        | Instruction::DebugTrap
        | Instruction::Unreachable
        | Instruction::RethrowException => {}
        Instruction::PanicValue { message } => {
            f.uses.insert(*message);
        }
        Instruction::PanicAt {
            message,
            file,
            line,
            column,
        } => {
            f.uses.insert(*message);
            f.uses.insert(*file);
            f.uses.insert(*line);
            f.uses.insert(*column);
        }
        Instruction::Assert { cond, .. }
        | Instruction::Assume { cond }
        | Instruction::Spec { reg: cond, .. }
        | Instruction::Guard { reg: cond, .. }
        | Instruction::DebugPrint { value: cond }
        | Instruction::PrefetchHint { addr: cond, .. }
        | Instruction::OptBarrier { reg: cond }
        | Instruction::PermissionAssert { target_id: cond, .. }
        | Instruction::Push { src: cond }
        | Instruction::MetaSplice { src: cond }
        | Instruction::Yield { value: cond }
        | Instruction::NurseryEnter { nursery: cond }
        | Instruction::NurseryExit { nursery: cond }
        | Instruction::NurseryCancel { nursery: cond }
        | Instruction::GpuSync { stream: cond }
        | Instruction::GpuStreamDestroy { stream: cond }
        | Instruction::GpuEventDestroy { event: cond }
        | Instruction::GpuEventSynchronize { event: cond }
        | Instruction::GpuSetDevice { device: cond }
        | Instruction::GpuDeviceReset { device: cond }
        | Instruction::GpuFree { ptr: cond }
        | Instruction::GpuUnpinMemory { ptr: cond }
        | Instruction::GpuGraphBeginCapture { stream: cond, .. }
        | Instruction::GpuGraphDestroy { graph: cond }
        | Instruction::GpuGraphExecDestroy { graph_exec: cond } => {
            f.uses.insert(*cond);
            if matches!(instr, Instruction::Push { .. }) {
                f.is_consumer = true;
            }
        }
        Instruction::Prefetch { addr, locality, .. } => {
            f.uses.insert(*addr);
            f.uses.insert(*locality);
            f.may_throw = false;
        }
        Instruction::CtxProvide { value, .. }
        | Instruction::ProvideContextMethods { value, .. }
        | Instruction::PushContext { handler: value, .. } => {
            f.uses.insert(*value);
            f.is_consumer = true;
        }
        Instruction::PopContext { .. } => {}

        // ---- Calls & Closures ----
        Instruction::Call { dst, args, .. }
        | Instruction::CallG { dst, args, .. }
        | Instruction::Spawn { dst, args, .. }
        | Instruction::GenCreate { dst, args, .. } => {
            f.defs.insert(*dst);
            f.uses.insert_range(*args);
            f.is_consumer = true;
            f.produces_owned_fresh = true;
        }
        Instruction::TailCall { args, .. } => {
            f.uses.insert_range(*args);
            f.is_consumer = true;
        }
        Instruction::CallM {
            dst,
            receiver,
            args,
            ..
        }
        | Instruction::CallV {
            dst,
            receiver,
            args,
            ..
        }
        | Instruction::CallContextMethod {
            dst,
            receiver,
            args,
            ..
        }
        | Instruction::CallClosure {
            dst,
            closure: receiver,
            args,
        }
        | Instruction::CallClosureTyped {
            dst,
            closure: receiver,
            args,
            ..
        } => {
            f.defs.insert(*dst);
            f.uses.insert(*receiver);
            f.uses.insert_range(*args);
            f.is_consumer = true;
            f.produces_owned_fresh = true;
        }
        Instruction::CallR { dst, func, argc } => {
            f.defs.insert(*dst);
            f.uses.insert(*func);
            if *argc > 0 {
                f.uses.insert_range(RegRange::new(Reg(func.0 + 1), *argc));
            }
            f.is_consumer = true;
            f.produces_owned_fresh = true;
        }
        Instruction::NewClosure { dst, captures, .. } => {
            f.defs.insert(*dst);
            for &c in captures {
                f.uses.insert(c);
            }
            f.is_consumer = true;
            f.produces_owned_fresh = true;
        }
        Instruction::NewG { dst, type_args, .. } => {
            f.defs.insert(*dst);
            for &r in type_args {
                f.uses.insert(r);
            }
            f.produces_owned_fresh = true;
        }
        Instruction::Pack {
            dst,
            src_start,
            count,
        } => {
            f.defs.insert(*dst);
            f.uses.insert_range(RegRange::new(*src_start, *count));
            f.is_consumer = true;
            f.produces_owned_fresh = true;
        }
        Instruction::Unpack {
            dst_start,
            tuple,
            count,
        } => {
            f.defs.insert_range(RegRange::new(*dst_start, *count));
            f.uses.insert(*tuple);
        }

        // ---- Stores & Mutations ----
        Instruction::SetF { obj, value, .. }
        | Instruction::SetFieldNamed { obj, value, .. }
        | Instruction::SetVariantData { variant: obj, value, .. }
        | Instruction::ListPush { list: obj, val: value }
        | Instruction::SetInsert { set: obj, elem: value }
        | Instruction::SetRemove { set: obj, elem: value }
        | Instruction::DerefMut { ref_reg: obj, value }
        | Instruction::PtrWriteRecord { address: obj, value, .. }
        | Instruction::AtomicStore { ptr: obj, val: value, .. }
        | Instruction::TlsSet { slot: obj, val: value }
        | Instruction::NurserySetTimeout { nursery: obj, timeout: value }
        | Instruction::NurserySetMaxTasks { nursery: obj, max_tasks: value }
        | Instruction::NurserySetErrorBehavior { nursery: obj, behavior: value }
        | Instruction::GpuStreamWaitEvent { stream: obj, event: value }
        | Instruction::GpuStreamAddCallback { stream: obj, user_data: value, .. }
        | Instruction::GpuEventRecord { event: obj, stream: value }
        | Instruction::GpuEventRecordWithFlags { event: obj, stream: value, .. }
        | Instruction::GpuEnablePeerAccess { device: obj, peer_device: value }
        | Instruction::GpuDisablePeerAccess { device: obj, peer_device: value }
        | Instruction::GpuPinMemory { ptr: obj, size: value }
        | Instruction::GpuMemset { ptr: obj, size: value, .. }
        | Instruction::GpuGraphLaunch { graph_exec: obj, stream: value }
        | Instruction::GpuGraphExecUpdate { graph_exec: obj, graph: value } => {
            f.uses.insert(*obj);
            f.uses.insert(*value);
            f.is_consumer = true;
        }
        Instruction::SetE { arr, idx, value }
        | Instruction::MapSet { map: arr, key: idx, val: value }
        | Instruction::MapInsert { map: arr, key: idx, value } => {
            f.uses.insert(*arr);
            f.uses.insert(*idx);
            f.uses.insert(*value);
            f.is_consumer = true;
        }
        Instruction::HeapSlot {
            dst,
            address,
            action,
            ..
        } => {
            f.defs.insert(*dst);
            f.uses.insert(*address);
            if let Some(init) = action.initializer() {
                f.uses.insert(init);
                f.is_consumer = true;
            }
        }
        Instruction::ChkRef { ref_reg } => {
            f.uses.insert(*ref_reg);
        }

        // ---- CBGR References ----
        Instruction::Ref { dst, src } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            f.imm_borrow = Some((*dst, *src));
            f.may_throw = false;
        }
        Instruction::RefChecked { dst, src, mutable } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            if *mutable {
                f.hard_addr_taken.insert(*src);
            } else {
                f.imm_borrow = Some((*dst, *src));
            }
            f.may_throw = false;
        }
        Instruction::RefMut { dst, src }
        | Instruction::RefLocal { dst, src }
        | Instruction::RefObj { dst, src }
        | Instruction::RefUnsafe { dst, src, .. } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            f.hard_addr_taken.insert(*src);
            f.may_throw = false;
        }

        // ---- Extended Families ----
        Instruction::TextExtended { sub_op, operands } => {
            if let Some((dst, uses, fresh)) = decode_text_extended_regs(*sub_op, operands) {
                if let Some(d) = dst {
                    f.defs.insert(d);
                }
                for u in uses {
                    f.uses.insert(u);
                }
                f.produces_owned_fresh = fresh;
            } else {
                f.uses = RegBits::full(reg_count);
                f.hard_addr_taken = RegBits::full(reg_count);
            }
        }
        Instruction::MemExtended { sub_op, operands } => {
            if let Some((defs, uses)) = decode_mem_extended_regs(*sub_op, operands) {
                for d in defs {
                    f.defs.insert(d);
                }
                for u in uses {
                    f.uses.insert(u);
                }
                f.is_consumer = true;
            } else {
                f.uses = RegBits::full(reg_count);
                f.hard_addr_taken = RegBits::full(reg_count);
            }
        }
        Instruction::CubicalExtended { dst, args, .. } => {
            f.defs.insert(*dst);
            for &a in args {
                f.uses.insert(a);
            }
        }
        Instruction::CbgrExtended { .. }
        | Instruction::ArithExtended { .. }
        | Instruction::TensorExtended { .. }
        | Instruction::MathExtended { .. }
        | Instruction::SimdExtended { .. }
        | Instruction::CharExtended { .. }
        | Instruction::GpuExtended { .. }
        | Instruction::FfiExtended { .. }
        | Instruction::TimeExtended { .. }
        | Instruction::SysExtended { .. }
        | Instruction::MachExtended { .. }
        | Instruction::SyncExtended { .. }
        | Instruction::Extended { .. }
        | Instruction::LogExtended { .. }
        | Instruction::Raw { .. } => {
            // Conservatively assume any register may be read or address-taken by opaque envelopes.
            f.uses = RegBits::full(reg_count);
            f.hard_addr_taken = RegBits::full(reg_count);
        }

        // ---- Multi-operand System / Tensor / GPU / Async ----
        Instruction::Select { dst, futures, .. } => {
            f.defs.insert(*dst);
            for &r in futures {
                f.uses.insert(r);
            }
        }
        Instruction::GradBegin { wrt, .. } => {
            for &r in wrt {
                f.uses.insert(r);
            }
        }
        Instruction::GradEnd {
            output,
            grad_out,
            grad_regs,
            ..
        } => {
            f.uses.insert(*output);
            f.uses.insert(*grad_out);
            for &r in grad_regs {
                f.defs.insert(r);
            }
        }
        Instruction::GradCheckpoint { tensors, .. } => {
            for &r in tensors {
                f.uses.insert(r);
            }
        }
        Instruction::SyscallLinux {
            dst,
            num,
            a1,
            a2,
            a3,
            a4,
            a5,
            a6,
        } => {
            f.defs.insert(*dst);
            for &r in [num, a1, a2, a3, a4, a5, a6] {
                f.uses.insert(r);
            }
        }
        Instruction::Mmap {
            dst,
            addr,
            len,
            prot,
            flags,
            fd,
            offset,
        } => {
            f.defs.insert(*dst);
            for &r in [addr, len, prot, flags, fd, offset] {
                f.uses.insert(r);
            }
        }
        Instruction::AtomicCas {
            dst,
            ptr,
            expected,
            desired,
            ..
        } => {
            f.defs.insert(*dst);
            for &r in [ptr, expected, desired] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorFlashAttention {
            dst,
            q,
            k,
            v,
            mask,
            scale,
            ..
        } => {
            f.defs.insert(*dst);
            for &r in [q, k, v, scale] {
                f.uses.insert(r);
            }
            if let Some(m) = mask {
                f.uses.insert(*m);
            }
        }
        Instruction::TensorArange {
            dst,
            start,
            end,
            step,
            ..
        } => {
            f.defs.insert(*dst);
            for &r in [start, end, step] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorLinspace {
            dst,
            start,
            end,
            num,
            ..
        } => {
            f.defs.insert(*dst);
            for &r in [start, end, num] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorRand { dst, shape, .. } => {
            f.defs.insert(*dst);
            for &r in shape {
                f.uses.insert(r);
            }
        }
        Instruction::TensorConcat { dst, tensors, .. }
        | Instruction::TensorStack { dst, tensors, .. }
        | Instruction::TensorEinsum { dst, inputs: tensors, .. } => {
            f.defs.insert(*dst);
            for &r in tensors {
                f.uses.insert(r);
            }
        }
        Instruction::TensorBroadcast { dst, src, shape } => {
            f.defs.insert(*dst);
            f.uses.insert(*src);
            for &r in shape {
                f.uses.insert(r);
            }
        }
        Instruction::TensorWhere { dst, cond, x, y } => {
            f.defs.insert(*dst);
            for &r in [cond, x, y] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorClamp { dst, src, min, max } => {
            f.defs.insert(*dst);
            for &r in [src, min, max] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorMaskedFill {
            dst,
            src,
            mask,
            value,
        } => {
            f.defs.insert(*dst);
            for &r in [src, mask, value] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorLerp { dst, a, b, t } => {
            f.defs.insert(*dst);
            for &r in [a, b, t] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorConv {
            dst,
            input,
            kernel,
            bias,
            ..
        } => {
            f.defs.insert(*dst);
            f.uses.insert(*input);
            f.uses.insert(*kernel);
            if let Some(b) = bias {
                f.uses.insert(*b);
            }
        }
        Instruction::TensorTopk {
            values,
            indices,
            src,
            k,
            ..
        } => {
            f.defs.insert(*values);
            f.defs.insert(*indices);
            f.uses.insert(*src);
            f.uses.insert(*k);
        }
        Instruction::TensorLayerNorm {
            dst,
            input,
            gamma,
            beta,
            ..
        } => {
            f.defs.insert(*dst);
            f.uses.insert(*input);
            if let Some(g) = gamma {
                f.uses.insert(*g);
            }
            if let Some(b) = beta {
                f.uses.insert(*b);
            }
        }
        Instruction::TensorBatchNorm {
            dst,
            input,
            gamma,
            beta,
            running_mean,
            running_var,
            ..
        } => {
            f.defs.insert(*dst);
            f.uses.insert(*input);
            for opt in [gamma, beta, running_mean, running_var] {
                if let Some(r) = opt {
                    f.uses.insert(*r);
                }
            }
        }
        Instruction::TensorRmsNorm {
            dst,
            input,
            gamma,
            ..
        } => {
            f.defs.insert(*dst);
            f.uses.insert(*input);
            if let Some(g) = gamma {
                f.uses.insert(*g);
            }
        }
        Instruction::TensorScatter {
            dst,
            src,
            index,
            values,
            ..
        } => {
            f.defs.insert(*dst);
            for &r in [src, index, values] {
                f.uses.insert(r);
            }
        }
        Instruction::TensorQR { q, r, src, .. } => {
            f.defs.insert(*q);
            f.defs.insert(*r);
            f.uses.insert(*src);
        }
        Instruction::TensorSVD { u, s, vh, src, .. } => {
            f.defs.insert(*u);
            f.defs.insert(*s);
            f.defs.insert(*vh);
            f.uses.insert(*src);
        }
        Instruction::TensorLU { p, l, u, src } => {
            f.defs.insert(*p);
            f.defs.insert(*l);
            f.defs.insert(*u);
            f.uses.insert(*src);
        }
        Instruction::TensorEig {
            eigenvalues,
            eigenvectors,
            src,
            ..
        }
        | Instruction::TensorEigSymmetric {
            eigenvalues,
            eigenvectors,
            src,
            ..
        } => {
            f.defs.insert(*eigenvalues);
            f.defs.insert(*eigenvectors);
            f.uses.insert(*src);
        }
        Instruction::TensorLstsq {
            x,
            residuals,
            rank,
            s,
            a,
            b,
            ..
        } => {
            for &d in [x, residuals, rank, s] {
                f.defs.insert(d);
            }
            f.uses.insert(*a);
            f.uses.insert(*b);
        }
        Instruction::GpuLaunch {
            grid,
            block,
            shared_mem,
            stream,
            args,
            ..
        }
        | Instruction::GpuLaunchCooperative {
            grid,
            block,
            shared_mem,
            stream,
            args,
            ..
        } => {
            for &r in grid.iter().chain(block.iter()).chain(args.iter()) {
                f.uses.insert(r);
            }
            f.uses.insert(*shared_mem);
            f.uses.insert(*stream);
        }
        Instruction::GpuLaunchMultiDevice {
            devices,
            grid,
            block,
            shared_mem,
            args,
            ..
        } => {
            f.uses.insert(*devices);
            for &r in grid.iter().chain(block.iter()).chain(args.iter()) {
                f.uses.insert(r);
            }
            f.uses.insert(*shared_mem);
        }
        Instruction::GpuMemcpyAsync {
            dst,
            src,
            size,
            stream,
            ..
        }
        | Instruction::GpuMemcpyAsyncH2D {
            dst,
            src,
            size,
            stream,
        }
        | Instruction::GpuMemcpyAsyncD2H {
            dst,
            src,
            size,
            stream,
        } => {
            f.defs.insert(*dst);
            for &r in [src, size, stream] {
                f.uses.insert(r);
            }
        }
        Instruction::GpuPrefetch {
            ptr,
            size,
            device,
            stream,
        }
        | Instruction::GpuPrefetchAsync {
            ptr,
            size,
            device,
            stream,
        } => {
            for &r in [ptr, size, device, stream] {
                f.uses.insert(r);
            }
        }
        Instruction::GpuMemsetAsync {
            ptr,
            size,
            stream,
            ..
        } => {
            for &r in [ptr, size, stream] {
                f.uses.insert(r);
            }
        }
        Instruction::GpuMemcpy2D {
            dst,
            dst_pitch,
            src,
            src_pitch,
            width,
            height,
            ..
        } => {
            f.defs.insert(*dst);
            for &r in [dst_pitch, src, src_pitch, width, height] {
                f.uses.insert(r);
            }
        }
        Instruction::GpuMemcpy2DAsync {
            dst,
            dst_pitch,
            src,
            src_pitch,
            width,
            height,
            stream,
            ..
        } => {
            f.defs.insert(*dst);
            for &r in [dst_pitch, src, src_pitch, width, height, stream] {
                f.uses.insert(r);
            }
        }
        Instruction::GpuMemAdvise {
            ptr,
            size,
            device,
            ..
        } => {
            for &r in [ptr, size, device] {
                f.uses.insert(r);
            }
        }
    }
    f
}
