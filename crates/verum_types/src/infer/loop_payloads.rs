//! Verification of reference-bearing payloads at loop control-flow joins.
//! A write can invalidate a read earlier in source order only when it can
//! reach another iteration. Keep jump edges separate from local branch joins.

use super::{InferResult, TypeChecker};
use crate::context::BranchPayloadWrites;
use crate::ty::{RecordReceiver, Type};
use crate::{Result, TypeError};
use verum_ast::{Expr, Span};
use verum_common::{List, Map, Maybe, Text};

pub(super) enum LoopEdge<'a> {
    Continue(Span),
    Break(Type, Span, Maybe<&'a Expr>),
    Exhausted,
}

#[derive(Default)]
pub(super) struct PayloadLoop {
    label: Maybe<Text>,
    depth: usize,
    // Only unconditional loops produce the join of their break values.
    result: Maybe<(Span, Type)>,
    result_region: usize,
    reads: Map<Span, List<SlotRead>>,
    back_edges: BranchPayloadWrites,
    exits: BranchPayloadWrites,
}

struct SlotRead {
    source: RecordReceiver,
    carries_loan: bool,
}

impl TypeChecker {
    // A projection relies on the history of a slot. Querying candidate
    // bounds to select an argument transfer is not itself a payload read.
    pub(super) fn observe_loop_slot(
        &mut self,
        source: &RecordReceiver,
        span: Span,
        element: &Type,
        origins: &[RecordReceiver],
    ) {
        if self.payload_loops.is_empty() {
            return;
        }
        let carries_loan = !origins.is_empty() || self.has_declared_stored_loan(element);
        self.observe_loop_payload(source, span, carries_loan);
    }

    pub(super) fn observe_loop_payload(
        &mut self,
        source: &RecordReceiver,
        span: Span,
        carries_loan: bool,
    ) {
        if let Some(frame) = self.payload_loops.last_mut() {
            let reads = frame.reads.entry(span).or_default();
            if let Some(read) = reads.iter_mut().find(|read| read.source == *source) {
                read.carries_loan |= carries_loan;
            } else {
                reads.push(SlotRead {
                    source: source.clone(),
                    carries_loan,
                });
            }
        }
    }

    pub(super) fn record_loop_edge(
        &mut self,
        label: &Maybe<Text>,
        edge: LoopEdge<'_>,
    ) -> Result<()> {
        let Some(index) = self
            .payload_loops
            .iter()
            .rposition(|frame| label.is_none() || &frame.label == label)
        else {
            let (jump, span) = match edge {
                LoopEdge::Break(_, span, _) => ("break", span),
                LoopEdge::Continue(span) => ("continue", span),
                LoopEdge::Exhausted => {
                    return Err(TypeError::Other("missing loop condition scope".into()));
                }
            };
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E400".into(),
                msg: format!("{jump} has no matching loop in this function").into(),
                span,
            });
        };
        if let LoopEdge::Break(ty, span, operand) = &edge {
            if self.is_never_type(ty) {
                return Ok(());
            }
            if let Some((owner, previous)) = self.payload_loops[index].result.clone() {
                // Marking every loop Never loses the outer back edge when a
                // nested loop breaks. A bare break carries Unit.
                let joined = self.join_reaching_types(&previous, ty, *span)?;
                if let Some(value) = operand
                    && self.carries_stored_loan(&joined)
                {
                    let frame = &self.payload_loops[index];
                    self.record_break_origins(
                        owner,
                        value,
                        &joined,
                        frame.depth,
                        frame.result_region,
                    )?;
                }
                self.payload_loops[index].result = Some((owner, joined));
            }
        }
        let frame = &mut self.payload_loops[index];
        // Project onto the loop entry, not an arm, guard or local scope.
        let skip = self
            .ctx
            .env
            .scope_depth()
            .checked_sub(frame.depth)
            .ok_or_else(|| TypeError::Other("loop edge bypassed its lexical scope".into()))?;
        let writes = match edge {
            LoopEdge::Continue(_) => &mut frame.back_edges,
            LoopEdge::Break(..) | LoopEdge::Exhausted => &mut frame.exits,
        };
        self.ctx.env.collect_branch_payload_writes(skip, writes);
        Ok(())
    }

    pub(super) fn with_payload_loop(
        &mut self,
        label: &Maybe<Text>,
        result: Maybe<(Span, Type)>,
        body: impl FnOnce(&mut Self) -> Result<InferResult>,
    ) -> Result<Type> {
        self.payload_loops.push(PayloadLoop {
            label: label.clone(),
            result,
            result_region: self.borrow_tracker.scope_depth(),
            depth: self.ctx.env.scope_depth(),
            ..PayloadLoop::default()
        });
        let result = body(self);
        let mut frame = self.payload_loops.pop().expect("entered payload loop");
        let result = result?;
        if !self.is_never_type(&result.ty) {
            self.ctx
                .env
                .collect_branch_payload_writes(0, &mut frame.back_edges);
        }

        // Invalidation is monotone on outer bindings. One union of reaching
        // writes suffices, without retyping a body or repeating its side effects.
        self.ctx.env.restore_branch_payload_writes(frame.back_edges);
        let mut reads: List<_> = frame.reads.into_iter().collect();
        reads.sort_by_key(|(span, _)| (span.file_id.raw(), span.start, span.end));
        for (span, sources) in reads {
            for SlotRead {
                source,
                carries_loan,
            } in sources
            {
                // Iteration-local bindings are already out of scope. Rechecking
                // a surviving read also registers it with the surrounding loop.
                if self.ctx.env.record_storage_name(source.binding).is_none() {
                    continue;
                }
                // An erased payload can carry a loan, but merely transferring it
                // is not a projection of a known reference. Always retain direct
                // writes and raw aliases, including for abstract element types.
                if (!carries_loan && self.ctx.env.only_indirect_write(&source))
                    || self.check_payload_origin_observation(&source, span)
                {
                    self.observe_loop_payload(&source, span, carries_loan);
                }
            }
        }

        // An exit may itself follow one or more complete iterations.
        self.ctx
            .env
            .collect_branch_payload_writes(0, &mut frame.exits);
        self.ctx.env.restore_branch_payload_writes(frame.exits);
        Ok(frame.result.map_or(Type::Unit, |(_, ty)| ty))
    }
}
