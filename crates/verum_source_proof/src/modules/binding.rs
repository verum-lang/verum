//! Wire shape and invariants shared by externally reviewed and live goals.

use super::{
    GOAL_SCHEMA, Maybe, ModuleFailure, ModuleGoal, ModuleLocation, ModuleReceipt, PROFILE,
    ReplayOutcome, WORKER_LIMITS, admission, decode_request, diagnostic, graph, sha256,
    unsupported,
};

pub(super) fn check_profile(goal: &ModuleGoal) -> Result<(), ModuleFailure> {
    if goal.schema.as_str() != GOAL_SCHEMA
        || goal.profile.as_str() != PROFILE
        || goal.native_profile.as_str() != admission::PROFILE
    {
        return Err(unsupported());
    }
    Ok(())
}

/// Decode one separately approved PIN. This validates its representation,
/// not its authority. Only replay compares the entire goal with the live
/// producer and independently checks the enclosed judgments.
pub fn decode_goal(bytes: &[u8]) -> Result<ModuleGoal, ModuleFailure> {
    if bytes.len() > WORKER_LIMITS.admission.max_bytes {
        return Err(diagnostic(
            "decode",
            "byte_limit",
            "Module goal exceeds the byte limit.",
        )
        .into());
    }
    let invalid = || {
        ModuleFailure::from(diagnostic(
            "decode",
            "invalid_module_goal",
            "Expected one strict module goal with a canonical dependency closure.",
        ))
    };
    // The typed pass rejects unknown and duplicate fields. It also accepts
    // positional structs, including nested spans and imports. Compare the
    // named projection to the input as JSON, independently of key order.
    let goal: ModuleGoal = serde_json::from_slice(bytes).map_err(|_| invalid())?;
    let wire: serde_json::Value = serde_json::from_slice(bytes).map_err(|_| invalid())?;
    if serde_json::to_value(&goal).map_err(|_| invalid())? != wire {
        return Err(invalid());
    }
    check_profile(&goal)?;
    if !well_formed(&goal) {
        return Err(invalid());
    }
    Ok(goal)
}

fn digest(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
}

pub(super) fn well_formed(goal: &ModuleGoal) -> bool {
    let nodes = goal.nodes.as_slice();
    if nodes.len() > graph::MAX_MODULES
        || nodes.last().is_none_or(|last| last.name != goal.root)
        || !digest(&goal.elaborator)
        || !digest(&goal.checker)
    {
        return false;
    }
    let mut used = [false; graph::MAX_MODULES];
    let mut imports = 0;
    let mut minimum_bytes = 0;
    for (index, node) in nodes.iter().enumerate() {
        let earlier = &nodes[..index];
        imports += node.imports.len();
        minimum_bytes += node.span.end as u64;
        if imports > graph::MAX_IMPORTS
            || minimum_bytes > graph::MAX_TOTAL_BYTES as u64
            || node.span.start >= node.span.end
            || node.span.end as usize > graph::MAX_FILE_BYTES
            || !graph::module_name(&node.name)
            || earlier.iter().any(|prior| prior.name == node.name)
            || !graph::identifier(&node.declaration)
            || !digest(&node.span.sha256)
            || !digest(&node.canonical_sha256)
            || !digest(&node.statement_sha256)
            || !digest(&node.judgment_sha256)
        {
            return false;
        }
        let mut ready = 0;
        let mut targets = [false; graph::MAX_MODULES];
        for (i, edge) in node.imports.iter().enumerate() {
            let Some(target) = earlier.iter().position(|prior| {
                prior.name == edge.module && prior.declaration == edge.declaration
            }) else {
                return false;
            };
            if targets[target]
                || !graph::identifier(&edge.alias)
                || edge.alias.as_str() == "Path"
                || edge.alias == node.declaration
                || (i > 0 && node.imports[i - 1].alias >= edge.alias)
            {
                return false;
            }
            targets[target] = true;
            used[target] = true;
            ready = ready.max(target + 1);
        }
        // Once the last prerequisite was emitted this node competed with
        // every subsequent selection under the lexical tie break.
        if earlier[ready..].iter().any(|prior| prior.name > node.name) {
            return false;
        }
    }
    // All edges point backwards. A later user of every non-root node
    // therefore witnesses reachability from the unique final root.
    used[..nodes.len() - 1].iter().all(|&seen| seen)
}

impl ModuleReceipt {
    fn matches_request(&self, request: &[u8]) -> bool {
        request.len() <= WORKER_LIMITS.admission.max_bytes
            && self
                .request_sha256
                .as_ref()
                .is_some_and(|hash| hash.as_str() == sha256(request))
    }

    /// Resolve a failure from this live replay only. The complete wire
    /// request binds every dependency, even if the fragment is unchanged.
    /// Both digests use the original UTF-8 bytes, including line endings.
    pub fn failure_location(&self, request: &[u8]) -> Maybe<ModuleLocation> {
        let failure = self.failure()?;
        let span = failure.span.as_ref()?;
        if !self.matches_request(request) {
            return None;
        }
        let decoded = decode_request(request).ok()?;
        let (input, _) = failure.resolve_fragment(&decoded)?;
        Some(ModuleLocation {
            module: input.name.clone(),
            source_sha256: sha256(input.source.as_bytes()).into(),
            span: span.clone(),
        })
    }

    /// Check the exact request bytes and independently approved closure of
    /// this live result. A permitted permutation may retain the same goal,
    /// but requires its own replay. Serialized reports confer no authority.
    pub fn accepted_for(&self, request: &[u8], expected: &ModuleGoal) -> bool {
        // Only a complete sequence of successful native checks sets Accepted.
        self.outcome == ReplayOutcome::Accepted
            && self.matches_request(request)
            && self
                .review
                .as_ref()
                .is_some_and(|review| &review.goal == expected)
    }
}
