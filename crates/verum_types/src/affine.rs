//! Affine and Linear Type System Implementation
//!
//! Higher-kinded types: type constructors parameterized by type-level functions
//! Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 6 (Linear Types)
//!
//! This module implements compile-time verification for resource types:
//!
//! # Resource Kinds
//!
//! - **Copy**: Can be used any number of times (default for primitives)
//! - **Affine**: Can be used at most once (heap-allocated types)
//! - **Linear**: Must be used exactly once (resources requiring explicit cleanup)
//!
//! # Key Features
//!
//! - **At-most-once usage (Affine)**: Values can be used 0 or 1 times
//! - **Exactly-once usage (Linear)**: Values must be used exactly once
//! - **Move semantics**: First use consumes the value
//! - **Cleanup integration**: Unused affine values call cleanup() automatically
//! - **Linear checking**: Unused linear values cause compile error
//! - **CBGR bypass**: Affine references promote to &checked (0ns overhead)
//!
//! # Examples
//!
//! ```verum
//! // Affine type - at most once
//! type affine FileHandle is { fd: Int };
//!
//! // Linear type - exactly once (must be consumed)
//! type linear MustClose is { fd: Int };
//!
//! fn good() {
//!  let f = open_file("data.txt"); // Linear value
//!  close_file(f); // OK - consumed exactly once
//! }
//!
//! fn bad() {
//!  let f = open_file("data.txt");
//!  // ERROR: linear value `f` must be consumed exactly once
//! }
//! ```

mod inferred_inputs;

use crate::TypeError;
use crate::ty::Type;
use verum_ast::decl::ResourceModifier;
use verum_ast::span::Span;
use verum_common::ToText;
use verum_common::{List, Map, Maybe, Set, Text};

// ============================================================================
// Resource Kinds
// ============================================================================

/// Resource kind for type classification.
///
/// Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 6 (Linear Types)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ResourceKind {
    /// Can be used any number of times (Copy types).
    Copy,
    /// Can be used at most once (affine types).
    /// Unused values trigger automatic cleanup.
    Affine,
    /// Must be used exactly once (linear types).
    /// Unused values cause compile-time error.
    Linear,
}

impl ResourceKind {
    /// Check if this kind allows multiple uses.
    #[must_use]
    pub fn allows_multiple_use(&self) -> bool {
        matches!(self, ResourceKind::Copy)
    }

    /// Check if this kind requires at-most-once usage.
    #[must_use]
    pub fn is_at_most_once(&self) -> bool {
        matches!(self, ResourceKind::Affine | ResourceKind::Linear)
    }

    /// Check if this kind requires exactly-once usage.
    #[must_use]
    pub fn is_exactly_once(&self) -> bool {
        matches!(self, ResourceKind::Linear)
    }
}

impl From<ResourceModifier> for ResourceKind {
    fn from(modifier: ResourceModifier) -> Self {
        match modifier {
            ResourceModifier::Affine => ResourceKind::Affine,
            ResourceModifier::Linear => ResourceKind::Linear,
        }
    }
}

// ============================================================================
// Affine Tracker
// ============================================================================

/// Tracks usage of affine and linear values during type checking.
///
/// Higher-kinded types: type constructors parameterized by type-level functions
/// Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 6 (Linear Types)
#[derive(Debug, Clone)]
pub struct AffineTracker {
    /// Map from variable name to binding info
    bindings: Map<Text, AffineBinding>,

    /// Exact declaring key -> usage constraint. Missing is Unknown, distinct
    /// from a known ordinary declaration and from the Copy protocol.
    resource_disciplines: Map<Text, verum_common::ResourceDiscipline>,

    /// Binding sets restored when nested repetition ends.
    outer_loops: List<Map<Text, Span>>,
    /// Stores currently evaluating their replacement value.
    replacements: List<LoopReplacement>,
    /// First pending store inside each enclosing local `?` target.
    residual_targets: List<usize>,
    /// How deep we are inside a region from which the enclosing loop's
    /// BACK-EDGE cannot be reached — a block carrying an unconditional
    /// `return` at its own top level. See `enter_leaving_region`.
    leaving_depth: usize,

    /// Set of variable names that were bound before entering the current loop
    /// Used to detect use of outer-scope affine values in loops
    pre_loop_bindings: Map<Text, Span>,

    /// Names the exactly-once obligation does NOT apply to in the
    /// function this tracker belongs to: its own parameters, `self`
    /// included. A parameter arrived by being moved in and its scope end
    /// is its destruction site, so requiring it to move on again would
    /// make `fn close(h: Handle) { }` — the canonical consumer — the one
    /// thing a linear type could not have.
    ///
    /// IT LIVES HERE, not on the checker, because it is swapped with the
    /// tracker. `check_function_inner` replaces the tracker on entry and
    /// restores it at the end, with 22 `?` exits in between; a second
    /// field restored separately would leak the inner function's
    /// parameter names to the outer on any one of them, and the file
    /// says so in the comment on its ambiguity window one screen up.
    /// One object, one lifetime.
    linear_exempt: Set<Text>,
    /// Outer affine/linear bindings shadowed inside lexical blocks or closures.
    lexical_shadows: List<LexicalScope>,
    inferred_inputs: Maybe<List<inferred_inputs::InferredInput>>,
}

#[derive(Debug, Clone, Default)]
struct LexicalScope {
    hidden: Map<Text, AffineBinding>,
    inferred: List<usize>,
}

/// Binding information for an affine or linear value.
#[derive(Debug, Clone)]
struct AffineBinding {
    /// The type of the binding
    ty: Type,
    /// Resource kind (Affine or Linear)
    resource_kind: ResourceKind,
    inferred_input: Maybe<usize>,
    /// Where this binding was introduced
    binding_span: Span,
    /// Where it was first used (if used)
    first_use: Option<Span>,
    /// Whether the value MAY have been consumed — true if some execution
    /// reaching this point consumed it. This is the bit a later use is
    /// refused against: a value gone on any one path is gone.
    is_consumed: bool,
    /// Whether the value MUST have been consumed — true only if EVERY
    /// execution reaching this point consumed it. This is the bit a
    /// `linear` (exactly-once) binding is required to have set by the
    /// end of its scope.
    ///
    /// The two differ only after a branching construct, and they differ
    /// in opposite directions: `is_consumed` is the UNION of the arms,
    /// `definitely_consumed` their INTERSECTION. Collapsing them into
    /// one bit forces a choice between accepting a double free and
    /// rejecting a correct linear program. See `merge_alternatives`.
    definitely_consumed: bool,
    /// Fields that have been moved out (for partial move tracking)
    /// When a field is moved, the struct is partially moved and cannot be used as a whole
    moved_fields: Set<Text>,
    /// Tuple indices that have been moved out (for tuple partial move tracking)
    /// When a tuple element is moved, the tuple is partially moved and cannot be used as a whole
    moved_indices: Set<usize>,
}

#[derive(Debug, Clone)]
struct LoopReplacement {
    name: Text,
    declaration: Span,
    depth: usize,
    moved: bool,
}

/// Outer bindings temporarily hidden by a match arm's own pattern names.
#[derive(Clone)]
pub(crate) struct PatternScope {
    hidden: Map<Text, Maybe<AffineBinding>>,
    pre_loop_bindings: Map<Text, Span>,
    linear_exempt: Set<Text>,
}

impl AffineTracker {
    pub(crate) fn enter_pattern_scope(&mut self, names: impl Iterator<Item = Text>) -> PatternScope {
        let mut scope = PatternScope {
            hidden: Map::new(),
            pre_loop_bindings: self.pre_loop_bindings.clone(),
            linear_exempt: self.linear_exempt.clone(),
        };
        for name in names {
            if !scope.hidden.contains_key(&name) {
                scope.hidden.insert(name.clone(), self.bindings.remove(&name));
                self.pre_loop_bindings.remove(&name);
                self.linear_exempt.remove(&name);
            }
        }
        scope
    }

    pub(crate) fn exit_pattern_scope(&mut self, scope: PatternScope, end: Span) -> List<TypeError> {
        let mut errors = List::new();
        for (name, hidden) in scope.hidden {
            if let Some(binding) = self.bindings.remove(&name) {
                if binding.resource_kind == ResourceKind::Linear && !binding.definitely_consumed {
                    errors.push(TypeError::LinearNotConsumed {
                        name: name.clone(), binding_span: binding.binding_span, scope_end: end,
                    });
                }
            }
            if let Some(binding) = hidden { self.bindings.insert(name, binding); }
        }
        self.pre_loop_bindings = scope.pre_loop_bindings;
        self.linear_exempt = scope.linear_exempt;
        errors
    }

    pub(crate) fn enter_lexical_scope(&mut self) {
        self.lexical_shadows.push(LexicalScope::default());
    }

    pub(crate) fn exit_lexical_scope(&mut self) {
        if let Some(frame) = self.lexical_shadows.pop() {
            self.finish_bindings(frame.inferred);
            for (name, previous) in frame.hidden {
                if self.bindings.get(&name).is_some_and(|binding| {
                    binding.resource_kind == ResourceKind::Linear && !binding.definitely_consumed
                }) {
                    continue;
                }
                self.bindings.insert(name, previous);
            }
        }
    }

    fn save_lexical_shadow(&mut self, name: &Text, previous: AffineBinding) {
        let Some(frame) = self.lexical_shadows.last_mut() else { return; };
        if let Some(index) = previous.inferred_input && frame.inferred.contains(&index) {
            // A rebinding in the same frame ends the earlier local. It must
            // not reappear after leaving that frame.
            if !previous.definitely_consumed && let Some(inputs) = &mut self.inferred_inputs {
                let pending = &mut inputs[index];
                pending.unconsumed.get_or_insert(pending.end);
            }
            return;
        }
        if !frame.hidden.contains_key(name) {
            frame.hidden.insert(name.clone(), previous);
        }
    }

    /// Create a new affine tracker
    pub fn new() -> Self {
        Self {
            bindings: Map::new(),
            resource_disciplines: Map::new(),
            outer_loops: List::new(),
            replacements: List::new(),
            residual_targets: List::new(),
            leaving_depth: 0,
            pre_loop_bindings: Map::new(),
            linear_exempt: Set::new(),
            lexical_shadows: List::new(),
            inferred_inputs: None,
        }
    }

    /// Create a new affine tracker with stdlib types pre-registered.
    ///
    /// This is the recommended constructor for production use. It automatically
    /// registers heap-allocated stdlib types (Text, List, Map, etc.) as affine,
    /// eliminating the need for users to know which types are move-only.
    ///
    /// Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 2 (Implicit Affine для stdlib)
    ///
    /// # Example
    /// ```rust,ignore
    /// let tracker = AffineTracker::with_core();
    /// assert!(tracker.is_affine_type("Text"));
    /// assert!(tracker.is_affine_type("List"));
    /// ```
    pub fn with_core() -> Self {
        // No hardcoded stdlib types. All affine types are discovered from
        // `type affine` declarations in source code (user or core/ stdlib).
        Self::new()
    }

    /// Create a new scope-local affine tracker
    ///
    /// This creates a fresh tracker with empty bindings but preserves
    /// the set of registered affine and linear types. Used when entering a new
    /// function scope where outer variable bindings are not accessible.
    pub fn new_scope(&self) -> Self {
        Self {
            bindings: Map::new(),
            resource_disciplines: self.resource_disciplines.clone(),
            outer_loops: List::new(),
            replacements: List::new(),
            residual_targets: List::new(),
            leaving_depth: 0,
            pre_loop_bindings: Map::new(),
            linear_exempt: Set::new(),
            lexical_shadows: List::new(),
            inferred_inputs: None,
        }
    }

    /// Register a type as affine (at most once)
    pub fn register_affine_type(&mut self, type_name: impl Into<Text>) {
        let type_name = type_name.into();
        // Aggregate propagation adds a constraint; it must not weaken an
        // already linear declaration (including @must_consume).
        if self.resource_discipline(type_name.as_str()) != verum_common::ResourceDiscipline::Linear {
            self.register_resource_discipline(type_name, verum_common::ResourceDiscipline::Affine);
        }
    }

    /// Register a type as linear (exactly once)
    ///
    /// Linear types must be consumed exactly once. Unused linear values
    /// cause a compile-time error.
    ///
    /// Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 6 (Linear Types)
    pub fn register_linear_type(&mut self, type_name: impl Into<Text>) {
        self.register_resource_discipline(type_name, verum_common::ResourceDiscipline::Linear);
    }

    /// Check if a type is linear
    pub fn is_linear_type(&self, type_name: &str) -> bool {
        self.resource_discipline(type_name) == verum_common::ResourceDiscipline::Linear
    }

    /// Register only the discipline supplied by a resolved declaration.
    pub fn register_resource_discipline(
        &mut self,
        type_name: impl Into<Text>,
        discipline: verum_common::ResourceDiscipline,
    ) {
        self.resource_disciplines.insert(type_name.into(), discipline);
    }

    pub fn resource_discipline(&self, type_name: &str) -> verum_common::ResourceDiscipline {
        self.resource_disciplines.get(&Text::from(type_name)).copied().unwrap_or_default()
    }

    /// Existing diagnostics retain their permissive handling of missing facts.
    /// Runtime ownership consumers must read resource_discipline instead; this
    /// legacy Copy spelling describes usage, not a duplication capability.
    pub fn get_resource_kind(&self, type_name: &str) -> ResourceKind {
        match self.resource_discipline(type_name) {
            verum_common::ResourceDiscipline::Linear => ResourceKind::Linear,
            verum_common::ResourceDiscipline::Affine => ResourceKind::Affine,
            _ => ResourceKind::Copy,
        }
    }

    // REMOVED: register_stdlib_affine_types()
    // ARCHITECTURAL PRINCIPLE: The compiler must NEVER hardcode knowledge of stdlib types.
    // All affine types are discovered through `type affine` declarations in source code.
    // See project development guidelines for details.

    /// Check if a type is affine (at most once)
    pub fn is_affine_type(&self, type_name: &str) -> bool {
        self.resource_discipline(type_name) == verum_common::ResourceDiscipline::Affine
    }

    /// Check if a variable binding is tracked as affine (at-most-once usage)
    pub fn is_affine_binding(&self, name: &str) -> bool {
        self.affine_binding_type(name).is_some()
    }

    pub(crate) fn affine_binding_type(&self, name: &str) -> Maybe<&Type> {
        self.bindings.get(&Text::from(name))
            .filter(|binding| binding.resource_kind.is_at_most_once())
            .map(|binding| &binding.ty)
    }

    /// A move on only one path precludes later reads, but cannot certify
    /// that this particular operand received the original loan.
    pub(crate) fn transferred_at(&self, name: &str, site: Span) -> bool {
        !site.is_empty() && self.bindings.get(&Text::from(name)).is_some_and(|binding| {
            binding.definitely_consumed && binding.first_use == Some(site)
        })
    }

    /// Check if a type is affine or linear (at-most-once semantics)
    pub fn is_type_affine(&self, ty: &Type) -> bool {
        self.get_type_resource_kind(ty).is_at_most_once()
    }

    /// Check if a type is linear (exactly-once semantics)
    pub fn is_type_linear(&self, ty: &Type) -> bool {
        self.get_type_resource_kind(ty).is_exactly_once()
    }

    /// Get the resource kind for a Type
    pub fn get_type_resource_kind(&self, ty: &Type) -> ResourceKind {
        match ty {
            Type::Named { path, .. } => {
                // Resolved nominal paths carry the declaring owner. A sibling
                // with the same leaf does not inherit this declaration's mode.
                let parts: Option<List<&str>> = path
                    .segments
                    .iter()
                    .map(|segment| match segment {
                        verum_ast::ty::PathSegment::Name(name) => Some(name.name.as_str()),
                        _ => None,
                    })
                    .collect();
                parts
                    .map(|parts| self.get_resource_kind(parts.join(".").as_str()))
                    .unwrap_or(ResourceKind::Copy)
            }
            Type::Generic { name, .. } => self.get_resource_kind(name.as_str()),
            _ => ResourceKind::Copy,
        }
    }

    /// Bind an affine or linear value
    ///
    /// Automatically determines resource kind from the type.
    pub fn bind(&mut self, name: impl Into<Text>, ty: Type, span: Span) {
        let name = name.into();
        let resource_kind = self.get_type_resource_kind(&ty);
        if crate::env_flag_set!("VERUM_TRACE_AFFINE") {
            eprintln!(
                "[affine] bind '{}' kind={:?} ty={}",
                name, resource_kind, ty
            );
        }

        // Only track affine or linear types; rebinding an existing name to a
        // non-affine type shadows any outer consumed affine binding cleanly.
        if resource_kind.is_at_most_once() {
            if let Some(previous) = self.bindings.get(&name).cloned() {
                self.save_lexical_shadow(&name, previous);
            }
            self.bindings.insert(
                name,
                AffineBinding {
                    ty,
                    resource_kind,
                    binding_span: span,
                    inferred_input: None,
                    first_use: None,
                    is_consumed: false,
                    definitely_consumed: false,
                    moved_fields: Set::new(),
                    moved_indices: Set::new(),
                },
            );
        } else if let Some(previous) = self.bindings.remove(&name) {
            self.save_lexical_shadow(&name, previous);
        }
    }

    /// Bind a value with explicit resource kind
    ///
    /// Used for containers or when resource kind is known.
    pub fn bind_with_kind(
        &mut self,
        name: impl Into<Text>,
        ty: Type,
        resource_kind: ResourceKind,
        span: Span,
    ) {
        let name = name.into();
        if resource_kind.is_at_most_once() {
            if let Some(previous) = self.bindings.get(&name).cloned() {
                self.save_lexical_shadow(&name, previous);
            }
            self.bindings.insert(
                name,
                AffineBinding {
                    ty,
                    resource_kind,
                    binding_span: span,
                    inferred_input: None,
                    first_use: None,
                    is_consumed: false,
                    definitely_consumed: false,
                    moved_fields: Set::new(),
                    moved_indices: Set::new(),
                },
            );
        } else if let Some(previous) = self.bindings.remove(&name) {
            self.save_lexical_shadow(&name, previous);
        }
    }

    /// Bind a value that contains affine fields (for partial move tracking)
    /// This is called by the type checker which handles cycle detection
    pub fn bind_container(&mut self, name: impl Into<Text>, ty: Type, span: Span) {
        let name = name.into();
        if let Some(previous) = self.bindings.get(&name).cloned() {
            self.save_lexical_shadow(&name, previous);
        }
        // Trust the caller (type checker) to only call this for types containing affine fields
        // Default to Affine for containers
        self.bindings.insert(
            name,
            AffineBinding {
                ty,
                resource_kind: ResourceKind::Affine,
                binding_span: span,
                inferred_input: None,
                first_use: None,
                is_consumed: false,
                    definitely_consumed: false,
                moved_fields: Set::new(),
                moved_indices: Set::new(),
            },
        );
    }

    /// Enter a loop context
    ///
    /// Records all current bindings as "pre-loop" so we can detect
    /// when affine values from outer scope are used inside the loop.
    pub fn enter_loop(&mut self) {
        let visible = self
            .bindings
            .iter()
            .map(|(name, binding)| (name.clone(), binding.binding_span))
            .collect();
        self.outer_loops
            .push(std::mem::replace(&mut self.pre_loop_bindings, visible));
    }

    /// Restore the enclosing loop's entry when leaving a nested loop.
    pub fn exit_loop(&mut self) {
        if let Some(previous) = self.outer_loops.pop() {
            self.pre_loop_bindings = previous;
        }
    }

    /// Whether checking a repeated body.
    pub fn in_loop(&self) -> bool {
        !self.outer_loops.is_empty()
    }

    /// The destination is a particular lexical binding. Its current value may
    /// be moved while evaluating a store that restores it before repetition.
    pub(crate) fn begin_replacement(&mut self, name: &Text) -> bool {
        let Some(binding) = self.bindings.get(name) else {
            return false;
        };
        if self.pre_loop_bindings.get(name) != Some(&binding.binding_span) {
            return false;
        }
        self.replacements.push(LoopReplacement {
            name: name.clone(),
            declaration: binding.binding_span,
            depth: self.outer_loops.len(),
            moved: false,
        });
        true
    }

    pub(crate) fn end_replacement(&mut self) {
        self.replacements.pop();
    }

    fn check_skipped_stores<'a>(
        mut stores: impl Iterator<Item = &'a LoopReplacement>,
        span: Span,
    ) -> Result<(), TypeError> {
        if let Some(store) = stores.find(|store| store.moved) {
            return Err(TypeError::AffineValueInLoop {
                name: store.name.clone(),
                binding_span: store.declaration,
                use_span: span,
            });
        }
        Ok(())
    }

    pub(crate) fn check_loop_jump(&self, labelled: bool, span: Span) -> Result<(), TypeError> {
        let depth = self.outer_loops.len();
        Self::check_skipped_stores(
            self.replacements
                .iter()
                .filter(|store| labelled || store.depth >= depth),
            span,
        )
    }

    pub(crate) fn enter_residual_target(&mut self) {
        self.residual_targets.push(self.replacements.len());
    }

    pub(crate) fn exit_residual_target(&mut self) {
        self.residual_targets.pop();
    }

    pub(crate) fn check_residual_exit(&self, span: Span) -> Result<(), TypeError> {
        if let Some(&first) = self.residual_targets.last() {
            Self::check_skipped_stores(self.replacements.iter().skip(first), span)?;
        }
        Ok(())
    }

    fn loop_forbids_move(&mut self, name: &str) -> bool {
        if !self.in_loop() {
            return false;
        }
        let name = Text::from(name);
        let Some(declaration) = self.pre_loop_bindings.get(&name) else {
            return false;
        };
        if !self
            .bindings
            .get(&name)
            .is_some_and(|binding| binding.binding_span == *declaration)
        {
            return false;
        }
        let depth = self.outer_loops.len();
        if let Some(pending) = self.replacements.iter_mut().rev().find(|pending| {
            pending.name == name && pending.declaration == *declaration && pending.depth == depth
        }) {
            pending.moved = true;
            return false;
        }
        self.loop_can_iterate()
    }

    /// Only a completed store establishes a fresh whole value at the place.
    pub(crate) fn reinitialize_value(
        &mut self,
        name: &Text,
        initialized: bool,
        store: Span,
    ) -> Result<(), TypeError> {
        if let Some(binding) = self.bindings.get_mut(name) {
            if initialized
                && binding.resource_kind == ResourceKind::Linear
                && !binding.definitely_consumed
            {
                return Err(TypeError::LinearNotConsumed {
                    name: name.clone(),
                    binding_span: binding.binding_span,
                    scope_end: store,
                });
            }
            binding.is_consumed = false;
            binding.definitely_consumed = false;
            binding.first_use = None;
            binding.moved_fields.clear();
            binding.moved_indices.clear();
        }
        Ok(())
    }

    /// Enter a region the enclosing loop cannot iterate out of.
    ///
    /// The loop restriction below exists because a loop MIGHT run twice,
    /// and an affine value consumed on the first pass would be consumed
    /// again on the second. That reasoning does not apply when the
    /// consuming path leaves: a block whose own top level carries an
    /// unconditional `return` reaches the loop's back-edge from nowhere
    /// inside it — statements before the return exit the function,
    /// statements after it are unreachable.
    ///
    /// Without this, a correct program is refused and the author is
    /// asked to restructure working control flow to satisfy an
    /// approximation, which is the opposite of what an affine type is
    /// for (T0915):
    ///
    /// ```text
    /// loop {
    ///     if i >= n { return take(t); }   // E302, and `t` is moved once
    ///     i = i + 1;
    /// }
    /// ```
    ///
    /// DELIBERATELY NARROW. `break` is not treated as leaving: it exits
    /// only the innermost loop, so under nesting the outer one can still
    /// iterate and consume again. Widening it needs the loop identity,
    /// not just the depth, and no measured case asks for it yet.
    pub fn enter_leaving_region(&mut self) {
        self.leaving_depth += 1;
    }

    /// Leave the region entered by `enter_leaving_region`.
    pub fn exit_leaving_region(&mut self) {
        self.leaving_depth = self.leaving_depth.saturating_sub(1);
    }

    /// Is the enclosing loop's back-edge reachable from here?
    fn loop_can_iterate(&self) -> bool {
        self.in_loop() && self.leaving_depth == 0
    }

    /// Record a use of an affine value
    ///
    /// Returns an error if the value was already consumed.
    /// Also returns an error if the value is from outer scope and we're in a loop.
    /// Also returns an error if any field has been moved out (partial move).
    pub fn use_value(&mut self, name: &str, span: Span) -> Result<(), TypeError> {
        let result = self.use_value_now(name, span);
        self.check_input_use(name, result)
    }

    fn use_value_now(&mut self, name: &str, span: Span) -> Result<(), TypeError> {
        if crate::env_flag_set!("VERUM_TRACE_AFFINE") {
            eprintln!(
                "[affine] use '{}' tracked={} consumed={:?}",
                name,
                self.bindings.contains_key(&Text::from(name)),
                self.bindings.get(&Text::from(name)).map(|b| b.is_consumed)
            );
        }
        let loop_forbids_move = self.loop_forbids_move(name);
        if let Some(binding) = self.bindings.get_mut(&Text::from(name)) {
            if binding.is_consumed {
                // Value already consumed
                return Err(TypeError::MovedValueUsed {
                    name: name.to_text(),
                    moved_at: binding.first_use.unwrap_or(binding.binding_span),
                    used_at: span,
                });
            }

            // Check for partial move - if any field has been moved out, the whole struct
            // cannot be used as a value anymore
            if let Some(moved_field) = binding.moved_fields.iter().next().cloned() {
                return Err(TypeError::PartiallyMovedValue {
                    name: name.to_text(),
                    moved_field,
                    moved_at: binding.first_use.unwrap_or(binding.binding_span),
                    used_at: span,
                });
            }

            // Check for tuple partial move - if any tuple index has been moved out
            if let Some(&moved_index) = binding.moved_indices.iter().next() {
                return Err(TypeError::PartiallyMovedValue {
                    name: name.to_text(),
                    moved_field: Text::from(format!(".{}", moved_index)),
                    moved_at: binding.first_use.unwrap_or(binding.binding_span),
                    used_at: span,
                });
            }

            // Only apply move semantics to affine/linear types.
            // Copy types can be used any number of times.
            // Memory model: three-tier references (&T managed, &checked T verified, &unsafe T raw) with CBGR runtime checking — #copy-vs-affine-semantics
            if binding.resource_kind.allows_multiple_use() {
                // Copy type — allow unlimited use, just track first use
                if binding.first_use.is_none() {
                    binding.first_use = Some(span);
                }
                return Ok(());
            }

            // Check for use of outer-scope affine value in loop
            // This is an error because the loop might execute multiple times
            if loop_forbids_move {
                return Err(TypeError::AffineValueInLoop {
                    name: name.to_text(),
                    binding_span: binding.binding_span,
                    use_span: span,
                });
            }

            // Mark as consumed on first use (move semantics for affine/linear)
            binding.first_use = Some(span);
            binding.is_consumed = true;
            // A consumption on the straight-line path is both MAY and MUST:
            // every execution that gets here goes through it. The two bits
            // only come apart where the paths do — see `merge_alternatives`.
            binding.definitely_consumed = true;
        }
        Ok(())
    }

    /// A projection may traverse a record with a moved sibling. Borrowing or
    /// transferring the resulting field requires its complete subtree to be available.
    pub fn check_field_available(
        &self,
        root: &str,
        projection: &str,
        traversing: bool,
        span: Span,
    ) -> Result<(), TypeError> {
        let result = self.check_field_available_now(root, projection, traversing, span);
        self.check_input_use(root, result)
    }

    fn check_field_available_now(
        &self,
        root: &str,
        projection: &str,
        traversing: bool,
        span: Span,
    ) -> Result<(), TypeError> {
        let Some(binding) = self.bindings.get(&Text::from(root)) else { return Ok(()) };
        let moved_at = binding.first_use.unwrap_or(binding.binding_span);
        if binding.is_consumed {
            return Err(TypeError::MovedValueUsed { name: root.into(), moved_at, used_at: span });
        }
        if let Some(moved) = binding.moved_fields.iter().find(|moved|
            Self::contains_projection(moved, projection)
                || (!traversing && Self::contains_projection(projection, moved))
        ) {
            return Err(TypeError::PartiallyMovedValue {
                name: root.into(), moved_field: moved.clone(), moved_at, used_at: span,
            });
        }
        Ok(())
    }

    fn contains_projection(parent: &str, child: &str) -> bool {
        child.strip_prefix(parent).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    }

    /// Record a use of a field from a struct containing affine values
    ///
    /// This is called when accessing `container.field` where `field` is an affine type.
    /// The field is marked as moved, preventing subsequent use of the whole struct.
    pub fn use_field_value(
        &mut self,
        var_name: &str,
        field_name: &str,
        span: Span,
    ) -> Result<(), TypeError> {
        let result = self.use_field_value_now(var_name, field_name, span);
        self.check_input_use(var_name, result)
    }

    fn use_field_value_now(
        &mut self,
        var_name: &str,
        field_name: &str,
        span: Span,
    ) -> Result<(), TypeError> {
        let loop_forbids_move = self.loop_forbids_move(var_name);
        if let Some(binding) = self.bindings.get_mut(&Text::from(var_name)) {
            // Check if the whole struct has been consumed
            if binding.is_consumed {
                return Err(TypeError::MovedValueUsed {
                    name: var_name.to_text(),
                    moved_at: binding.first_use.unwrap_or(binding.binding_span),
                    used_at: span,
                });
            }

            // Check if this specific field has already been moved
            if binding.moved_fields.contains(&Text::from(field_name)) {
                return Err(TypeError::MovedValueUsed {
                    name: format!("{}.{}", var_name, field_name).to_text(),
                    moved_at: binding.first_use.unwrap_or(binding.binding_span),
                    used_at: span,
                });
            }

            // Check for use in loop
            if loop_forbids_move {
                return Err(TypeError::AffineValueInLoop {
                    name: format!("{}.{}", var_name, field_name).to_text(),
                    binding_span: binding.binding_span,
                    use_span: span,
                });
            }

            // Mark the field as moved and record the span
            binding.moved_fields.insert(Text::from(field_name));
            if binding.first_use.is_none() {
                binding.first_use = Some(span);
            }
        }
        Ok(())
    }

    /// Check if using a non-affine field from a partially moved struct is allowed
    ///
    /// Returns true if the access is to a non-moved, non-affine field.
    pub fn can_access_field(&self, var_name: &str, field_name: &str) -> bool {
        self.check_field_available(var_name, field_name, false, Span::default()).is_ok()
    }

    /// Reinitialize a field that was previously moved out
    ///
    /// This is called when a moved field is reassigned, making the struct "whole" again.
    /// After reinitialization, the field can be accessed again and the struct can be
    /// used as a whole (if no other fields are still moved).
    ///
    /// # Example
    ///
    /// ```verum
    /// let mut container = Container { resource: Resource { id: 42 }, name: "test" };
    /// let old_res = container.resource; // Move out affine field
    /// container.resource = Resource { id: 99 }; // Reinitialize - struct is whole again
    /// let whole = container; // Now valid!
    /// ```
    pub fn reinitialize_field(&mut self, var_name: &str, field_name: &str) {
        if let Some(binding) = self.bindings.get_mut(&Text::from(var_name)) {
            // Remove the field from moved_fields set
            binding.moved_fields.retain(|moved| !Self::contains_projection(field_name, moved));

            // If no more moved fields, clear the first_use span since struct is whole again
            // (but only if the struct wasn't fully consumed)
            if binding.moved_fields.is_empty() && !binding.is_consumed {
                // Note: We don't clear first_use because the struct was still partially moved
                // at some point. This is for tracking purposes only.
            }
        }
    }

    /// Check if a struct has any moved fields (is partially moved)
    pub fn has_moved_fields(&self, var_name: &str) -> bool {
        if let Some(binding) = self.bindings.get(&Text::from(var_name)) {
            !binding.moved_fields.is_empty()
        } else {
            false
        }
    }

    // ==================== TUPLE INDEX TRACKING ====================

    /// Record a use of a tuple element from a tuple containing affine values
    ///
    /// This is called when accessing `tuple.N` where the element at index N is an affine type.
    /// The index is marked as moved, preventing subsequent use of the whole tuple.
    pub fn use_index_value(
        &mut self,
        var_name: &str,
        index: usize,
        span: Span,
    ) -> Result<(), TypeError> {
        let result = self.use_index_value_now(var_name, index, span);
        self.check_input_use(var_name, result)
    }

    fn use_index_value_now(
        &mut self,
        var_name: &str,
        index: usize,
        span: Span,
    ) -> Result<(), TypeError> {
        let loop_forbids_move = self.loop_forbids_move(var_name);
        if let Some(binding) = self.bindings.get_mut(&Text::from(var_name)) {
            // Check if the whole tuple has been consumed
            if binding.is_consumed {
                return Err(TypeError::MovedValueUsed {
                    name: var_name.to_text(),
                    moved_at: binding.first_use.unwrap_or(binding.binding_span),
                    used_at: span,
                });
            }

            // Check if this specific index has already been moved
            if binding.moved_indices.contains(&index) {
                return Err(TypeError::MovedValueUsed {
                    name: format!("{}.{}", var_name, index).to_text(),
                    moved_at: binding.first_use.unwrap_or(binding.binding_span),
                    used_at: span,
                });
            }

            // Check for use in loop
            if loop_forbids_move {
                return Err(TypeError::AffineValueInLoop {
                    name: format!("{}.{}", var_name, index).to_text(),
                    binding_span: binding.binding_span,
                    use_span: span,
                });
            }

            // Mark the index as moved and record the span
            binding.moved_indices.insert(index);
            if binding.first_use.is_none() {
                binding.first_use = Some(span);
            }
        }
        Ok(())
    }

    /// Check if using a non-affine tuple element from a partially moved tuple is allowed
    ///
    /// Returns true if the access is to a non-moved, non-affine element.
    pub fn can_access_index(&self, var_name: &str, index: usize) -> bool {
        if let Some(binding) = self.bindings.get(&Text::from(var_name)) {
            // If whole tuple is consumed, cannot access any element
            if binding.is_consumed {
                return false;
            }
            // Can access if this specific index wasn't moved
            !binding.moved_indices.contains(&index)
        } else {
            // Not tracked - assume allowed
            true
        }
    }

    /// Reinitialize a tuple element that was previously moved out
    ///
    /// This is called when a moved tuple element is reassigned.
    pub fn reinitialize_index(&mut self, var_name: &str, index: usize) {
        if let Some(binding) = self.bindings.get_mut(&Text::from(var_name)) {
            binding.moved_indices.remove(&index);
        }
    }

    /// Check if a tuple has any moved indices (is partially moved)
    pub fn has_moved_indices(&self, var_name: &str) -> bool {
        if let Some(binding) = self.bindings.get(&Text::from(var_name)) {
            !binding.moved_indices.is_empty()
        } else {
            false
        }
    }

    /// Borrow an affine value (does not consume)
    ///
    /// Allowed for immutable borrows that don't move the value.
    pub fn borrow_value(&mut self, name: &str, _span: Span) -> Result<(), TypeError> {
        let result = self.borrow_value_now(name, _span);
        self.check_input_use(name, result)
    }

    fn borrow_value_now(&mut self, name: &str, _span: Span) -> Result<(), TypeError> {
        if crate::env_flag_set!("VERUM_TRACE_AFFINE") {
            eprintln!(
                "[affine] borrow '{}' tracked={} consumed={:?}",
                name,
                self.bindings.contains_key(&Text::from(name)),
                self.bindings.get(&Text::from(name)).map(|b| b.is_consumed)
            );
        }
        // Borrowing is allowed as long as the value wasn't consumed
        if let Some(binding) = self.bindings.get(&Text::from(name))
            && binding.is_consumed
        {
            return Err(TypeError::MovedValueUsed {
                name: name.to_text(),
                moved_at: binding.first_use.unwrap_or(binding.binding_span),
                used_at: _span,
            });
        }
        Ok(())
    }

    /// Remove a binding (e.g., when leaving scope)
    ///
    /// This triggers cleanup for unconsumed affine values.
    pub fn unbind(&mut self, name: &str) -> Maybe<bool> {
        self.bindings
            .remove(&Text::from(name))
            .map(|b| b.is_consumed)
    }

    /// Check for unconsumed linear values at scope end.
    ///
    /// Linear values must be consumed exactly once. This method returns errors
    /// for any linear values that were not consumed when leaving scope.
    ///
    /// Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 6 (Linear Types)
    ///
    /// # Arguments
    /// * `scope_end` - The span representing the end of the scope
    ///
    /// # Returns
    /// A list of errors for each unconsumed linear value
    /// Declare which names this scope's exactly-once obligation skips.
    /// See `linear_exempt`.
    pub fn set_linear_exempt(&mut self, names: Set<Text>) {
        self.linear_exempt = names;
    }

    pub fn check_linear_consumed(&self, scope_end: Span) -> List<TypeError> {
        self.bindings
            .iter()
            // `linear` is EXACTLY once, so the question is whether every
            // path consumed it — the MUST bit, not the MAY bit. They are
            // the same everywhere except after a branching construct.
            .filter(|(name, b)| {
                b.resource_kind == ResourceKind::Linear
                    && !b.definitely_consumed
                    && !self.linear_exempt.contains(*name)
            })
            .map(|(name, b)| TypeError::LinearNotConsumed {
                name: name.clone(),
                binding_span: b.binding_span,
                scope_end,
            })
            .collect()
    }

    /// Check if a binding is linear
    pub fn is_binding_linear(&self, name: &str) -> bool {
        self.bindings
            .get(&Text::from(name))
            .map(|b| b.resource_kind == ResourceKind::Linear)
            .unwrap_or(false)
    }

    /// Get the resource kind of a binding
    pub fn get_binding_resource_kind(&self, name: &str) -> Option<ResourceKind> {
        self.bindings
            .get(&Text::from(name))
            .map(|b| b.resource_kind)
    }

    /// Check if a value exists and is still available (not consumed)
    pub fn is_available(&self, name: &str) -> bool {
        self.bindings
            .get(&Text::from(name))
            .map(|b| !b.is_consumed)
            .unwrap_or(false)
    }

    /// Create a new scope (copy current bindings)
    pub fn enter_scope(&self) -> Self {
        self.clone()
    }

    /// Merge one alternative branch into `self`, treating the two as
    /// mutually exclusive paths through the same construct.
    ///
    /// Both lattices move, in opposite directions: a value is MAY-consumed
    /// if either path consumed it (so a later use is refused), and
    /// MUST-consumed only if both did (so a `linear` binding is satisfied).
    pub fn merge_branch(&mut self, other: &AffineTracker) {
        for (store, alternative) in self.replacements.iter_mut().zip(&other.replacements) {
            store.moved |= alternative.moved;
        }
        for (name, binding) in self.bindings.iter_mut() {
            let (other_may, other_must) = match other.bindings.get(name) {
                Some(b) => (b.is_consumed, b.definitely_consumed),
                // A path that does not know the binding did not consume it.
                None => (false, false),
            };
            binding.is_consumed |= other_may;
            binding.definitely_consumed &= other_must;
        }
    }

    // ------------------------------------------------------------------
    // Branching constructs: arms are ALTERNATIVES, not a sequence
    // ------------------------------------------------------------------

    /// Take the consumption state of every binding.
    ///
    /// Taken once before the arms of a `match` or the branches of an
    /// `if`/`else`, then handed back to each arm through
    /// `restore_alternatives`, so an arm starts from the state that held
    /// AT the construct rather than the state its sibling left behind.
    #[must_use]
    pub fn snapshot_alternatives(&self) -> AffineAlternatives {
        let mut states = Map::new();
        for (name, b) in self.bindings.iter() {
            states.insert(
                name.clone(),
                ConsumptionState {
                    is_consumed: b.is_consumed,
                    definitely_consumed: b.definitely_consumed,
                    first_use: b.first_use,
                    moved_fields: b.moved_fields.clone(),
                    moved_indices: b.moved_indices.clone(),
                },
            );
        }
        let moved_replacements = self.replacements.iter().map(|store| store.moved).collect();
        AffineAlternatives { states, moved_replacements }
    }

    /// Put the bindings back to a snapshot, so the next alternative starts
    /// where the construct did. Bindings introduced since the snapshot —
    /// an arm's own pattern variables — are left alone; they are out of
    /// scope by the time the merge runs.
    pub fn restore_alternatives(&mut self, at: &AffineAlternatives) {
        for (store, &moved) in self.replacements.iter_mut().zip(&at.moved_replacements) {
            store.moved = moved;
        }
        if crate::env_flag_set!("VERUM_TRACE_AFFINE") {
            eprintln!("[affine] restore {} states", at.states.len());
        }
        for (name, s) in at.states.iter() {
            if let Some(b) = self.bindings.get_mut(name) {
                b.is_consumed = s.is_consumed;
                b.definitely_consumed = s.definitely_consumed;
                b.first_use = s.first_use;
                b.moved_fields = s.moved_fields.clone();
                b.moved_indices = s.moved_indices.clone();
            }
        }
    }

    /// Fold the alternatives back together.
    ///
    /// `branches` holds one snapshot per alternative, each taken AFTER
    /// that alternative ran. Exactly one of them happens, so:
    ///
    /// * MAY-consumed is their UNION — a value gone on any path is gone,
    ///   and a use after the construct must be refused. This is what
    ///   keeps the fix from being a hole.
    /// * MUST-consumed is their INTERSECTION — a `linear` binding is
    ///   satisfied only if no path can leave it unconsumed.
    ///
    /// The `moved_fields` / `moved_indices` sets follow the MAY direction
    /// for the same reason.
    pub fn merge_alternatives(&mut self, branches: &[AffineAlternatives]) {
        if branches.is_empty() {
            return;
        }
        for (index, store) in self.replacements.iter_mut().enumerate() {
            store.moved = branches.iter().any(|branch| {
                branch.moved_replacements.get(index).copied().unwrap_or(store.moved)
            });
        }
        for (name, b) in self.bindings.iter_mut() {
            let mut may = false;
            let mut must = true;
            let mut first_use: Option<Span> = None;
            let mut moved_fields: Set<Text> = Set::new();
            let mut moved_indices: Set<usize> = Set::new();
            for branch in branches {
                match branch.states.get(name) {
                    Some(s) => {
                        may |= s.is_consumed;
                        must &= s.definitely_consumed;
                        if first_use.is_none() {
                            first_use = s.first_use;
                        }
                        for f in s.moved_fields.iter() {
                            moved_fields.insert(f.clone());
                        }
                        for i in s.moved_indices.iter() {
                            moved_indices.insert(*i);
                        }
                    }
                    // A binding the branch never saw is one it never
                    // consumed: neutral for MAY, fatal for MUST.
                    None => must = false,
                }
            }
            b.is_consumed = may;
            b.definitely_consumed = must;
            if b.first_use.is_none() {
                b.first_use = first_use;
            }
            b.moved_fields = moved_fields;
            b.moved_indices = moved_indices;
        }
        if crate::env_flag_set!("VERUM_TRACE_AFFINE") {
            eprintln!(
                "[affine] merge {} alternatives -> {}",
                branches.len(),
                self.bindings
                    .iter()
                    .map(|(n, b)| format!("{}:may={},must={}", n, b.is_consumed, b.definitely_consumed))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
        }
    }
}

/// The consumption state of one binding, as an alternative path leaves it.
#[derive(Debug, Clone)]
struct ConsumptionState {
    is_consumed: bool,
    definitely_consumed: bool,
    first_use: Option<Span>,
    moved_fields: Set<Text>,
    moved_indices: Set<usize>,
}

/// The consumption state of every binding at one point in the walk.
///
/// This is the unit the branching constructs trade in: taken at the
/// construct, restored into each arm, and collected per arm for the
/// merge. See `AffineTracker::snapshot_alternatives`.
#[derive(Debug, Clone)]
pub struct AffineAlternatives {
    states: Map<Text, ConsumptionState>,
    moved_replacements: List<bool>,
}

impl Default for AffineTracker {
    fn default() -> Self {
        Self::new()
    }
}

/// Helper to check if a type declaration has a resource modifier (affine or linear).
///
/// Returns true if the modifier indicates at-most-once or exactly-once semantics.
pub fn check_resource_modifier(modifier: &Option<ResourceModifier>) -> bool {
    matches!(
        modifier,
        Some(ResourceModifier::Affine) | Some(ResourceModifier::Linear)
    )
}

/// Helper to check if a type declaration has a linear resource modifier.
///
/// Returns true only for exactly-once (linear) types.
pub fn check_linear_modifier(modifier: &Option<ResourceModifier>) -> bool {
    matches!(modifier, Some(ResourceModifier::Linear))
}

// Tests moved to tests/affine_module_tests.rs per project testing guidelines.
