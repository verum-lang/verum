//! Register allocator for VBC codegen.
//!
//! Uses a simple linear scan allocator that assigns virtual registers
//! to variables and temporaries. The register file is unlimited during
//! codegen; the final register count is stored in the function descriptor.
//!
//! # Register Layout
//!
//! ```text
//! r0..rN-1 : Function parameters (N = param count)
//! rN..rM-1 : Local variables
//! rM..rK-1 : Temporaries
//! ```

use crate::instruction::Reg;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use verum_common::Shared;

/// Marks the start of an observation interval for one lexical binding. Nested
/// code generation can open another interval without erasing the first.
pub(super) struct BindingObservation {
    reads: Shared<AtomicUsize>,
    start: usize,
}

impl BindingObservation {
    pub(super) fn was_observed(&self) -> bool {
        self.start == usize::MAX || self.reads.load(Ordering::Relaxed) != self.start
    }
}

impl RegisterInfo {
    fn observe_from_now(&mut self) -> BindingObservation {
        let reads = self.lookup_observer.get_or_insert_with(|| Shared::new(AtomicUsize::new(0)));
        BindingObservation { start: reads.load(Ordering::Relaxed), reads: reads.clone() }
    }

    fn observe_lookup(&self) {
        if let Some(reads) = &self.lookup_observer {
            let _ = reads.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1));
        }
    }
}

/// Maximum registers per function.
pub const MAX_REGISTERS: u16 = 16384;

/// Register allocator for VBC code generation.
///
/// Manages allocation of virtual registers for parameters, locals,
/// and temporaries within a function.
#[derive(Debug)]
pub struct RegisterAllocator {
    /// Next available register index.
    next_reg: u16,

    /// Map from variable names to registers.
    variables: HashMap<String, RegisterInfo>,

    /// Stack of scope boundaries for nested scopes.
    scope_stack: Vec<ScopeMarker>,

    /// Peak register usage (high water mark).
    peak_usage: u16,

    /// Free list for recycled temporaries.
    free_list: Vec<Reg>,
    /// A frame keeps the storage of a borrowed binding or temporary until return.
    pinned_referents: verum_common::Set<Reg>,

    /// Whether to recycle temporaries (optimization).
    recycle_temps: bool,

    /// AOT-only register→owner-type hints (FUNC-REGISTRY-QUALIFICATION-1).
    /// Populated by codegen where the receiver's static type is known but not
    /// recoverable from the bytecode alone (the for-loop `__for_iter` temp).
    /// Flushed into `FunctionDescriptor.register_type_hints` at descriptor
    /// build. Per-function-scoped via snapshot/restore/reset, exactly like
    /// `variables`, so nested-function compilation doesn't leak hints.
    type_hints: Vec<(u16, String)>,
    pub(super) value_uses: super::value_uses::ValueUseRecorder,
    pub(super) source_returns: super::formal_parameters::SourceReturnTypes,
    /// Source output of the most recently emitted Spawn in this function.
    pub(super) last_spawn_output: Option<(usize, Reg, crate::types::TypeRef)>,
    /// Parameters whose declared by-value call boundary established an owner.
    pub(super) parameter_owners: verum_common::Map<Reg, (verum_common::value_use::BindingId, crate::types::TypeRef)>,
    pub(super) callable_bound_signatures: HashMap<crate::types::TypeParamId, crate::types::TypeRef>,
    /// Live selections from tests of or-patterns in this function. The source
    /// node distinguishes expanded patterns with overlapping source spans.
    pub(super) or_pattern_choices: verum_common::Map<(verum_ast::Span, usize), Reg>,
    /// Outgoing handoffs match this body's completed parameter inventory.
    /// This private emission state is not an executable descriptor certificate.
    pub(super) emits_owned_parameter_calls: bool,
}

/// Information about a register binding.
#[derive(Debug, Clone)]
pub struct RegisterInfo {
    /// Declared C layout of an immutable local reborrowed from foreign record storage.
    pub(super) foreign_record_owner: Option<crate::types::TypeId>,
    /// Tracks observations of this exact binding across nested scopes and captures.
    lookup_observer: Option<Shared<AtomicUsize>>,
    /// Counter at the point this binding received an independently owned sum.
    return_owner_start: Option<usize>,
    /// Exact source declaration identity, local to this function body.
    pub binding_id: verum_common::value_use::BindingId,
    /// Owns a condition temporary or a field extracted after its last guard.
    pub(super) conditional_owner: bool,
    /// The allocated register.
    pub reg: Reg,

    /// Whether this binding is mutable.
    pub is_mutable: bool,

    /// Whether this binding has been initialized.
    ///
    /// `false` for `let x: T;` (no initializer) — allows one assignment
    /// as initialization even when `!is_mutable`. After the first assignment,
    /// this is set to `true`.
    pub is_initialized: bool,

    /// `true` for a binding declared without an initializer (`let x: T;`).
    ///
    /// Such bindings are routinely initialized once *per control-flow path*
    /// — e.g. assigned in both arms of an `if`/`else`, or in every `match`
    /// arm. Because codegen tracks `is_initialized` as a single flat flag
    /// (not branch-scoped), the first arm's assignment would flip it to
    /// `true` and the sibling arm's assignment would then be wrongly
    /// rejected as a mutation of an immutable. Deferred-init bindings are
    /// therefore exempt from the immutable-reassignment guard: the type is
    /// fixed at declaration, so multiple assignments across mutually
    /// exclusive paths are sound.
    pub declared_uninit: bool,

    /// A generic sum whose empty initializer acquired its type from later uses.
    /// Replacements must prove that same application at their own source site.
    pub(super) inferred_variant: bool,
    /// An unannotated empty List has a nominal owner but no element yet.
    pub(super) pending_list_element: Option<crate::types::TypeId>,
    /// Output witnessed by the spawn that initialized this immutable task binding.
    pub(super) task_output: Option<crate::types::TypeRef>,
    /// A direct graph producer can have no nominal source alias in scope.
    /// Its retained base type selects the copy after a checked projection.
    pub(super) glue_carrier: Option<crate::types::TypeRef>,
    /// A local type family erases its result, unlike a function declared
    /// to return Unit. Keep that distinction on the lexical binding.
    pub(super) type_family_arity: Option<usize>,
    /// Known only for an immutable, pure family containing one scalar type literal.
    pub(super) type_family_literal: Option<crate::types::TypeId>,

    /// Scope level where this was defined.
    pub scope_level: usize,

    /// Kind of binding.
    pub kind: RegisterKind,

    /// Mutable captures require indirect access. An owned scalar uses its
    /// accessor, while other cells access field zero of their carrier.
    pub is_cell: bool,
    pub(super) scalar_capture: Option<super::scalar_capture::ScalarCapture>,
    /// The owning register is cleared only on paths which install a capture cell.
    pub(super) unboxed_home: Option<Reg>,

    /// The source of a pattern view, when this binding has no independent owner.
    pub(super) pattern_alias: Option<PatternAlias>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PatternAlias {
    /// An explicit alias or reference pattern.
    Explicit,
    /// A value observed in the scrutinee. Its retained declaration describes
    /// the value, while the enclosing scrutinee keeps the drop obligation.
    Scrutinee,
}

/// Kind of register binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterKind {
    /// Function parameter.
    Parameter,
    /// Local variable.
    Local,
    /// Temporary value.
    Temporary,
    /// Captured variable (from closure).
    Captured,
}

/// Name-indexed receiver hints belong to the same lexical binding as its register.
#[derive(Debug, Clone)]
pub(super) struct ShadowedTypeHints {
    pub nominal: Option<String>,
    pub kind: Option<super::context::VarTypeKind>,
    pub reference: bool,
}

/// Marker for scope boundaries.
#[derive(Debug, Clone)]
struct ScopeMarker {
    nursery: Option<LexicalNursery>,
    /// Variables defined in this scope.
    scope_vars: Vec<String>,
    /// Shadowed variables that need to be restored on scope exit.
    /// Maps variable name to its previous RegisterInfo.
    shadowed_vars: Vec<(String, RegisterInfo, Option<ShadowedTypeHints>)>,
    shadowed_value_facts: verum_common::List<(Reg, super::value_uses::BindingFact)>,
}

/// A control transfer out of this scope must settle the tasks of this nursery.
#[derive(Debug, Clone)]
pub(super) struct LexicalNursery {
    pub handle: Reg,
    pub success: Reg,
    pub recover: verum_common::Text,
    pub handler_depth: u32,
}

impl Default for RegisterAllocator {
    fn default() -> Self {
        Self::new()
    }
}

impl RegisterAllocator {
    /// Creates a new register allocator.
    pub fn new() -> Self {
        Self {
            next_reg: 0,
            variables: HashMap::new(),
            scope_stack: vec![ScopeMarker {
                nursery: None,
                scope_vars: Vec::new(),
                shadowed_vars: Vec::new(),
                shadowed_value_facts: verum_common::List::new(),
            }],
            peak_usage: 0,
            free_list: Vec::new(),
            pinned_referents: Default::default(),
            recycle_temps: true,
            type_hints: Vec::new(),
            value_uses: Default::default(),
            source_returns: Default::default(),
            last_spawn_output: None,
            parameter_owners: Default::default(),
            callable_bound_signatures: HashMap::new(),
            or_pattern_choices: Default::default(),
            emits_owned_parameter_calls: false,
        }
    }

    /// Creates an allocator without temporary recycling.
    pub fn without_recycling() -> Self {
        let mut alloc = Self::new();
        alloc.recycle_temps = false;
        alloc
    }

    /// Allocates registers for function parameters.
    ///
    /// Parameters are allocated in order starting from r0.
    /// Each parameter is a tuple of (name, is_mutable).
    /// Returns the register assigned to each parameter.
    pub fn alloc_parameters(&mut self, params: &[(String, bool)]) -> Vec<Reg> {
        let mut regs = Vec::with_capacity(params.len());

        for (i, (name, is_mutable)) in params.iter().enumerate() {
            let reg = Reg(i as u16);
            let binding_id = self.value_uses.allocate(reg);
            self.variables.insert(
                name.clone(),
                RegisterInfo {
                    foreign_record_owner: None,
                    lookup_observer: None,
                    return_owner_start: None,
                    binding_id,
                    reg,
                    is_mutable: *is_mutable,
                    is_initialized: true,
                    declared_uninit: false,
                    inferred_variant: false,
                    pending_list_element: None,
                    task_output: None,
                    glue_carrier: None,
                    type_family_arity: None,
                    type_family_literal: None,
                    scope_level: 0,
                    kind: RegisterKind::Parameter,
                    conditional_owner: false,
                    is_cell: false,
                    scalar_capture: None,
                    unboxed_home: None,
                    pattern_alias: None,
                },
            );
            regs.push(reg);
        }

        self.next_reg = params.len() as u16;
        self.peak_usage = self.peak_usage.max(self.next_reg);

        regs
    }

    /// Allocates a register for a local variable.
    ///
    /// The variable is bound in the current scope. If a variable with the same
    /// name already exists (shadowing), the old binding is saved and will be
    /// restored when the scope exits.
    pub fn alloc_local(&mut self, name: &str, is_mutable: bool) -> Reg {
        self.alloc_local_with_hints(name, is_mutable, || None)
    }

    pub(super) fn alloc_local_with_hints(
        &mut self,
        name: &str,
        is_mutable: bool,
        hints: impl FnOnce() -> Option<ShadowedTypeHints>,
    ) -> Reg {
        let reg = self.alloc_fresh();
        let binding_id = self.value_uses.allocate(reg);
        let scope_level = self.scope_stack.len() - 1;

        // If this variable shadows an existing one, save the old binding
        if let Some(scope) = self.scope_stack.last_mut()
            && let Some(old_info) = self.variables.get(name)
        {
            if let Some(fact) = self.value_uses.active.get(&old_info.reg) {
                scope.shadowed_value_facts.push((old_info.reg, fact.clone()));
            }
            scope
                .shadowed_vars
                .push((name.to_string(), old_info.clone(), hints()));
        }

        self.variables.insert(
            name.to_string(),
            RegisterInfo {
                foreign_record_owner: None,
                lookup_observer: None,
                return_owner_start: None,
                binding_id,
                reg,
                is_mutable,
                is_initialized: true,
                declared_uninit: false,
                inferred_variant: false,
                pending_list_element: None,
                task_output: None,
                glue_carrier: None,
                type_family_arity: None,
                type_family_literal: None,
                scope_level,
                kind: RegisterKind::Local,
                conditional_owner: false,
                is_cell: false,
                scalar_capture: None,
                unboxed_home: None,
                pattern_alias: None,
            },
        );

        // Track in current scope for cleanup
        if let Some(scope) = self.scope_stack.last_mut() {
            scope.scope_vars.push(name.to_string());
        }

        reg
    }

    /// Allocates a register for a named variable (alias for alloc_local with default mutability).
    ///
    /// Returns a Result to match the expected API.
    pub fn alloc_named(&mut self, name: &str) -> Result<Reg, super::error::CodegenError> {
        Ok(self.alloc_local(name, true))
    }

    /// Allocates a fresh register (for temporary values).
    ///
    /// May recycle from free list if recycling is enabled.
    pub fn alloc_temp(&mut self) -> Reg {
        if self.recycle_temps
            && let Some(reg) = self.free_list.pop()
        {
            self.value_uses.forget(reg);
            return reg;
        }
        self.alloc_fresh()
    }

    /// A by-value cursor conversion can reuse the result slot for its first
    /// step. Keep the previous temporaries out of the constructor if a method
    /// could still hold one of their addresses. The list is restored by the
    /// caller before propagating a code generation error.
    pub(super) fn withhold_receiver_pool(
        &mut self,
        prefix: &[crate::instruction::Instruction],
    ) -> verum_common::List<Reg> {
        use crate::instruction::Instruction::{
            CallM, Jmp, Ret, RetV, RethrowException, Throw, TryEnd,
        };
        // A longer prefix cannot qualify for the linked last-use walk.
        if self.free_list.is_empty() || prefix.len() >= crate::iteration_step::flow::MAX_CONSUMER_STEPS {
            return verum_common::List::new();
        }
        // This selects a register layout only. The linked consumer always
        // checks the complete loan history. A completed cleanup region or
        // unconditional transfer ends the local opportunity. Otherwise a
        // single call in an earlier loop can displace every later temporary,
        // including the sole-definition slots used by aggregate retirement.
        // Conditional exits of enclosing loops keep the fallthrough active.
        let receivers: verum_common::Set<_> = prefix
            .iter()
            .rev()
            .take_while(|op| {
                !matches!(
                    op,
                    Jmp { .. } | TryEnd | Ret { .. } | RetV | Throw { .. } | RethrowException
                )
            })
            .filter_map(|op| match op {
                CallM { receiver, .. } => Some(*receiver),
                _ => None,
            })
            .collect();
        if !receivers.is_empty() && self.free_list.iter().any(|reg| receivers.contains(reg)) {
            return self.free_list.drain(..).collect();
        }
        verum_common::List::new()
    }

    pub(super) fn restore_receiver_pool(&mut self, pool: verum_common::List<Reg>) {
        self.free_list.extend(pool);
    }

    /// A comparison or representation-preserving cast may return the binding's
    /// register directly. Its owner keeps the register until the scope exits.
    pub(super) fn is_local_register(&self, reg: Reg) -> bool {
        self.variables.values().any(|binding| binding.reg == reg)
    }

    pub(super) fn pin_referent(&mut self, reg: Reg) {
        self.pinned_referents.insert(reg);
    }

    pub(super) fn is_referent_pinned(&self, reg: Reg) -> bool {
        self.pinned_referents.contains(&reg)
    }

    pub(super) fn can_recycle(&self, reg: Reg) -> bool {
        self.recycle_temps && !self.is_referent_pinned(reg) && !self.is_local_register(reg)
    }

    /// Releases a temporary register for reuse.
    pub fn free_temp(&mut self, reg: Reg) {
        if self.can_recycle(reg) {
            self.value_uses.forget(reg);
            self.free_list.push(reg);
        }
    }

    /// Allocates a fresh register (never recycled).
    ///
    /// Use this when you need to guarantee consecutive registers,
    /// such as for function call arguments.
    pub fn alloc_fresh(&mut self) -> Reg {
        let reg = Reg(self.next_reg);
        self.next_reg += 1;
        self.peak_usage = self.peak_usage.max(self.next_reg);
        reg
    }

    pub(super) fn bound_glue_carrier(&self, name: &str) -> Option<&crate::types::TypeRef> {
        self.variables.get(name)?.glue_carrier.as_ref()
    }

    /// Reads the task declaration without recording an additional value use.
    pub(super) fn bound_task_output(&self, name: &str) -> Option<&crate::types::TypeRef> {
        self.variables.get(name)?.task_output.as_ref()
    }

    /// Looks up a variable's register.
    pub fn lookup(&self, name: &str) -> Option<&RegisterInfo> {
        let binding = self.variables.get(name)?;
        binding.observe_lookup();
        Some(binding)
    }

    /// A reverse lookup observes only the selected declaration. Observing
    /// candidates during a map scan would make unrelated owners' retirement
    /// depend on the iteration order.
    pub(super) fn lookup_binding_by_identity(
        &self,
        reg: Reg,
        id: verum_common::value_use::BindingId,
    ) -> verum_common::Maybe<&RegisterInfo> {
        let binding = self.variables.values().find(|b| b.reg == reg && b.binding_id == id)?;
        binding.observe_lookup();
        Some(binding)
    }

    pub(super) fn foreign_record_owner(&self, name: &str) -> Option<crate::types::TypeId> {
        self.variables.get(name)?.foreign_record_owner
    }

    /// Looks up a variable's register (mutable).
    pub fn lookup_mut(&mut self, name: &str) -> Option<&mut RegisterInfo> {
        let binding = self.variables.get_mut(name)?;
        binding.observe_lookup();
        Some(binding)
    }

    pub(super) fn observe_binding_lookups(&mut self, name: &str) -> Option<BindingObservation> {
        self.variables.get_mut(name).map(RegisterInfo::observe_from_now)
    }

    /// Only the subject and bindings introduced by its pattern can expose
    /// this uniquely owned value to code run by a guard.
    pub(super) fn observe_match_inputs(&mut self, subject: Option<&str>) -> Vec<BindingObservation> {
        let mut inputs = Vec::new();
        if let Some(scope) = self.scope_stack.last() {
            for name in &scope.scope_vars {
                if let Some(binding) = self.variables.get_mut(name) {
                    inputs.push(binding.observe_from_now());
                }
            }
        }
        if let Some(observation) = subject.and_then(|name| self.observe_binding_lookups(name)) {
            inputs.push(observation);
        }
        inputs
    }

    pub(super) fn current_scope_names(&self) -> &[String] {
        self.scope_stack.last().map_or(&[], |scope| scope.scope_vars.as_slice())
    }

    pub(super) fn track_return_owner(&mut self, name: &str) {
        if let Some(binding) = self.variables.get_mut(name)
            && binding.pattern_alias.is_none() && !binding.is_cell
        {
            binding.return_owner_start = Some(binding.observe_from_now().start);
        }
    }

    /// Inspect before compiling the scrutinee, which itself observes the binding.
    pub(super) fn unobserved_retiring_owner(&self, name: &str, min_scope: Option<usize>) -> Option<Reg> {
        let binding = self.variables.get(name)?;
        if !min_scope.is_none_or(|min| binding.scope_level >= min) {
            return None;
        }
        let start = binding.return_owner_start?;
        let observed = binding.lookup_observer.as_ref()?.load(Ordering::Relaxed);
        (start != usize::MAX && start == observed && !binding.is_cell).then_some(binding.reg)
    }

    /// Checks if a variable exists.
    pub fn contains(&self, name: &str) -> bool {
        self.variables.contains_key(name)
    }

    /// Gets all variable names in the current scope.
    pub fn all_variable_names(&self) -> Vec<String> {
        self.variables.keys().cloned().collect()
    }

    /// Gets the register for a variable, if it exists.
    pub fn get_reg(&self, name: &str) -> Option<Reg> {
        self.lookup(name).map(|info| info.reg)
    }

    pub(super) fn bind_capture_cell(&mut self, name: &str, source: Reg, cell: Reg) {
        let binding = self.variables.get_mut(name).expect("captured source binding");
        debug_assert_eq!(binding.reg, source);
        binding.unboxed_home = Some(source);
        binding.reg = cell;
        binding.is_cell = true;
        if let Some(fact) = self.value_uses.active.get(&source).cloned() {
            self.value_uses.active.insert(cell, fact);
        }
    }

    /// Enters a new scope.
    ///
    /// Variables defined in the new scope will be removed when the scope exits.
    /// Any shadowed variables will be restored to their previous bindings.
    pub fn enter_scope(&mut self) {
        self.scope_stack.push(ScopeMarker {
            nursery: None,
            scope_vars: Vec::new(),
            shadowed_vars: Vec::new(),
            shadowed_value_facts: verum_common::List::new(),
        });
    }

    pub(super) fn set_scope_nursery(&mut self, nursery: LexicalNursery) {
        self.scope_stack.last_mut().expect("entered nursery scope").nursery = Some(nursery);
    }

    pub(super) fn nurseries_exited_by(&self, retained_level: usize) -> verum_common::List<(usize, LexicalNursery)> {
        self.scope_stack.iter().enumerate().skip(retained_level + 1).rev()
            .filter_map(|(level, scope)| scope.nursery.clone().map(|nursery| (level, nursery)))
            .collect()
    }

    /// Exits the current scope.
    ///
    /// Removes all variables defined in this scope and restores any shadowed
    /// variable bindings to their previous values.
    /// Returns the variables that were removed (for potential drop calls).
    pub fn exit_scope(&mut self) -> Vec<(String, Reg)> {
        self.exit_scope_with_hints(|name, reg, _| (name, reg), |_, _| {})
    }

    pub(super) fn exit_scope_with_hints<V>(
        &mut self,
        mut local: impl FnMut(String, Reg, Option<crate::types::TypeRef>) -> V,
        mut restore: impl FnMut(&str, ShadowedTypeHints),
    ) -> Vec<V> {
        let mut removed = Vec::new();

        if let Some(mut scope) = self.scope_stack.pop() {
            for (reg, fact) in scope.shadowed_value_facts.into_iter().rev() {
                self.value_uses.active.insert(reg, fact);
            }
            // Uncover each preceding declaration as its shadow leaves. Two
            // declarations of one name in a block each own a distinct slot.
            for name in scope.scope_vars.into_iter().rev() {
                if let Some(info) = self.variables.remove(&name) {
                    let ty = self.value_uses.forget(info.reg).and_then(|fact| fact.ownership_storage().cloned());
                    if let Some(home) = info.unboxed_home {
                        self.value_uses.forget(home);
                    }
                    removed.push((name.clone(), info.reg, ty));
                    // Recycle the register
                    if self.recycle_temps && info.kind == RegisterKind::Local && !self.is_referent_pinned(info.reg) {
                        self.free_list.push(info.reg);
                    }
                }
                if scope.shadowed_vars.last().is_some_and(|(shadowed, _, _)| *shadowed == name) {
                    let (_, previous, hints) = scope.shadowed_vars.pop().expect("shadowed declaration");
                    if let Some(hints) = hints {
                        restore(&name, hints);
                    }
                    self.variables.insert(name, previous);
                }
            }
        }

        removed.into_iter().rev().map(|(name, reg, ty)| local(name, reg, ty)).collect()
    }

    /// Exact lexical bindings still live at an abrupt function exit, including
    /// shadowed declarations. Merely reading this inventory must not pop scopes:
    /// sibling CFG paths continue compiling against the same lexical state.
    pub(super) fn function_exit_bindings(
        &self,
    ) -> verum_common::List<(verum_common::Text, RegisterInfo)> {
        let mut seen = verum_common::Set::new();
        let mut bindings: verum_common::List<_> = self
            .variables
            .iter()
            .chain(self.scope_stack.iter().flat_map(|scope| {
                scope.shadowed_vars.iter().map(|(name, info, _)| (name, info))
            }))
            .filter(|(_, info)| (info.kind == RegisterKind::Local
                || (info.kind == RegisterKind::Parameter && self.parameter_owners.contains_key(&info.reg)))
                && seen.insert(info.binding_id))
            .map(|(name, info)| {
                info.observe_lookup();
                (verum_common::Text::from(name.as_str()), info.clone())
            })
            .collect();
        bindings.sort_by_key(|(_, info)| {
            std::cmp::Reverse((info.scope_level, info.binding_id.0))
        });
        bindings
    }

    /// Inspect only condition owners. Looking up other bindings here would
    /// change the observation interval of an enclosing guard.
    pub(super) fn conditional_owners_above(&self, level: usize) -> verum_common::List<RegisterInfo> {
        let mut owners: verum_common::List<_> = self.variables.iter()
            .chain(self.scope_stack.iter().flat_map(|scope| scope.shadowed_vars.iter().map(|(name, binding, _)| (name, binding))))
            .filter(|(_, binding)| binding.conditional_owner && binding.scope_level > level)
            .map(|(_, binding)| binding.clone()).collect();
        owners.sort_by_key(|binding| std::cmp::Reverse((binding.scope_level, binding.binding_id.0)));
        owners.dedup_by_key(|binding| binding.binding_id);
        owners
    }

    pub(super) fn scope_declaration_count(&self) -> usize {
        self.scope_stack.last().map_or(0, |scope| scope.scope_vars.len())
    }

    /// Inspect storage declarations without observing a source-level use of a
    /// binding. Same-scope shadows remain independent owners until scope exit.
    pub(super) fn scope_declarations_after(&self, start: usize) -> impl Iterator<Item = (&str, &RegisterInfo)> {
        let level = self.scope_level();
        self.scope_stack.last().into_iter().flat_map(move |scope| {
            scope.scope_vars.iter().skip(start)
                .filter_map(|name| self.variables.get(name).map(|binding| (name.as_str(), binding)))
                .chain(scope.shadowed_vars.iter()
                    .filter(move |(_, binding, _)| start == 0 && binding.scope_level == level)
                    .map(|(name, binding, _)| (name.as_str(), binding)))
        })
    }

    pub(super) fn loop_exit_locals(&self, level: usize) -> impl Iterator<Item = (&str, &RegisterInfo)> {
        self.variables.iter().map(|(name, binding)| (name.as_str(), binding))
            .chain(self.scope_stack.iter().flat_map(|scope| scope.shadowed_vars.iter()
                .map(|(name, binding, _)| (name.as_str(), binding))))
            .filter(move |(_, binding)| binding.scope_level > level && !binding.conditional_owner)
    }

    /// Returns the current scope level.
    ///
    /// # Panics
    /// Panics if the scope stack is empty, which indicates a bug in scope management
    /// (either missing `begin_function`/`reset()` call, or improper restoration after
    /// closure compilation).
    pub fn scope_level(&self) -> usize {
        assert!(
            !self.scope_stack.is_empty(),
            "BUG: scope_stack is empty - missing begin_function/reset or improper restore after closure"
        );
        self.scope_stack.len() - 1
    }

    /// Returns the total number of registers used.
    ///
    /// This is the peak usage, which should be stored in the function descriptor.
    pub fn register_count(&self) -> u16 {
        self.peak_usage
    }

    /// Collects debug variable information for DWARF emission.
    ///
    /// Returns a list of (variable_name, register, is_parameter, arg_index) tuples
    /// for all named variables (excludes temporaries).
    pub fn collect_debug_variables(&self) -> Vec<(String, u16, bool, u16)> {
        let mut result = Vec::new();

        for (name, info) in &self.variables {
            match info.kind {
                RegisterKind::Parameter => {
                    // arg_index is assigned AFTER the sort below —
                    // numbering during the HashMap walk was a per-bake
                    // dice in the DWARF vars (ARCH-P2).
                    result.push((name.clone(), info.reg.0, true, 0));
                }
                RegisterKind::Local | RegisterKind::Captured => {
                    result.push((name.clone(), info.reg.0, false, 0));
                }
                RegisterKind::Temporary => {
                    // Skip temporaries — they have no user-visible name
                }
            }
        }

        // Sort by register index for deterministic output
        result.sort_by_key(|&(_, reg, _, _)| reg);
        // Parameters occupy the low registers in declaration order —
        // number them in sorted (register) order.
        let mut param_idx = 0u16;
        for entry in result.iter_mut() {
            if entry.2 {
                param_idx += 1;
                entry.3 = param_idx;
            }
        }
        result
    }

    /// Returns the current next register index.
    pub fn current_reg(&self) -> u16 {
        self.next_reg
    }

    /// Reserves a specific number of additional registers.
    ///
    /// Useful for pre-allocating space for call arguments.
    pub fn reserve(&mut self, count: u16) -> Reg {
        let start = Reg(self.next_reg);
        self.next_reg += count;
        self.peak_usage = self.peak_usage.max(self.next_reg);
        start
    }

    /// Checks if allocation would exceed maximum registers.
    pub fn would_overflow(&self, additional: u16) -> bool {
        self.next_reg.saturating_add(additional) > MAX_REGISTERS
    }

    /// Marks a variable as mutable.
    pub fn mark_mutable(&mut self, name: &str) {
        if let Some(info) = self.variables.get_mut(name) {
            info.is_mutable = true;
        }
    }

    /// Gets all variables in the current scope.
    pub fn current_scope_vars(&self) -> impl Iterator<Item = (&str, &RegisterInfo)> {
        let current_level = self.scope_level();
        self.variables
            .iter()
            .filter(move |(_, info)| info.scope_level == current_level)
            .map(|(name, info)| {
                info.observe_lookup();
                (name.as_str(), info)
            })
    }

    /// Hide caller-local names while emitting a declaration-owned expression.
    /// The returned capability restores those names without rewinding registers
    /// or value-use facts produced while the expression is compiled.
    pub(super) fn suspend_named_bindings(&mut self) -> impl FnOnce(&mut Self) + use<> {
        let variables = std::mem::take(&mut self.variables);
        move |allocator| allocator.variables = variables
    }

    /// Creates a snapshot of current register state.
    ///
    /// This saves the full state including variables and scope_stack, which is needed
    /// for closure compilation where we need to restore the parent's
    /// variable bindings and scope state after the closure is compiled.
    pub fn snapshot(&self) -> RegisterSnapshot {
        RegisterSnapshot {
            next_reg: self.next_reg,
            variables: self.variables.clone(),
            scope_stack: self.scope_stack.clone(),
            peak_usage: self.peak_usage,
            free_list: self.free_list.clone(),
            pinned_referents: self.pinned_referents.clone(),
            type_hints: self.type_hints.clone(),
            value_uses: self.value_uses.clone(),
            source_returns: self.source_returns.clone(),
            last_spawn_output: self.last_spawn_output.clone(),
            parameter_owners: self.parameter_owners.clone(),
            callable_bound_signatures: self.callable_bound_signatures.clone(),
            or_pattern_choices: self.or_pattern_choices.clone(),
            emits_owned_parameter_calls: self.emits_owned_parameter_calls,
        }
    }

    /// Restores from a snapshot (full state restoration).
    ///
    /// This is used after closure compilation to restore the parent function's
    /// full state including variables and scope_stack that were cleared by
    /// `begin_function` -> `reset()`.
    pub fn restore_reg(&mut self, snapshot: &RegisterSnapshot) {
        self.next_reg = snapshot.next_reg;
        self.variables = snapshot.variables.clone();
        self.scope_stack = snapshot.scope_stack.clone();
        self.peak_usage = snapshot.peak_usage;
        self.free_list = snapshot.free_list.clone();
        self.pinned_referents.clone_from(&snapshot.pinned_referents);
        self.type_hints = snapshot.type_hints.clone();
        self.value_uses = snapshot.value_uses.clone();
        self.source_returns = snapshot.source_returns.clone();
        self.last_spawn_output = snapshot.last_spawn_output.clone();
        self.parameter_owners.clone_from(&snapshot.parameter_owners);
        self.callable_bound_signatures.clone_from(&snapshot.callable_bound_signatures);
        self.or_pattern_choices.clone_from(&snapshot.or_pattern_choices);
        self.emits_owned_parameter_calls = snapshot.emits_owned_parameter_calls;
    }

    /// Resets the allocator for a new function.
    pub fn reset(&mut self) {
        self.next_reg = 0;
        self.variables.clear();
        self.scope_stack.clear();
        self.scope_stack.push(ScopeMarker {
            nursery: None,
            scope_vars: Vec::new(),
            shadowed_vars: Vec::new(),
            shadowed_value_facts: verum_common::List::new(),
        });
        self.peak_usage = 0;
        self.free_list.clear();
        self.pinned_referents.clear();
        self.type_hints.clear();
        self.value_uses = Default::default();
        self.source_returns = Default::default();
        self.last_spawn_output = None;
        self.parameter_owners.clear();
        self.callable_bound_signatures.clear();
        self.or_pattern_choices.clear();
        self.emits_owned_parameter_calls = false;
    }

    /// Records a register→owner-type hint for the current function
    /// (FUNC-REGISTRY-QUALIFICATION-1). Consumed only by the AOT reg_types
    /// pass; the interpreter ignores it.
    pub fn push_type_hint(&mut self, register: u16, type_name: String) {
        self.type_hints.push((register, type_name));
    }

    /// Returns the register→owner-type hints collected for the current
    /// function (drained per-function via `reset`/`restore_reg`).
    pub fn collect_type_hints(&self) -> Vec<(u16, String)> {
        self.type_hints.clone()
    }
}

/// Snapshot of register allocator state.
///
/// This is used to save/restore state when compiling closures.
/// The full state is saved including scope_stack, which is critical for
/// correct restoration after nested closure compilation.
#[derive(Debug, Clone)]
pub struct RegisterSnapshot {
    next_reg: u16,
    /// Saved variables map for full state restoration
    variables: std::collections::HashMap<String, RegisterInfo>,
    /// Saved scope stack - critical for correct scope tracking after closure compilation
    scope_stack: Vec<ScopeMarker>,
    /// Peak register usage at snapshot time
    peak_usage: u16,
    /// Free list for temporary recycling
    free_list: Vec<Reg>,
    /// A frame keeps the storage of a borrowed binding or temporary until return.
    pinned_referents: verum_common::Set<Reg>,
    /// Saved register→owner-type hints (FUNC-REGISTRY-QUALIFICATION-1) — kept
    /// per-function-scoped across nested-function compilation.
    type_hints: Vec<(u16, String)>,
    pub(super) value_uses: super::value_uses::ValueUseRecorder,
    pub(super) source_returns: super::formal_parameters::SourceReturnTypes,
    pub(super) last_spawn_output: Option<(usize, Reg, crate::types::TypeRef)>,
    /// Parameters whose declared by-value call boundary established an owner.
    pub(super) parameter_owners: verum_common::Map<Reg, (verum_common::value_use::BindingId, crate::types::TypeRef)>,
    pub(super) callable_bound_signatures: HashMap<crate::types::TypeParamId, crate::types::TypeRef>,
    /// Live selections from tests of or-patterns in this function. The source
    /// node distinguishes expanded patterns with overlapping source spans.
    pub(super) or_pattern_choices: verum_common::Map<(verum_ast::Span, usize), Reg>,
    /// Outgoing handoffs match this body's completed parameter inventory.
    /// This private emission state is not an executable descriptor certificate.
    pub(super) emits_owned_parameter_calls: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_new_allocator() {
        let alloc = RegisterAllocator::new();
        assert_eq!(alloc.register_count(), 0);
        assert_eq!(alloc.scope_level(), 0);
    }

    #[test]
    fn test_alloc_parameters() {
        let mut alloc = RegisterAllocator::new();
        let params = vec![
            ("a".to_string(), false),
            ("b".to_string(), true),
            ("c".to_string(), false),
        ];
        let regs = alloc.alloc_parameters(&params);

        assert_eq!(regs.len(), 3);
        assert_eq!(regs[0], Reg(0));
        assert_eq!(regs[1], Reg(1));
        assert_eq!(regs[2], Reg(2));

        assert_eq!(alloc.get_reg("a"), Some(Reg(0)));
        assert_eq!(alloc.get_reg("b"), Some(Reg(1)));
        assert_eq!(alloc.get_reg("c"), Some(Reg(2)));
        assert_eq!(alloc.register_count(), 3);
    }

    #[test]
    fn test_alloc_locals() {
        let mut alloc = RegisterAllocator::new();

        let r0 = alloc.alloc_local("x", false);
        let r1 = alloc.alloc_local("y", true);

        assert_eq!(r0, Reg(0));
        assert_eq!(r1, Reg(1));

        let info_x = alloc.lookup("x").unwrap();
        assert!(!info_x.is_mutable);
        assert_eq!(info_x.kind, RegisterKind::Local);

        let info_y = alloc.lookup("y").unwrap();
        assert!(info_y.is_mutable);
    }

    #[test]
    fn test_alloc_temps() {
        let mut alloc = RegisterAllocator::new();

        let t0 = alloc.alloc_temp();
        let t1 = alloc.alloc_temp();
        let t2 = alloc.alloc_temp();

        assert_eq!(t0, Reg(0));
        assert_eq!(t1, Reg(1));
        assert_eq!(t2, Reg(2));

        // Free and reuse
        alloc.free_temp(t1);
        let t3 = alloc.alloc_temp();
        assert_eq!(t3, Reg(1)); // Recycled

        alloc.free_temp(t0);
        alloc.free_temp(t2);
        let t4 = alloc.alloc_temp();
        let t5 = alloc.alloc_temp();
        assert_eq!(t4, Reg(2)); // LIFO order
        assert_eq!(t5, Reg(0));
    }

    #[test]
    fn test_scope_management() {
        let mut alloc = RegisterAllocator::new();

        // Outer scope
        alloc.alloc_local("outer", false);
        assert!(alloc.contains("outer"));

        // Enter inner scope
        alloc.enter_scope();
        alloc.alloc_local("inner", false);
        assert!(alloc.contains("outer"));
        assert!(alloc.contains("inner"));

        // Exit inner scope
        let removed = alloc.exit_scope();
        assert_eq!(removed.len(), 1);
        assert_eq!(removed[0].0, "inner");

        assert!(alloc.contains("outer"));
        assert!(!alloc.contains("inner"));
    }

    #[test]
    fn test_nested_scopes() {
        let mut alloc = RegisterAllocator::new();

        alloc.alloc_local("a", false);
        alloc.enter_scope();
        alloc.alloc_local("b", false);
        alloc.enter_scope();
        alloc.alloc_local("c", false);

        assert_eq!(alloc.scope_level(), 2);
        assert!(alloc.contains("a"));
        assert!(alloc.contains("b"));
        assert!(alloc.contains("c"));

        alloc.exit_scope();
        assert!(!alloc.contains("c"));
        assert!(alloc.contains("b"));

        alloc.exit_scope();
        assert!(!alloc.contains("b"));
        assert!(alloc.contains("a"));
    }

    #[test]
    fn test_shadowing() {
        let mut alloc = RegisterAllocator::new();

        let r0 = alloc.alloc_local("x", false);
        assert_eq!(r0, Reg(0));

        alloc.enter_scope();
        let r1 = alloc.alloc_local("x", true); // Shadow
        assert_eq!(r1, Reg(1));
        assert_eq!(alloc.get_reg("x"), Some(Reg(1)));

        alloc.exit_scope();
        assert_eq!(alloc.get_reg("x"), Some(Reg(0))); // Restored
    }

    #[test]
    fn test_reserve() {
        let mut alloc = RegisterAllocator::new();

        alloc.alloc_local("x", false);
        let start = alloc.reserve(5);

        assert_eq!(start, Reg(1));
        assert_eq!(alloc.register_count(), 6);
    }

    #[test]
    fn test_peak_usage() {
        let mut alloc = RegisterAllocator::new();

        // Allocate some temps
        let t0 = alloc.alloc_temp();
        let t1 = alloc.alloc_temp();
        let t2 = alloc.alloc_temp();
        assert_eq!(alloc.register_count(), 3);

        // Free them
        alloc.free_temp(t0);
        alloc.free_temp(t1);
        alloc.free_temp(t2);

        // Peak should still be 3
        assert_eq!(alloc.register_count(), 3);

        // Allocate more (recycled)
        let _t3 = alloc.alloc_temp();
        let _t4 = alloc.alloc_temp();
        assert_eq!(alloc.register_count(), 3); // Still 3 (recycled)

        // Force new allocation
        let _t5 = alloc.alloc_temp();
        let _t6 = alloc.alloc_temp();
        assert_eq!(alloc.register_count(), 4); // Now 4
    }

    #[test]
    fn test_without_recycling() {
        let mut alloc = RegisterAllocator::without_recycling();

        let t0 = alloc.alloc_temp();
        let t1 = alloc.alloc_temp();
        alloc.free_temp(t0);
        alloc.free_temp(t1);

        // Should NOT recycle
        let t2 = alloc.alloc_temp();
        assert_eq!(t2, Reg(2)); // Fresh allocation
    }

    #[test]
    fn test_reset() {
        let mut alloc = RegisterAllocator::new();

        alloc.alloc_parameters(&[("a".to_string(), false), ("b".to_string(), false)]);
        alloc.alloc_local("x", false);
        alloc.enter_scope();

        assert!(alloc.register_count() > 0);

        alloc.reset();

        assert_eq!(alloc.register_count(), 0);
        assert_eq!(alloc.scope_level(), 0);
        assert!(!alloc.contains("a"));
        assert!(!alloc.contains("x"));
    }

    #[test]
    fn test_snapshot_restore() {
        let mut alloc = RegisterAllocator::new();

        alloc.alloc_local("x", false);
        let snap = alloc.snapshot();

        alloc.alloc_temp();
        alloc.alloc_temp();
        assert_eq!(alloc.current_reg(), 3);

        alloc.restore_reg(&snap);
        assert_eq!(alloc.current_reg(), 1);
    }
}
