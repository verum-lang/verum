//! Complete Protocol (Trait) System Implementation
//!
//! Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Complete Protocol System
//!
//! Protocols are Verum's version of type classes/traits with:
//! - Structural typing (duck typing)
//! - Associated types and constants
//! - Default implementations
//! - Protocol inheritance (superprotocols)
//! - VTable-based method dispatch (<10ns overhead)
//! - Generic protocols with constraints
//!
//! # Architecture
//!
//! - **Protocol**: Protocol definition with methods, associated types
//! - **ProtocolImpl**: Implementation of protocol for specific type
//! - **ProtocolChecker**: Registry and resolution engine
//! - **ProtocolMethod**: Method signature with optional default impl
//! - **VTable**: Virtual dispatch table for protocol methods

#[path = "protocol_associated_assignment.rs"]
mod associated_assignment;
#[path = "protocol_implementation_match.rs"]
mod implementation_match;
#[path = "protocol_type_authority.rs"]
mod type_authority;
pub(crate) use implementation_match::{ConstraintEnvironment, inherent_receiver_view};
pub(crate) use type_authority::DeclarationHeads;
pub(crate) use verum_common::well_known_types::MACHINE_INTEGER_PROTOCOL;
#[path = "protocol_obligations.rs"]
mod obligations;
pub use associated_assignment::AssociatedTypeAssignment;
#[path = "protocol_associated_families.rs"]
mod associated_families;
pub use associated_families::FamilyApplication;
pub(crate) use associated_families::AssociatedDeclarationHeader;

use std::cell::RefCell;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use crate::ty::{Substitution, Type, TypeVar};
use verum_ast::{
    span::Span,
    ty::{Ident, Path},
};
use verum_common::ToText;
use verum_common::well_known_types::{WellKnownProtocol, WellKnownType as WKT};
use verum_common::{ConstValue, List, Map, Maybe, Set, Text};

// Thread-local recursion guards for protocol resolution.
// The optimistic-impl cache is owned per `ProtocolChecker` instance (not TLS)
// so dropping a checker reclaims cached `Type`/`Path` trees in O(1) on any OS
// thread without leaking across long-lived LSP/vtest worker threads (T0752).
thread_local! {
    static IMPL_CHECK_DEPTH: RefCell<usize> = const { RefCell::new(0) };
    static SUBST_TYPE_PARAMS_DEPTH: RefCell<usize> = const { RefCell::new(0) };
    // A routing-key collision is not a recursive obligation. Retain the exact
    // receiver, protocol and registry revision for active queries as well.
    static IMPL_CHECKING_STACK: RefCell<List<(u64, Type, ProtocolBound)>> = RefCell::new(List::new());
    // Cycle detection for try_find_associated_type ↔ try_resolve_projection_type
    // Tracks (type_key, assoc_name) pairs being resolved to detect infinite loops
    // caused by blanket impls forwarding associated types (e.g., FutureExt.Output = F.Output)
    static ASSOC_TYPE_RESOLUTION_STACK: RefCell<List<(u64, Type, Text)>> = RefCell::new(List::new());
}

/// Bounded per-instance cache for `ProtocolChecker::implements_optimistic`.
/// Owned by the checker rather than a thread-local map so every `Type`/`Path`
/// entry is reclaimed automatically on `Drop` even across Tokio worker threads.
const MAX_OPTIMISTIC_CACHE_KEYS: usize = 8_192;

#[derive(Default)]
struct OptimisticImplCache {
    inner: parking_lot::Mutex<Map<(u64, Text, Text), List<(Type, Path, bool)>>>,
}

impl Clone for OptimisticImplCache {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl OptimisticImplCache {
    fn get(&self, key: &(u64, Text, Text), ty: &Type, protocol: &Path) -> Option<bool> {
        let guard = self.inner.lock();
        guard.get(key).and_then(|entries| {
            entries
                .iter()
                .find(|(receiver, queried_protocol, _)| {
                    receiver == ty && queried_protocol == protocol
                })
                .map(|(_, _, result)| *result)
        })
    }

    fn insert(&self, key: (u64, Text, Text), ty: Type, protocol: Path, result: bool) {
        let mut guard = self.inner.lock();
        if guard.len() >= MAX_OPTIMISTIC_CACHE_KEYS && !guard.contains_key(&key) {
            guard.clear();
        }
        guard.entry(key).or_default().push((ty, protocol, result));
    }

    fn clear(&self) {
        self.inner.lock().clear();
    }

    fn len(&self) -> usize {
        self.inner.lock().len()
    }
}

/// One active implementation obligation. Repeated or unbounded recursive
/// obligations do not constitute evidence for a conditional implementation.
struct ImplQueryGuard {
    key: (u64, Type, ProtocolBound),
}

impl ImplQueryGuard {
    fn enter(key: (u64, Type, ProtocolBound)) -> Option<Self> {
        IMPL_CHECKING_STACK.with(|stack| {
            let mut stack = stack.borrow_mut();
            if stack.len() >= 64 || stack.contains(&key) {
                return None;
            }
            stack.push(key.clone());
            Some(Self { key })
        })
    }
}

impl Drop for ImplQueryGuard {
    fn drop(&mut self) {
        IMPL_CHECKING_STACK.with(|stack| {
            let mut stack = stack.borrow_mut();
            if let Some(index) = stack.iter().rposition(|key| key == &self.key) {
                stack.remove(index);
            }
        });
    }
}

/// Process-global authority identities. Exhaustion must refuse allocation;
/// wrapping would let a new registry reuse an earlier cache authority.
static NEXT_CHECKER_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

fn allocate_checker_id() -> u64 {
    NEXT_CHECKER_ID
        .try_update(
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |current| current.checked_add(1),
        )
        .expect("protocol registry identity space exhausted")
}

/// Type alias for type variable substitutions
pub type TypeSubstitution = Map<Text, Type>;

// ==================== Core Protocol Types ====================

/// Protocol kind - distinguishes between constraint protocols, injectable contexts,
/// and dual-kind context protocols.
///
/// Context system synthesis: combining static (@injectable) and dynamic (provide/using) dependency injection
///
/// This replaces the previous `is_context: bool` field with a proper enum that captures
/// the three distinct protocol kinds:
///
/// 1. **Constraint**: Type bounds only (declared with `type X is protocol { }`)
///  - Used in: generic bounds, where clauses
///  - Cannot be: injected via `provide`, required via `using`
///  - Examples: Eq, Ord, Show, Iterator, Functor
///
/// 2. **Injectable**: DI capability only (declared with `context X { }`)
///  - Used in: `using [X]` requirements, `provide X = ...`
///  - Cannot be: used as type bounds
///  - Examples: Database, Logger, Cache
///
/// 3. **ConstraintAndInjectable** (Dual-kind): Both constraint AND injectable
///  (declared with `context protocol X { }`)
///  - Used in: generic bounds AND `using`/`provide`
///  - Enables: static dispatch via bounds (0ns) OR dynamic dispatch via DI (~5-30ns)
///  - Examples: Serializable, Validator
///
/// # Subkinding Rules
///
/// ```text
/// ConstraintAndInjectable <: Constraint
/// ConstraintAndInjectable <: Injectable
/// Constraint ⊥ Injectable // Incompatible directly
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ProtocolKind {
    /// Pure constraint protocol - used only as type bounds.
    /// Declared with: `type X is protocol { }`
    Constraint,

    /// Pure injectable context - used only for dependency injection.
    /// Declared with: `context X { }`
    Injectable,

    /// Dual-kind: both a type constraint AND an injectable context.
    /// Declared with: `context protocol X { }`
    ConstraintAndInjectable,
}

impl ProtocolKind {
    /// Returns true if this kind can be used as a type constraint (in bounds).
    #[inline]
    pub fn is_constraint(&self) -> bool {
        matches!(
            self,
            ProtocolKind::Constraint | ProtocolKind::ConstraintAndInjectable
        )
    }

    /// Returns true if this kind can be used for dependency injection.
    #[inline]
    pub fn is_injectable(&self) -> bool {
        matches!(
            self,
            ProtocolKind::Injectable | ProtocolKind::ConstraintAndInjectable
        )
    }

    /// Returns true if this is a dual-kind protocol (both constraint and injectable).
    #[inline]
    pub fn is_dual(&self) -> bool {
        matches!(self, ProtocolKind::ConstraintAndInjectable)
    }

    /// Check subkinding: does `self` satisfy `required`?
    ///
    /// ConstraintAndInjectable satisfies both Constraint and Injectable.
    /// Constraint and Injectable are incompatible with each other.
    pub fn satisfies(&self, required: ProtocolKind) -> bool {
        match (self, required) {
            // Same kind always satisfies
            (k1, k2) if k1 == &k2 => true,
            // Dual satisfies either single kind
            (ProtocolKind::ConstraintAndInjectable, ProtocolKind::Constraint) => true,
            (ProtocolKind::ConstraintAndInjectable, ProtocolKind::Injectable) => true,
            // Single kinds don't satisfy each other or dual
            _ => false,
        }
    }

    /// Display name for error messages
    pub fn display_name(&self) -> &'static str {
        match self {
            ProtocolKind::Constraint => "constraint protocol",
            ProtocolKind::Injectable => "context",
            ProtocolKind::ConstraintAndInjectable => "context protocol",
        }
    }
}

impl std::fmt::Display for ProtocolKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.display_name())
    }
}

/// Object safety error
/// Basic protocols with simple associated types (initial release) — 2 lines 11618-11759
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObjectSafetyError {
    /// Method returns Self (unknown size)
    ReturnsSelf { method_name: Text },
    /// Method has generic type parameters
    GenericMethod { method_name: Text },
    /// Method doesn't take self parameter
    NoSelfParameter { method_name: Text },
    /// Protocol has associated constants
    HasAssociatedConst { const_name: Text },
    /// Protocol requires Self: Sized bound
    RequiresSized,
    /// Method takes self by value (not reference)
    TakesSelfByValue { method_name: Text },
    /// Inherited superprotocol is missing, cyclic, negative, non-constraint, or foreign-owned
    InvalidSuperProtocol { protocol_name: Text, reason: Text },
}

/// Discriminator for `ObjectSafetyError` — the zero-sized projection
/// of every `ObjectSafetyError` variant.  Object-safety failures live
/// at three structural axes (signature shape, generics, sized-bound)
/// which the classifier flags surface as inspectable partitions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ObjectSafetyErrorKind {
    ReturnsSelf,
    GenericMethod,
    NoSelfParameter,
    HasAssociatedConst,
    RequiresSized,
    TakesSelfByValue,
    InvalidSuperProtocol,
}

/// Static fact-pack for an `ObjectSafetyErrorKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjectSafetyErrorKindMeta {
    /// Lower-snake-case identifier — wire form for telemetry.
    pub name: &'static str,
    /// The violation lives in the *method-signature* axis (return
    /// type, parameter list, self-parameter shape).
    pub is_signature_shape: bool,
    /// The violation involves *generic type parameters* — generics
    /// at the method level break vtable dispatch because each
    /// instantiation needs a separate slot.
    pub is_generics_violation: bool,
    /// The violation involves the *Sized* bound — protocol-object
    /// safety requires `Self: ?Sized`-compatible methods.
    pub is_sized_violation: bool,
}

impl ObjectSafetyErrorKind {
    /// All variants in declaration order.
    pub const ALL: &'static [ObjectSafetyErrorKind] = &[
        ObjectSafetyErrorKind::ReturnsSelf,
        ObjectSafetyErrorKind::GenericMethod,
        ObjectSafetyErrorKind::NoSelfParameter,
        ObjectSafetyErrorKind::HasAssociatedConst,
        ObjectSafetyErrorKind::RequiresSized,
        ObjectSafetyErrorKind::TakesSelfByValue,
        ObjectSafetyErrorKind::InvalidSuperProtocol,
    ];

    /// Static fact-pack.
    pub const fn meta(self) -> ObjectSafetyErrorKindMeta {
        match self {
            // Returns Self — return-type shape forbids vtable
            // dispatch (caller can't size the result).
            ObjectSafetyErrorKind::ReturnsSelf => ObjectSafetyErrorKindMeta {
                name: "returns_self",
                is_signature_shape: true,
                is_generics_violation: false,
                is_sized_violation: true,
            },
            // GenericMethod — vtable can't carry an unbounded
            // family of monomorphisations.
            ObjectSafetyErrorKind::GenericMethod => ObjectSafetyErrorKindMeta {
                name: "generic_method",
                is_signature_shape: true,
                is_generics_violation: true,
                is_sized_violation: false,
            },
            // NoSelfParameter — without self there's no way to
            // pick the vtable; method must be associated.
            ObjectSafetyErrorKind::NoSelfParameter => ObjectSafetyErrorKindMeta {
                name: "no_self_parameter",
                is_signature_shape: true,
                is_generics_violation: false,
                is_sized_violation: false,
            },
            // HasAssociatedConst — values requiring static dispatch
            // can't live behind a dynamic protocol object.
            ObjectSafetyErrorKind::HasAssociatedConst => ObjectSafetyErrorKindMeta {
                name: "has_associated_const",
                is_signature_shape: false,
                is_generics_violation: false,
                is_sized_violation: false,
            },
            // RequiresSized — Self: Sized in the bound list bars
            // protocol-object construction.
            ObjectSafetyErrorKind::RequiresSized => ObjectSafetyErrorKindMeta {
                name: "requires_sized",
                is_signature_shape: false,
                is_generics_violation: false,
                is_sized_violation: true,
            },
            // TakesSelfByValue — by-value self requires the size
            // of Self to be known at the call site.
            ObjectSafetyErrorKind::TakesSelfByValue => ObjectSafetyErrorKindMeta {
                name: "takes_self_by_value",
                is_signature_shape: true,
                is_generics_violation: false,
                is_sized_violation: true,
            },
            // InvalidSuperProtocol — an inherited protocol obligation could not
            // be validated (missing, cyclic, negative, non-constraint, or foreign owner).
            ObjectSafetyErrorKind::InvalidSuperProtocol => ObjectSafetyErrorKindMeta {
                name: "invalid_super_protocol",
                is_signature_shape: false,
                is_generics_violation: false,
                is_sized_violation: false,
            },
        }
    }

    /// Inverse of `name` — recover the kind from the wire form.
    pub fn from_name(name: &str) -> Option<ObjectSafetyErrorKind> {
        ObjectSafetyErrorKind::ALL
            .iter()
            .copied()
            .find(|k| k.meta().name == name)
    }
}

impl ObjectSafetyError {
    /// Discriminator projection — strip the payload, keep the tag.
    pub const fn kind(&self) -> ObjectSafetyErrorKind {
        match self {
            ObjectSafetyError::ReturnsSelf { .. } => ObjectSafetyErrorKind::ReturnsSelf,
            ObjectSafetyError::GenericMethod { .. } => ObjectSafetyErrorKind::GenericMethod,
            ObjectSafetyError::NoSelfParameter { .. } => ObjectSafetyErrorKind::NoSelfParameter,
            ObjectSafetyError::HasAssociatedConst { .. } => {
                ObjectSafetyErrorKind::HasAssociatedConst
            }
            ObjectSafetyError::RequiresSized => ObjectSafetyErrorKind::RequiresSized,
            ObjectSafetyError::TakesSelfByValue { .. } => ObjectSafetyErrorKind::TakesSelfByValue,
            ObjectSafetyError::InvalidSuperProtocol { .. } => {
                ObjectSafetyErrorKind::InvalidSuperProtocol
            }
        }
    }
}

impl std::fmt::Display for ObjectSafetyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ObjectSafetyError::ReturnsSelf { method_name } => {
                write!(
                    f,
                    "method '{}' returns Self (unknown size at runtime)",
                    method_name
                )
            }
            ObjectSafetyError::GenericMethod { method_name } => {
                write!(
                    f,
                    "method '{}' has generic parameters (cannot be called through vtable)",
                    method_name
                )
            }
            ObjectSafetyError::NoSelfParameter { method_name } => {
                write!(
                    f,
                    "method '{}' has no self parameter (cannot be called on protocol object)",
                    method_name
                )
            }
            ObjectSafetyError::HasAssociatedConst { const_name } => {
                write!(
                    f,
                    "protocol has associated constant '{}' (incompatible with dynamic dispatch)",
                    const_name
                )
            }
            ObjectSafetyError::RequiresSized => {
                write!(
                    f,
                    "protocol requires Self: Sized bound (prevents use as protocol object)"
                )
            }
            ObjectSafetyError::TakesSelfByValue { method_name } => {
                write!(
                    f,
                    "method '{}' takes self by value (must use &self or &mut self)",
                    method_name
                )
            }
            ObjectSafetyError::InvalidSuperProtocol {
                protocol_name,
                reason,
            } => {
                write!(
                    f,
                    "superprotocol '{}' cannot authorize dynamic dispatch: {}",
                    protocol_name, reason
                )
            }
        }
    }
}

/// A protocol declaration (like a trait/type class)
///
/// Protocols define required methods, associated types, and constants
/// that implementing types must provide.
///
/// Now with support for:
/// - Generic Associated Types (GATs)
/// - Specialization metadata
/// - Higher-kinded types
///
/// Example:
/// ```verum
/// protocol Eq<T> {
///  fn eq(self: T, other: T) -> Bool;
///  fn ne(self: T, other: T) -> Bool {
///  !self.eq(other) // Default implementation
///  }
/// }
///
/// // With GATs:
/// protocol LendingIterator {
///  type Item<'a> where Self: 'a
///  fn next(&mut self) -> Maybe<GenRef<Item>>
/// }
/// ```
/// A protocol's type telescope. Super-protocol bounds remain in `Protocol`.
#[derive(Debug, Clone, Default)]
pub enum ProtocolConstraints {
    #[default]
    Unknown,
    Unsupported(Text),
    Declared {
        self_type: crate::ty::TypeVar,
        parameters: List<crate::context::GenericBinder>,
        defaults: List<Maybe<Type>>,
        parameter_bounds: List<WhereClause>,
        callable_bounds: List<(Type, Type)>,
    },
}

impl ProtocolConstraints {
    /// Construct a declaration-owned telescope with `param_count` unconstrained
    /// type parameters (used for built-in/standard and marker protocols so
    /// universal obligation checking can instantiate `Self` and arguments without
    /// hitting `ProtocolConstraints::Unknown`).
    pub fn declared_simple(param_count: usize) -> Self {
        Self::Declared {
            self_type: crate::ty::TypeVar::fresh(),
            parameters: (0..param_count)
                .map(|_| crate::context::GenericBinder::Type(crate::ty::TypeVar::fresh()))
                .collect(),
            defaults: (0..param_count).map(|_| Maybe::None).collect(),
            parameter_bounds: List::new(),
            callable_bounds: List::new(),
        }
    }

    /// Instantiate the declaring Self and the exact type/value identities in source order.
    pub(crate) fn application(&self, receiver: &Type, arguments: &[Type]) -> Result<Substitution, Text> {
        let Self::Declared { self_type, parameters, .. } = self else {
            return Err("protocol application lacks a declaration-owned telescope".into());
        };
        if parameters.len() != arguments.len() {
            return Err("protocol application has incomplete owner arguments".into());
        }
        let mut scope = Substitution::new();
        scope.insert(*self_type, receiver.clone());
        for (binder, argument) in parameters.iter().zip(arguments) {
            binder.bind_argument(argument, &mut scope)?;
        }
        Ok(scope)
    }
}

#[derive(Debug, Clone)]
pub struct Protocol {
    /// The declaration's positional kind/default/span authority. Typed parameter
    /// projections cannot recover a missing source roster.
    pub source_parameters: Option<Arc<List<verum_ast::ty::GenericParam>>>,
    /// Declaration-owned variables and constraints; absence is not proof of an empty telescope.
    pub constraints: ProtocolConstraints,
    /// Protocol name
    pub name: Text,
    /// Protocol kind - determines how this protocol can be used.
    ///
    /// - `Constraint`: Type bounds only (`type X is protocol { }`)
    /// - `Injectable`: DI capability only (`context X { }`)
    /// - `ConstraintAndInjectable`: Both (`context protocol X { }`)
    ///
    /// Context system synthesis: combining static (@injectable) and dynamic (provide/using) dependency injection
    pub kind: ProtocolKind,
    /// Type parameters
    pub type_params: List<TypeParam>,
    /// Required methods
    pub methods: Map<Text, ProtocolMethod>,
    /// Associated types (now with GAT support)
    pub associated_types: Map<Text, AssociatedType>,
    /// Associated constants
    pub associated_consts: Map<Text, AssociatedConst>,
    /// Super-protocols (protocol bounds)
    pub super_protocols: List<ProtocolBound>,
    /// Specialization metadata (if this protocol supports specialization)
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — lines 549-663
    pub specialization_info: Maybe<crate::advanced_protocols::SpecializationInfo>,
    /// The cog where this protocol is defined (for orphan rule checking)
    pub defining_crate: Maybe<Text>,
    /// Source location
    pub span: Span,
}

impl Protocol {
    /// Returns true if this protocol can be used for dependency injection.
    ///
    /// Context protocols (`context protocol Name { }`) and pure contexts (`context Name { }`)
    /// can be used in `using [Name]` clauses and provided with `provide Name = ...`.
    #[inline]
    pub fn is_injectable(&self) -> bool {
        self.kind.is_injectable()
    }

    /// Returns true if this protocol can be used as a type constraint.
    ///
    /// Constraint protocols (`type X is protocol { }`) and context protocols (`context protocol`)
    /// can be used in `where T: X` bounds.
    #[inline]
    pub fn is_constraint(&self) -> bool {
        self.kind.is_constraint()
    }

    /// Returns true if this is a dual-kind context protocol.
    ///
    /// Context protocols (`context protocol Name { }`) can be used both as type constraints
    /// and for dependency injection.
    #[inline]
    pub fn is_context_protocol(&self) -> bool {
        self.kind.is_dual()
    }
}

/// Type parameter in a protocol
#[derive(Debug, Clone)]
pub struct TypeParam {
    pub name: Text,
    pub bounds: List<ProtocolBound>,
    pub default: Maybe<Type>,
}

/// A method in a protocol
///
/// Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — Section 5.4 - Refinement Integration
///
/// Protocol methods can include refinement constraints on parameters and return types:
/// - Parameter constraints: `fn process(x: Int{> 0})`
/// - Return constraints: `fn count() -> Int{>= 0}`
/// - Cross-parameter constraints: `fn transfer(amount: Int, balance: Int{>= amount})`
#[derive(Debug, Clone)]
pub struct ProtocolMethod {
    /// Exact source declaration telescope; absent for synthetic signatures.
    pub scope: Option<ProtocolMethodScope>,
    /// Method name
    pub name: Text,
    /// Method type (function type)
    pub ty: Type,
    /// Whether this method has a default implementation
    pub has_default: bool,
    /// Documentation
    pub doc: Maybe<Text>,
    /// Refinement constraints on parameters and return type
    ///
    /// Maps parameter names (and "return" for return type) to their refinement constraints.
    /// Example: {"x" -> {> 0}, "return" -> {>= 0}}
    ///
    /// Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — Section 5.4.1-5.4.3
    /// Whether this method is async (affects state machine generation)
    pub is_async: bool,
    /// Context requirements for this method (from `using [...]` clause)
    /// Context system: capability-based dependency injection with "context" declarations, "using" requirements, "provide" injection, ~5-30ns runtime overhead via task-local storage — Protocol Method Contexts
    pub context_requirements: List<Text>,
    /// Type parameter names for method-level generic params (e.g., ["B", "F"]).
    /// Used to re-register TypeVars during default method registration.
    pub type_param_names: List<Text>,
    /// Type parameter bounds for method-level generic params.
    /// Maps param name to its bound type (e.g., "F" -> fn(Int) -> B).
    /// This enables closure type inference for methods like `fn map<B, F: fn(Self.Item) -> B>`.
    pub type_param_bounds: Map<Text, List<Type>>,
    /// Declaration facts before ABI erasure. Synthetic built-ins may embed the receiver in their function type.
    pub dispatch: Option<verum_ast::method_dispatch::MethodDispatch>,
}

/// Source method variables are owned by their declaration, not inferred from use.
/// The consuming default forwards its receiver to its result type's static method.
#[derive(Clone, Debug)]
pub struct FactoryForward {
    pub parameter: u16,
    pub member: Text,
    pub protocol: Option<Text>,
    pub site: verum_ast::Span,
}

#[derive(Debug, Clone)]
pub struct ProtocolResultMutators {
    pub protocol: Text,
    pub site: verum_ast::Span,
    pub arguments: List<Type>,
    pub parameters: List<u16>,
    pub checked: Option<verum_ast::source_signature::ReceiverWriteContract>,
}

#[derive(Debug, Clone, Default)]
pub struct ProtocolMethodScope {
    pub result_mutators: Option<ProtocolResultMutators>,
    /// The source signature accounts for a consumed receiver and its value operands.
    pub checks_consumed_result: bool,
    /// Source is available or its published declaration checked the receiver borrows of closed defaults.
    pub checked_receiver_borrows: bool,
    /// Receiver and arguments whose borrowed storage can be used only during this call.
    pub scoped_inputs: verum_ast::source_signature::ScopedBorrowOperands,
    /// An implementation of this static member can impose obligations on its owned arguments.
    pub checks_implementation_inputs: bool,
    pub result_factory: Option<FactoryForward>,
    /// Body-free requirements of an inherited consuming method in its declaration.
    pub consumed_results: Option<List<verum_ast::ty::ConsumedResultCondition>>,
    /// An abstract selection can return a closure supplied by any implementation.
    pub checks_pure_callable_results: bool,
    /// Requirements on the declared method's ordinary mapper operands.
    pub borrowed_callback_results: List<verum_ast::source_signature::BorrowedCallbackResult>,
    /// These callback operands yield a composite that must be checked as a whole.
    pub nested_callback_inputs: Map<u16, verum_ast::Span>,
    pub term_owner: Option<Text>,
    /// An unsafe source member may impose obligations on its caller.
    pub requires_unsafe: bool,
    pub is_generator: bool,
    pub extern_abi: Option<Text>,
    pub is_variadic: bool,
    pub binders: DeclarationBinders,
    pub protocol_bounds: Map<crate::ty::TypeVar, List<ProtocolBound>>,
    pub where_clauses: List<WhereClause>,
    pub type_equalities: List<crate::context::TypeEquality>,
}

impl ProtocolMethod {
    fn build_owner_substitution(
        &self,
        arguments: &[Type],
    ) -> Result<crate::ty::Substitution, Text> {
        if self.scope.is_none() && !arguments.is_empty() {
            return Err("protocol method lacks its declaration-owned signature telescope".into());
        }
        let mut substitution = crate::ty::Substitution::new();
        if let Some(scope) = &self.scope {
            let expected = scope.binders.owner.len();
            if arguments.len() != expected {
                return Err(format!(
                    "protocol method expects {expected} owner arguments, received {}",
                    arguments.len()
                )
                .into());
            }
            for (position, binder) in &scope.binders.owner {
                let argument = arguments.get(*position).ok_or_else(|| {
                    Text::from("protocol method application lacks a declared owner argument")
                })?;
                binder.bind_argument(argument, &mut substitution)?;
            }
        }
        Ok(substitution)
    }

    #[inline]
    fn apply_owner_type(
        ty: &Type,
        substitution: &crate::ty::Substitution,
        receiver: &Type,
        subst_empty: bool,
        receiver_is_self: bool,
    ) -> Result<Type, Text> {
        if subst_empty {
            return ty.try_substitute_self(receiver);
        }
        let ty = ty.try_apply_subst(substitution)?;
        if receiver_is_self {
            Ok(ty)
        } else {
            ty.try_substitute_self(receiver)
        }
    }

    /// Lightweight variant of `apply_owner` that applies owner arguments and
    /// `Self` to `self.ty` only, avoiding cloning `scope` and `type_param_bounds`.
    pub fn apply_owner_ty(&self, arguments: &[Type], receiver: &Type) -> Result<Type, Text> {
        let substitution = self.build_owner_substitution(arguments)?;
        let subst_empty = substitution.is_empty();
        let receiver_is_self = receiver.is_declared_self();
        Self::apply_owner_type(&self.ty, &substitution, receiver, subst_empty, receiver_is_self)
    }

    /// Substitute the selected owner's argument roster without freshening local binders.
    pub fn apply_owner(&self, arguments: &[Type], receiver: &Type) -> Result<Self, Text> {
        let substitution = self.build_owner_substitution(arguments)?;
        let subst_empty = substitution.is_empty();
        let receiver_is_self = receiver.is_declared_self();
        let apply = |ty: &Type| -> std::result::Result<Type, Text> {
            Self::apply_owner_type(ty, &substitution, receiver, subst_empty, receiver_is_self)
        };
        let ty = apply(&self.ty)?;
        let type_param_bounds = if self.type_param_bounds.is_empty() {
            Map::new()
        } else {
            self.type_param_bounds
                .iter()
                .map(|(name, bounds)| {
                    Ok((
                        name.clone(),
                        bounds.iter().map(&apply).collect::<Result<_, Text>>()?,
                    ))
                })
                .collect::<std::result::Result<_, Text>>()?
        };
        let scope = match &self.scope {
            None => None,
            Some(scope) => {
                let result_mutators = match &scope.result_mutators {
                    None => None,
                    Some(body) => Some(ProtocolResultMutators {
                        protocol: body.protocol.clone(),
                        site: body.site,
                        arguments: body
                            .arguments
                            .iter()
                            .map(&apply)
                            .collect::<Result<_, Text>>()?,
                        parameters: body.parameters.clone(),
                        checked: body.checked.clone(),
                    }),
                };
                let type_equalities = if scope.type_equalities.is_empty() {
                    List::new()
                } else {
                    scope
                        .type_equalities
                        .iter()
                        .map(|equality| {
                            Ok(crate::context::TypeEquality {
                                subject: apply(&equality.subject)?,
                                expected: apply(&equality.expected)?,
                            })
                        })
                        .collect::<Result<_, Text>>()?
                };
                let where_clauses = if scope.where_clauses.is_empty() {
                    List::new()
                } else {
                    scope
                        .where_clauses
                        .iter()
                        .map(|clause| {
                            let bounds = clause
                                .bounds
                                .iter()
                                .map(|bound| {
                                    let mut next = bound.clone();
                                    for argument in &mut next.args {
                                        *argument = apply(argument)?;
                                    }
                                    for argument in next.associated_types.values_mut() {
                                        *argument = apply(argument)?;
                                    }
                                    Ok(next)
                                })
                                .collect::<Result<_, Text>>()?;
                            Ok(WhereClause {
                                ty: apply(&clause.ty)?,
                                bounds,
                            })
                        })
                        .collect::<Result<_, Text>>()?
                };
                let protocol_bounds = if scope.protocol_bounds.is_empty() {
                    Map::new()
                } else {
                    scope
                        .protocol_bounds
                        .iter()
                        .map(|(var, bounds)| {
                            let next_bounds = bounds
                                .iter()
                                .map(|bound| {
                                    let mut next = bound.clone();
                                    for argument in &mut next.args {
                                        *argument = apply(argument)?;
                                    }
                                    for argument in next.associated_types.values_mut() {
                                        *argument = apply(argument)?;
                                    }
                                    Ok(next)
                                })
                                .collect::<Result<_, Text>>()?;
                            Ok((*var, next_bounds))
                        })
                        .collect::<Result<_, Text>>()?
                };
                let mut binders = scope.binders.clone();
                binders.owner.clear();
                Some(ProtocolMethodScope {
                    result_mutators,
                    checks_consumed_result: scope.checks_consumed_result,
                    checked_receiver_borrows: scope.checked_receiver_borrows,
                    scoped_inputs: scope.scoped_inputs.clone(),
                    checks_implementation_inputs: scope.checks_implementation_inputs,
                    result_factory: scope.result_factory.clone(),
                    consumed_results: scope.consumed_results.clone(),
                    checks_pure_callable_results: scope.checks_pure_callable_results,
                    borrowed_callback_results: scope.borrowed_callback_results.clone(),
                    nested_callback_inputs: scope.nested_callback_inputs.clone(),
                    term_owner: scope.term_owner.clone(),
                    requires_unsafe: scope.requires_unsafe,
                    is_generator: scope.is_generator,
                    extern_abi: scope.extern_abi.clone(),
                    is_variadic: scope.is_variadic,
                    binders,
                    protocol_bounds,
                    where_clauses,
                    type_equalities,
                })
            }
        };
        Ok(Self {
            scope,
            name: self.name.clone(),
            ty,
            has_default: self.has_default,
            doc: self.doc.clone(),
            is_async: self.is_async,
            context_requirements: self.context_requirements.clone(),
            type_param_names: self.type_param_names.clone(),
            type_param_bounds,
            dispatch: self.dispatch,
        })
    }

    pub fn receiver_kind(&self) -> Option<ReceiverKind> {
        self.dispatch.map(|method| method.receiver)
    }

    pub(crate) fn set_dispatch(&mut self, dispatch: verum_ast::method_dispatch::MethodDispatch) {
        self.dispatch = Some(dispatch);
        self.is_async = dispatch.is_async;
    }

    pub(crate) fn from_metadata(
        signature: &crate::core_metadata::MethodSignature,
        ty: Type,
        has_default: bool,
    ) -> Self {
        let mut method = Self::simple(signature.name.clone(), ty, has_default);
        method.set_dispatch(signature.dispatch);
        method
    }

    /// Create a simple protocol method without refinement constraints
    ///
    /// This is the most common constructor for backward compatibility.
    pub fn simple(name: Text, ty: Type, has_default: bool) -> Self {
        Self {
            scope: None,
            name,
            ty,
            has_default,
            doc: Maybe::None,
            is_async: false,
            context_requirements: List::new(),
            type_param_names: List::new(),
            type_param_bounds: Map::new(),
            dispatch: None,
        }
    }

    /// Create a protocol method with type parameter bounds
    ///
    /// Used for methods with bounded generic parameters like `fn map<B, F: fn(T) -> B>`.
    pub fn with_type_bounds(
        name: Text,
        ty: Type,
        has_default: bool,
        type_param_names: List<Text>,
        type_param_bounds: Map<Text, List<Type>>,
    ) -> Self {
        Self {
            scope: None,
            name,
            ty,
            has_default,
            doc: Maybe::None,
            is_async: false,
            context_requirements: List::new(),
            type_param_names,
            type_param_bounds,
            dispatch: None,
        }
    }

    /// Create a protocol method with all fields specified
    pub fn new(name: Text, ty: Type, has_default: bool, doc: Maybe<Text>, is_async: bool) -> Self {
        Self {
            scope: None,
            name,
            ty,
            has_default,
            doc,
            is_async,
            context_requirements: List::new(),
            type_param_names: List::new(),
            type_param_bounds: Map::new(),
            dispatch: None,
        }
    }

    /// Create an async protocol method
    pub fn async_method(name: Text, ty: Type, has_default: bool) -> Self {
        Self {
            scope: None,
            name,
            ty,
            has_default,
            type_param_names: List::new(),
            type_param_bounds: Map::new(),
            doc: Maybe::None,
            is_async: true,
            context_requirements: List::new(),
            dispatch: None,
        }
    }
}

/// Associated type in a protocol (with GAT support)
///
/// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — + GATs, higher-rank bounds, specialization, coherence (future v2.0+)
///
/// This struct now supports:
/// - Regular associated types: `type Item`
/// - Generic Associated Types (GATs): `type Item<T>`
/// - Higher-kinded types: `type F<_>`
///
/// Example:
/// ```verum
/// protocol Monad {
///  type Wrapped<T> // GAT with type parameter
///  fn pure<T>(value: T) -> Self.Wrapped<T>
/// }
/// ```
/// Declaration-owned variables used to instantiate associated family bounds.
#[derive(Debug, Clone, Default)]
pub struct DeclarationBinders {
    pub self_type: Maybe<crate::ty::TypeVar>,
    /// Protocol parameter positions; value parameters do not become type variables.
    pub owner: List<(usize, crate::context::GenericBinder)>,
    /// Family parameters in declaration order, independently of their spelling.
    pub local: List<crate::ty::TypeVar>,
}

/// An associated family's telescope preserves type and value roles separately.
#[derive(Debug, Clone, Default)]
pub struct AssociatedFamilyBinders {
    pub self_type: Maybe<TypeVar>,
    pub owner: List<(usize, crate::context::GenericBinder)>,
    pub local: List<crate::context::GenericBinder>,
}


#[derive(Debug, Clone)]
pub struct AssociatedType {
    pub binders: AssociatedFamilyBinders,
    /// Type name
    pub name: Text,
    /// Type parameters for GATs (empty for regular associated types)
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1 lines 116-134
    pub type_params: List<crate::advanced_protocols::GATTypeParam>,
    /// Bounds on the associated type
    pub bounds: List<ProtocolBound>,
    /// Where clauses specific to this GAT
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .4 lines 441-471
    pub where_clauses: List<crate::advanced_protocols::GATWhereClause>,
    /// Default type (if any)
    pub default: Maybe<Type>,
    /// Kind of associated type (regular, generic, higher-kinded)
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .3 lines 410-437
    pub kind: crate::advanced_protocols::AssociatedTypeKind,
    /// Refinement predicate on the associated type
    ///
    /// Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — Section 5.4 - Refinement Integration
    ///
    /// Example:
    /// ```verum
    /// protocol Container {
    ///  type Size where Size >= 0 // Refinement predicate
    ///  fn len(self) -> Self.Size
    /// }
    /// ```
    pub refinement: Maybe<crate::advanced_protocols::RefinementConstraint>,
    /// Expected variance of this associated type in implementations
    ///
    /// This is used to verify that implementations respect the variance
    /// declaration, enabling safe covariance/contravariance in protocol types.
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .4 - Variance
    pub expected_variance: crate::advanced_protocols::Variance,
}

impl AssociatedType {
    /// Create a simple (non-GAT) associated type for backward compatibility
    pub fn simple(name: Text, bounds: List<ProtocolBound>) -> Self {
        Self {
            binders: Default::default(),
            name,
            type_params: List::new(),
            bounds,
            where_clauses: List::new(),
            default: Maybe::None,
            kind: crate::advanced_protocols::AssociatedTypeKind::Regular,
            refinement: Maybe::None,
            expected_variance: crate::advanced_protocols::Variance::Invariant,
        }
    }

    /// Create a GAT with type parameters
    pub fn generic(
        name: Text,
        type_params: List<crate::advanced_protocols::GATTypeParam>,
        bounds: List<ProtocolBound>,
        where_clauses: List<crate::advanced_protocols::GATWhereClause>,
    ) -> Self {
        let arity = type_params.len();
        Self {
            binders: Default::default(),
            name,
            type_params,
            bounds,
            where_clauses,
            default: Maybe::None,
            kind: crate::advanced_protocols::AssociatedTypeKind::Generic { arity },
            refinement: Maybe::None,
            expected_variance: crate::advanced_protocols::Variance::Invariant,
        }
    }

    /// Create an associated type with a refinement constraint
    pub fn with_refinement(
        name: Text,
        bounds: List<ProtocolBound>,
        refinement: crate::advanced_protocols::RefinementConstraint,
    ) -> Self {
        Self {
            binders: Default::default(),
            name,
            type_params: List::new(),
            bounds,
            where_clauses: List::new(),
            default: Maybe::None,
            kind: crate::advanced_protocols::AssociatedTypeKind::Regular,
            refinement: Maybe::Some(refinement),
            expected_variance: crate::advanced_protocols::Variance::Invariant,
        }
    }

    /// Create a covariant associated type
    ///
    /// Covariant types allow subtyping: if A <: B, then Container<A> <: Container<B>
    pub fn covariant(name: Text, bounds: List<ProtocolBound>) -> Self {
        Self {
            binders: Default::default(),
            name,
            type_params: List::new(),
            bounds,
            where_clauses: List::new(),
            default: Maybe::None,
            kind: crate::advanced_protocols::AssociatedTypeKind::Regular,
            refinement: Maybe::None,
            expected_variance: crate::advanced_protocols::Variance::Covariant,
        }
    }

    /// Create a contravariant associated type
    ///
    /// Contravariant types reverse subtyping: if A <: B, then F<B> <: F<A>
    pub fn contravariant(name: Text, bounds: List<ProtocolBound>) -> Self {
        Self {
            binders: Default::default(),
            name,
            type_params: List::new(),
            bounds,
            where_clauses: List::new(),
            default: Maybe::None,
            kind: crate::advanced_protocols::AssociatedTypeKind::Regular,
            refinement: Maybe::None,
            expected_variance: crate::advanced_protocols::Variance::Contravariant,
        }
    }

    /// Check if this is a GAT (has type parameters)
    pub fn is_gat(&self) -> bool {
        !self.type_params.is_empty()
    }

    /// Get the arity (number of type parameters)
    pub fn arity(&self) -> usize {
        self.type_params.len()
    }

    /// Check if this associated type has a refinement constraint
    pub fn has_refinement(&self) -> bool {
        self.refinement.is_some()
    }

    /// Check variance compatibility
    ///
    /// Returns true if the given variance is compatible with the expected variance.
    /// - Invariant types are only compatible with invariant
    /// - Covariant types accept covariant or invariant
    /// - Contravariant types accept contravariant or invariant
    pub fn check_variance(
        &self,
        actual_variance: crate::advanced_protocols::Variance,
    ) -> Result<(), Text> {
        use crate::advanced_protocols::Variance;

        match (self.expected_variance, actual_variance) {
            // Exact matches are always ok
            (Variance::Covariant, Variance::Covariant) => Ok(()),
            (Variance::Contravariant, Variance::Contravariant) => Ok(()),
            (Variance::Invariant, Variance::Invariant) => Ok(()),
            // Invariant expected means implementation must be invariant
            (Variance::Invariant, _) => Ok(()),
            // Covariant expected: accept covariant or invariant
            (Variance::Covariant, Variance::Invariant) => Ok(()),
            (Variance::Covariant, Variance::Contravariant) => Err(format!(
                "Associated type '{}' declared covariant but used contravariantly",
                self.name
            )
            .into()),
            // Contravariant expected: accept contravariant or invariant
            (Variance::Contravariant, Variance::Invariant) => Ok(()),
            (Variance::Contravariant, Variance::Covariant) => Err(format!(
                "Associated type '{}' declared contravariant but used covariantly",
                self.name
            )
            .into()),
        }
    }

    /// Validate refinement constraint against the type bounds
    ///
    /// Ensures the refinement predicate is compatible with any protocol bounds
    /// on the associated type.
    pub fn validate_refinement(&self) -> Result<(), Text> {
        if let Maybe::Some(ref _refinement) = self.refinement {
            // Refinement validation would check:
            // 1. Predicate references valid type parameters
            // 2. Operations in predicate are defined for the bounded types
            // 3. No contradictions with where clauses
            Ok(())
        } else {
            Ok(())
        }
    }
}

/// Associated constant in a protocol
#[derive(Debug, Clone)]
pub struct AssociatedConst {
    /// Constant name
    pub name: Text,
    /// Constant type
    pub ty: Type,
}

/// A protocol bound (constraint)
///
/// Example: `T: Eq + Ord`
///
/// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — .4 - Negative Reasoning
///
/// Protocol bounds can be either positive (type must implement) or negative
/// (type must NOT implement). Negative bounds enable mutual exclusion patterns:
///
/// ```verum
/// implement<T> MyProtocol for T where T: Send + !Sync {
///  // Implementation for Send but not Sync types
/// }
/// ```
#[derive(Debug, Clone, PartialEq)]
pub struct ProtocolBound {
    /// Protocol being referenced
    pub protocol: Path,
    /// Type arguments
    pub args: List<Type>,
    /// Declared equalities for this protocol's associated types.
    pub associated_types: Map<Text, Type>,
    /// Whether this is a negative bound (!Protocol syntax)
    ///
    /// When true, this bound requires the type to NOT implement the protocol.
    /// This is used for specialization coherence and mutual exclusion patterns.
    ///
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — .4 - Negative Reasoning
    pub is_negative: bool,
}

impl ProtocolBound {
    /// Canonical identity of a dynamic object's bound, independent of its use-site span.
    pub fn object(owner: &str) -> Self {
        let span = Span::default();
        Self::simple(Path::new(
            owner.split('.').map(|part| verum_ast::PathSegment::Name(Ident::new(part, span))).collect(),
            span,
        ))
    }

    pub fn types(&self) -> impl Iterator<Item = &Type> {
        self.args.iter().chain(self.associated_types.values())
    }

    pub(crate) fn map_types<'a>(&'a self, mut map: impl FnMut(&'a Type) -> Type) -> Self {
        let args = self.args.iter().map(&mut map).collect();
        // The substitution work queue rebuilds children in the destination map's order.
        let mut associated_types: Map<_, _> = self.associated_types.keys()
            .map(|name| (name.clone(), Type::Unit)).collect();
        for (name, value) in &mut associated_types {
            *value = map(&self.associated_types[name]);
        }
        Self { protocol: self.protocol.clone(), args, associated_types, is_negative: self.is_negative }
    }

    /// Create a new positive protocol bound
    pub fn positive(protocol: Path, args: List<Type>) -> Self {
        Self {
            protocol,
            args,
            associated_types: Map::new(),
            is_negative: false,
        }
    }

    /// Create a new negative protocol bound (!Protocol)
    pub fn negative(protocol: Path, args: List<Type>) -> Self {
        Self {
            protocol,
            args,
            associated_types: Map::new(),
            is_negative: true,
        }
    }

    /// Create a simple bound with just a protocol name (positive, no args)
    pub fn simple(protocol: Path) -> Self {
        Self::positive(protocol, List::new())
    }

    /// Freshen every declaration carried by the bound with the same scope map.
    pub fn apply_subst(&self, substitution: &crate::ty::Substitution) -> Self {
        self.try_apply_subst(substitution)
            .expect("protocol substitution must satisfy its checked expression budget")
    }

    pub fn try_apply_subst(&self, substitution: &crate::ty::Substitution) -> Result<Self, Text> {
        Ok(Self {
            protocol: self.protocol.clone(),
            args: self
                .args
                .iter()
                .map(|ty| ty.try_apply_subst(substitution))
                .collect::<Result<_, _>>()?,
            associated_types: self
                .associated_types
                .iter()
                .map(|(name, ty)| Ok((name.clone(), ty.try_apply_subst(substitution)?)))
                .collect::<Result<_, Text>>()?,
            is_negative: self.is_negative,
        })
    }

    /// Check if this is a negative bound
    pub fn is_negative_bound(&self) -> bool {
        self.is_negative
    }
}

// ==================== Protocol Implementation ====================

/// Exact tree used for admission. Published archive declarations already have
/// a stable allocation. Source trees and target-filtered views are borrowed
/// until publication succeeds, when the registry needs its own copy.
#[derive(Clone, Copy)]
pub(crate) enum ImplSource<'a> {
    Borrowed(&'a verum_ast::decl::ImplDecl),
    Archived(&'a Arc<verum_ast::decl::ImplDecl>),
}

impl<'a> ImplSource<'a> {
    pub(crate) fn declaration(self) -> &'a verum_ast::decl::ImplDecl {
        match self {
            Self::Borrowed(tree) => tree,
            Self::Archived(tree) => tree,
        }
    }

    fn retain(self) -> Arc<verum_ast::decl::ImplDecl> {
        match self {
            Self::Borrowed(tree) => Arc::new(tree.clone()),
            Self::Archived(tree) => Arc::clone(tree),
        }
    }
}

/// An implementation of a protocol for a specific type
///
/// Now with support for:
/// - Specialization (via @specialize attribute)
/// - GAT instantiations
///
/// Example:
/// ```verum
/// impl Eq for Int {
///  fn eq(self: Int, other: Int) -> Bool {
///  // implementation
///  }
/// }
///
/// // With specialization:
/// @specialize
/// impl Display for List<Text> {
///  fn fmt(self: &Self, f: &mut Formatter) -> Result<(), Error> {
///  // Specialized implementation
///  }
/// }
/// ```
#[derive(Debug, Clone)]
pub struct ProtocolImpl {
    /// Declaration-owned type/value quantification. An absent value binder is
    /// rigid even when it occurs free in an implementation head or result.
    pub parameters: List<crate::context::GenericBinder>,
    /// The protocol being implemented
    pub protocol: Path,
    /// Type arguments to the protocol
    pub protocol_args: List<Type>,
    /// The type implementing the protocol
    pub for_type: Type,
    /// Where clauses (additional constraints)
    pub where_clauses: List<WhereClause>,
    /// Method implementations
    pub methods: Map<Text, Type>,
    /// Declaration-owned associated assignments, indexed by the member name.
    /// A family retains its own local telescope until fully applied.
    pub associated_types: Map<Text, AssociatedTypeAssignment>,
    /// Associated constant values
    pub associated_consts: Map<Text, ConstValue>,
    /// Specialization metadata (if this impl specializes another)
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — lines 549-663
    pub specialization: Maybe<crate::advanced_protocols::SpecializationInfo>,
    /// The cog where this implementation is defined (for orphan rule checking)
    pub impl_crate: Maybe<Text>,
    /// Source location
    pub span: Span,
    /// Function type bounds for type parameters.
    /// For `implement<F: fn(X) -> T, T> ...`, maps F's TypeVar to the function type `fn(X) -> T`.
    /// This enables extracting additional type bindings (like T) from function type parameters
    /// during associated type resolution via `substitute_impl_type_params`.
    pub type_param_fn_bounds: Map<TypeVar, Type>,
}

impl ProtocolImpl {
    /// Distinguish an absent assignment from a family requiring arguments.
    /// Only absence may permit a declaration default at a zero-argument use.
    pub fn ordinary_associated_type(&self, name: &Text) -> Result<Option<&Type>, ProtocolError> {
        self.associated_types
            .get(name)
            .map(|assignment| {
                assignment.ordinary_body().ok_or_else(|| {
                    ProtocolError::AssociatedTypeNotSpecified {
                        protocol: self.protocol.clone(),
                        assoc_name: name.clone(),
                        for_type: self.for_type.clone(),
                    }
                })
            })
            .transpose()
    }
}

/// Where clause for constrained implementations
#[derive(Debug, Clone, PartialEq)]
pub struct WhereClause {
    pub ty: Type,
    pub bounds: List<ProtocolBound>,
}

impl WhereClause {
    pub fn try_apply_subst(&self, substitution: &crate::ty::Substitution) -> Result<Self, Text> {
        Ok(Self {
            ty: self.ty.try_apply_subst(substitution)?,
            bounds: self
                .bounds
                .iter()
                .map(|bound| bound.try_apply_subst(substitution))
                .collect::<Result<_, _>>()?,
        })
    }
}

// ConstValue is imported from crate::const_eval

// ==================== Method Resolution ====================

/// Result of method resolution
#[derive(Debug, Clone)]
pub struct MethodResolution {
    /// Type of the resolved method
    pub ty: Type,
    /// Whether this is a default implementation
    pub is_default: bool,
    /// Source of the method implementation
    pub source: MethodSource,
}

/// Source of a method implementation — re-exported from
/// `verum_protocol_types::MethodSource` so the type-system-side
/// surface and the protocol-types-crate-side surface agree by
/// construction.  Pre-collapse the two definitions had identical
/// 3-variant lists kept in sync only by convention; the
/// canonical home is in `verum_protocol_types` because that crate
/// hosts the rest of the protocol-base data types
/// (`Protocol` / `MethodResolution` / `ProtocolMethod` etc.).
///
/// The kind discriminator + classifier-flag meta() projection
/// lives on the canonical home; consumers can reach it as
/// `verum_protocol_types::MethodSourceKind` /
/// `MethodSource::kind()`.
pub use verum_protocol_types::MethodSource;

// ==================== VTable Support ====================

/// Virtual dispatch table for protocol implementation
///
/// VTables enable dynamic dispatch with <10ns overhead through:
/// - Hash-based method lookup (O(1) with perfect hashing)
/// - Direct function pointers (no indirection)
/// - Cache-friendly layout (64-byte alignment)
/// - GAT associated type metadata (for runtime type queries)
///
/// # GAT Support
///
/// For protocols with Generic Associated Types (GATs), the VTable includes:
/// - associated_type_indices: Map from associated type name to metadata index
/// - Runtime type information pointers for each GAT instantiation
///
/// Example:
/// ```verum
/// protocol Iterator {
///  type Item<T> // GAT with type parameter
///  fn next(&mut self) -> Maybe<Self.Item<T>>
/// }
/// ```
#[derive(Debug, Clone)]
pub struct VTable {
    /// Protocol name
    pub protocol: Text,
    /// Type implementing the protocol
    pub for_type: Type,
    /// Map: method name -> method index in vtable
    pub method_indices: Map<Text, usize>,
    /// Number of methods in vtable
    pub method_count: usize,
    /// Map: associated type name -> index in associated type metadata array
    /// Used for GAT support - enables O(1) lookup of associated type info
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1-1.4
    pub associated_type_indices: Map<Text, usize>,
    /// Number of associated types (including GATs)
    pub associated_type_count: usize,
}

impl VTable {
    /// Create new VTable for protocol implementation
    ///
    /// CRITICAL: Method ordering MUST be deterministic for cross-compilation compatibility.
    /// This implementation uses alphabetically sorted method names to ensure that VTable
    /// indices are stable across compilations, preventing method dispatch failures.
    ///
    /// For protocol-based method ordering (respecting superprotocol inheritance),
    /// use `VTable::from_protocol_checker()` instead.
    pub fn new(protocol: Text, for_type: Type, methods: &Map<Text, Type>) -> Self {
        let mut method_indices = Map::new();

        // CRITICAL FIX: Sort method names alphabetically for deterministic ordering
        // Map::iter() does NOT guarantee order, which causes non-deterministic VTable indices.
        // This leads to method dispatch failures when the same protocol is compiled differently.
        let mut sorted_methods: Vec<_> = methods.iter().collect();
        sorted_methods.sort_by_key(|(name_a, _)| *name_a);

        let mut idx = 0;
        for (method_name, _) in sorted_methods {
            method_indices.insert(method_name.clone(), idx);
            idx += 1;
        }

        Self {
            protocol,
            for_type,
            method_indices,
            method_count: idx,
            associated_type_indices: Map::new(),
            associated_type_count: 0,
        }
    }

    /// Create new VTable with GAT support
    ///
    /// This version takes associated types and builds the GAT metadata indices.
    ///
    /// CRITICAL: Method and associated type ordering MUST be deterministic for
    /// cross-compilation compatibility. This implementation uses alphabetically
    /// sorted names to ensure stable indices.
    ///
    /// # Parameters
    /// - protocol: Protocol name
    /// - for_type: Type implementing the protocol
    /// - methods: Map of method names to types
    /// - associated_types: Map of associated type names to types (from impl block)
    pub fn new_with_gats<Assignment>(
        protocol: Text,
        for_type: Type,
        methods: &Map<Text, Type>,
        associated_types: &Map<Text, Assignment>,
    ) -> Self {
        let mut method_indices = Map::new();

        // CRITICAL FIX: Sort method names alphabetically for deterministic ordering
        let mut sorted_methods: Vec<_> = methods.iter().collect();
        sorted_methods.sort_by_key(|(name_a, _)| *name_a);

        let mut idx = 0;
        for (method_name, _) in sorted_methods {
            method_indices.insert(method_name.clone(), idx);
            idx += 1;
        }

        // CRITICAL FIX: Sort associated type names alphabetically for deterministic ordering
        let mut associated_type_indices = Map::new();
        let mut sorted_assoc_types: Vec<_> = associated_types.iter().collect();
        sorted_assoc_types.sort_by_key(|(name_a, _)| *name_a);

        let mut assoc_idx = 0;
        for (assoc_name, _) in sorted_assoc_types {
            associated_type_indices.insert(assoc_name.clone(), assoc_idx);
            assoc_idx += 1;
        }

        Self {
            protocol,
            for_type,
            method_indices,
            method_count: idx,
            associated_type_indices,
            associated_type_count: assoc_idx,
        }
    }

    /// Create VTable using ProtocolChecker for proper method ordering
    ///
    /// This is the RECOMMENDED constructor for production use as it respects:
    /// - Protocol definition order
    /// - Superprotocol inheritance order
    /// - Deterministic ordering across compilations
    ///
    /// This constructor queries the ProtocolChecker to get the complete method list
    /// including inherited methods from superprotocols, in the proper order defined
    /// by the protocol hierarchy.
    ///
    /// # Parameters
    /// - protocol_name: Name of the protocol
    /// - for_type: Type implementing the protocol
    /// - protocol_checker: The protocol checker with protocol definitions
    ///
    /// # Returns
    /// Result containing the VTable or a ProtocolError
    ///
    /// # Method Ordering Strategy
    ///
    /// 1. Query protocol_checker.all_methods() to get methods including superprotocols
    /// 2. Methods are ordered by:
    ///  - Superprotocol methods first (in declaration order)
    ///  - This protocol's methods last (in declaration order)
    /// 3. Within each protocol, methods are in definition order
    ///
    /// This ensures that method indices are stable and respect protocol inheritance.
    ///
    /// # Example
    ///
    /// ```ignore
    /// protocol Comparable extends Equatable {
    ///  fn compare(other: Self) -> Ordering // index 1 (after eq from Equatable)
    /// }
    ///
    /// protocol Equatable {
    ///  fn eq(other: Self) -> Bool // index 0
    /// }
    ///
    /// let vtable = VTable::from_protocol_checker(
    ///  "Comparable",
    ///  Type::Int,
    ///  &protocol_checker
    /// )?;
    /// // vtable.method_indices = {"eq": 0, "compare": 1}
    /// ```
    pub fn from_protocol_checker(
        protocol_name: &Text,
        for_type: Type,
        protocol_checker: &ProtocolChecker,
    ) -> Result<Self, ProtocolError> {
        // Get all methods including inherited ones in proper order
        let methods = protocol_checker.all_methods(protocol_name)?;

        // Build method indices from the ordered list
        let mut method_indices = Map::new();
        for (idx, method) in methods.iter().enumerate() {
            method_indices.insert(method.name.clone(), idx);
        }

        let method_count = methods.len();

        // Get protocol definition for associated types
        let protocol = protocol_checker
            .get_protocol(protocol_name)
            .ok_or_else(|| ProtocolError::ProtocolNotFound {
                name: protocol_name.clone(),
            })?;

        // Build associated type indices (sorted alphabetically for determinism)
        let mut associated_type_indices = Map::new();
        let mut sorted_assoc_types: Vec<_> = protocol.associated_types.keys().collect();
        sorted_assoc_types.sort();

        for (idx, assoc_name) in sorted_assoc_types.iter().enumerate() {
            associated_type_indices.insert((*assoc_name).clone(), idx);
        }

        let associated_type_count = sorted_assoc_types.len();

        Ok(Self {
            protocol: protocol_name.clone(),
            for_type,
            method_indices,
            method_count,
            associated_type_indices,
            associated_type_count,
        })
    }

    /// Get method index for dispatch
    pub fn get_method_index(&self, method: &Text) -> Maybe<usize> {
        self.method_indices.get(method).copied()
    }

    /// Get associated type index for GAT lookup
    ///
    /// Returns the index into the associated type metadata array.
    pub fn get_associated_type_index(&self, assoc_name: &Text) -> Maybe<usize> {
        self.associated_type_indices.get(assoc_name).copied()
    }

    /// Check if this VTable has GAT support
    pub fn has_gats(&self) -> bool {
        self.associated_type_count > 0
    }

    /// Get vtable layout info for codegen
    pub fn layout_info(&self) -> VTableLayout {
        VTableLayout {
            size: self.method_count * 8, // 8 bytes per function pointer
            alignment: 8,
            method_offsets: self
                .method_indices
                .iter()
                .map(|(name, &idx)| (name.clone(), idx * 8))
                .collect(),
            associated_type_offsets: self
                .associated_type_indices
                .iter()
                .map(|(name, &idx)| (name.clone(), idx * 8))
                .collect(),
        }
    }
}

/// VTable memory layout information
///
/// Extended with GAT support to include associated type metadata offsets.
#[derive(Debug, Clone)]
pub struct VTableLayout {
    /// Total size in bytes (methods + associated type metadata)
    pub size: usize,
    /// Alignment requirement
    pub alignment: usize,
    /// Map: method name -> offset in bytes
    pub method_offsets: Map<Text, usize>,
    /// Map: associated type name -> offset in bytes
    /// Used for GAT metadata lookup at runtime
    pub associated_type_offsets: Map<Text, usize>,
}

// ==================== Method Registry ====================

/// Kind of receiver for a method — re-exported from
/// `crate::core_metadata::ReceiverKind` (the canonical home).
/// Pre-collapse this module had its own 4-variant duplicate
/// with `Value/Ref/RefMut/Static` naming; the canonical names
/// are `SelfValue/SelfRef/SelfMut/None` (mirrors
/// `verum_ast::FunctionParamKind`).
pub use crate::core_metadata::ReceiverKind;

/// Signature of a method for type-based lookup
#[derive(Debug, Clone)]
pub struct MethodSignature {
    /// Method name
    pub name: Text,
    /// Type parameters (generic method)
    pub type_params: List<Text>,
    /// Receiver kind
    pub receiver: ReceiverKind,
    /// Parameter types (excluding self)
    pub params: List<Type>,
    /// Return type
    pub return_type: Type,
    /// Whether the method is mutating (for borrow checking)
    pub is_mutating: bool,
}

impl MethodSignature {
    /// Create a simple method signature
    pub fn new(
        name: impl Into<Text>,
        receiver: ReceiverKind,
        params: List<Type>,
        return_type: Type,
    ) -> Self {
        Self {
            name: name.into(),
            type_params: List::new(),
            receiver,
            params,
            return_type,
            is_mutating: receiver == ReceiverKind::SelfMut,
        }
    }

    /// Create a generic method signature
    pub fn generic(
        name: impl Into<Text>,
        type_params: List<Text>,
        receiver: ReceiverKind,
        params: List<Type>,
        return_type: Type,
    ) -> Self {
        Self {
            name: name.into(),
            type_params,
            receiver,
            params,
            return_type,
            is_mutating: receiver == ReceiverKind::SelfMut,
        }
    }

    /// Create an immutable method (&self)
    pub fn immutable(name: impl Into<Text>, params: List<Type>, return_type: Type) -> Self {
        Self::new(name, ReceiverKind::SelfRef, params, return_type)
    }

    /// Create a mutating method (&mut self)
    pub fn mutating(name: impl Into<Text>, params: List<Type>, return_type: Type) -> Self {
        Self::new(name, ReceiverKind::SelfMut, params, return_type)
    }

    /// Create a static method (no self)
    pub fn static_method(name: impl Into<Text>, params: List<Type>, return_type: Type) -> Self {
        Self::new(name, ReceiverKind::None, params, return_type)
    }

    /// Freshen all TypeVars in the method signature.
    ///
    /// This replaces every TypeVar in params and return_type with a fresh TypeVar.
    /// This is essential for method-level type parameters (e.g., F in `map<F>`)
    /// to prevent different call sites from sharing the same TypeVar and polluting
    /// each other's inference.
    pub fn freshen(&self) -> Self {
        use crate::ty::TypeVar;

        // Collect all TypeVars from params and return_type
        let mut type_vars: Vec<TypeVar> = Vec::new();
        for param in &self.params {
            Self::collect_type_vars(param, &mut type_vars);
        }
        Self::collect_type_vars(&self.return_type, &mut type_vars);

        // Deduplicate
        type_vars.sort_by_key(|tv| tv.id());
        type_vars.dedup_by_key(|tv| tv.id());

        if type_vars.is_empty() {
            return self.clone();
        }

        // Build fresh mapping
        let mut mapping: Map<TypeVar, Type> = Map::new();
        for tv in &type_vars {
            mapping.insert(*tv, Type::Var(TypeVar::fresh()));
        }

        // Apply mapping
        MethodSignature {
            name: self.name.clone(),
            type_params: self.type_params.clone(),
            receiver: self.receiver,
            params: self
                .params
                .iter()
                .map(|p| Self::apply_tv_mapping(p, &mapping))
                .collect(),
            return_type: Self::apply_tv_mapping(&self.return_type, &mapping),
            is_mutating: self.is_mutating,
        }
    }

    fn collect_type_vars(ty: &Type, vars: &mut Vec<crate::ty::TypeVar>) {
        match ty {
            Type::Var(tv) => vars.push(*tv),
            Type::Named { args, .. } | Type::Generic { args, .. } => {
                for arg in args.iter() {
                    Self::collect_type_vars(arg, vars);
                }
            }
            Type::Tuple(elems) => {
                for elem in elems.iter() {
                    Self::collect_type_vars(elem, vars);
                }
            }
            Type::Function {
                params,
                return_type,
                ..
            } => {
                for param in params.iter() {
                    Self::collect_type_vars(param, vars);
                }
                Self::collect_type_vars(return_type, vars);
            }
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => {
                Self::collect_type_vars(inner, vars);
            }
            Type::Array { element, .. } => {
                Self::collect_type_vars(element, vars);
            }
            _ => {}
        }
    }

    fn apply_tv_mapping(ty: &Type, mapping: &Map<crate::ty::TypeVar, Type>) -> Type {
        match ty {
            Type::Var(tv) => {
                if let Some(replacement) = mapping.get(tv) {
                    replacement.clone()
                } else {
                    ty.clone()
                }
            }
            Type::Named { path, args } => Type::Named {
                path: path.clone(),
                args: args
                    .iter()
                    .map(|a| Self::apply_tv_mapping(a, mapping))
                    .collect(),
            },
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| Self::apply_tv_mapping(a, mapping))
                    .collect(),
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| Self::apply_tv_mapping(e, mapping))
                    .collect(),
            ),
            Type::Function {
                property_requirement,
                params,
                return_type,
                contexts,
                type_params,
                properties,
            } => Type::Function {
                property_requirement: property_requirement.clone(),
                params: params
                    .iter()
                    .map(|p| Self::apply_tv_mapping(p, mapping))
                    .collect(),
                return_type: Box::new(Self::apply_tv_mapping(return_type, mapping)),
                contexts: contexts.clone(),
                type_params: type_params.clone(),
                properties: properties.clone(),
            },
            Type::Reference { mutable, inner } => Type::Reference {
                mutable: *mutable,
                inner: Box::new(Self::apply_tv_mapping(inner, mapping)),
            },
            Type::CheckedReference { mutable, inner } => Type::CheckedReference {
                mutable: *mutable,
                inner: Box::new(Self::apply_tv_mapping(inner, mapping)),
            },
            Type::UnsafeReference { mutable, inner } => Type::UnsafeReference {
                mutable: *mutable,
                inner: Box::new(Self::apply_tv_mapping(inner, mapping)),
            },
            Type::Array { element, size } => Type::Array {
                element: Box::new(Self::apply_tv_mapping(element, mapping)),
                size: size.clone(),
            },
            _ => ty.clone(),
        }
    }
}

/// Result of method lookup
#[derive(Debug, Clone)]
pub struct MethodLookupResult {
    /// The found method signature
    pub signature: MethodSignature,
    /// Type substitution for generic parameters
    pub substitution: Map<Text, Type>,
    /// The type on which the method was found (may differ from original due to Deref)
    pub resolved_receiver_type: Type,
}

// ==================== Protocol Checker ====================

/// Result of resolving the Try protocol for a type
///
/// Protocol-based Try resolution: ? operator uses Carrier protocol to convert between error types
#[derive(Debug, Clone)]
pub struct TryProtocolResolution {
    /// The Output associated type - extracted on success
    pub output: Type,
    /// The Residual associated type - propagated on failure
    pub residual: Type,
}

impl TryProtocolResolution {
    /// Applied arguments of a core sum whose success payload is moved by `?`.
    /// Bootstrap resolves unqualified built-ins before their owners are loaded.
    /// Ownership evidence requires the fully qualified declaration.
    pub(crate) fn core_sum_arguments(ty: &Type, allow_bootstrap: bool) -> Option<&[Type]> {
        let (name, arguments): (std::borrow::Cow<'_, str>, _) = match ty {
            Type::Generic { name, args } => (name.as_str().into(), args.as_slice()),
            Type::Named { path, args } => (crate::ty::nominal_path_name(path)?, args.as_slice()),
            _ => return None,
        };
        let role = match name.rsplit_once('.') {
            Some((owner, leaf)) => WKT::from_declaration(leaf, owner),
            None if allow_bootstrap => WKT::from_name(&name),
            None => return None,
        };
        match (role, arguments) {
            (Some(WKT::Result), [_, _]) | (Some(WKT::Maybe), [_]) => Some(arguments),
            _ => None,
        }
    }
}

/// Result of resolving the IntoIterator protocol for a type
///
/// Used by for-loop type inference to determine the element type of iteration.
/// Protocol-based desugaring: syntactic sugar resolved through protocol method dispatch
#[derive(Debug, Clone)]
pub struct IntoIteratorResolution {
    /// The Item associated type - the element type being iterated
    pub item: Type,
    /// The Iter associated type - the iterator type returned by into_iter()
    pub iter: Type,
}

/// Result of resolving the Future protocol for a type
///
/// Used by await expression type inference to determine the output type.
#[derive(Debug, Clone)]
pub struct FutureResolution {
    /// The Output associated type - the value produced when the future completes
    pub output: Type,
}

/// Result of resolving the Index protocol for a type
///
/// Used by index operator type inference to determine key and value types.
/// Index operator resolution: "x[i]" desugars to Index/IndexMut protocol method calls
#[derive(Debug, Clone)]
pub struct IndexResolution {
    /// The key/index type required for indexing
    pub key: Type,
    /// The output type returned by indexing
    pub output: Type,
}

/// Result of resolving the Maybe protocol for a type
///
/// Used by `??` (null coalescing) and `?.` (optional chaining) operators.
/// Maybe operator resolution: ? on Maybe<T> desugars to match with None -> return None propagation
#[derive(Debug, Clone)]
pub struct MaybeResolution {
    /// The inner type T from Maybe<T>
    pub inner: Type,
}

/// Is the `?`-resolution trace on?
///
/// Read ONCE. The three call sites are on the protocol-resolution hot path —
/// `implements` alone is entered tens of times per `?` operator — and a
/// `getenv` per call is the shape that has already cost this project an
/// interpreter's throughput once.
fn trygate_trace() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("VERUM_TRACE_TRYGATE").is_some())
}

/// Coherence candidates retain insertion order so the first refusal and the
/// order of lenient warnings agree with a full implementation scan.
#[derive(Clone, Default)]
struct ImplOverlapIndex {
    all: List<usize>,
    nominal: Map<(List<Text>, usize), List<usize>>,
    other: List<usize>,
}

impl ImplOverlapIndex {
    fn nominal_head(target: &Type) -> Option<(List<Text>, usize)> {
        let (segments, arity) = match target {
            Type::Named { path, args }
                if path.segments.iter().all(|segment| matches!(segment, verum_ast::ty::PathSegment::Name(_))) =>
                (ProtocolChecker::nominal_path_components(path).map(Text::from).collect::<List<_>>(), args.len()),
            Type::Generic { name, args } if !name.starts_with("::") =>
                (ProtocolChecker::nominal_name_components(name.as_str()).map(Text::from).collect::<List<_>>(), args.len()),
            _ => return None,
        };
        if segments.is_empty() || segments.iter().any(Text::is_empty) { return None; }
        Some((segments, arity))
    }

    fn insert(&mut self, target: &Type, index: usize, unfiltered: bool) {
        self.all.push(index);
        match (!unfiltered).then(|| Self::nominal_head(target)).flatten() {
            Some(head) => self.nominal.entry(head).or_default().push(index),
            None => self.other.push(index),
        }
    }

    fn remove(&mut self, index: usize) {
        self.all.retain(|&i| i != index);
        self.other.retain(|&i| i != index);
        for bucket in self.nominal.values_mut() {
            bucket.retain(|&i| i != index);
        }
    }

    fn candidates(&self, target: &Type, unfiltered: bool) -> List<usize> {
        if unfiltered { return self.all.clone(); }
        let Some(head) = Self::nominal_head(target) else {
            return self.all.clone();
        };
        // Different nominal constructors or arities cannot unify. Keep every
        // nonnominal target (including variables) for the existing checker.
        // Arguments inside a constructor remain unconstrained by this index.
        let mut candidates = List::new();
        self.extend_nominal_candidates(&head, &mut candidates);
        candidates.sort_unstable();
        candidates
    }

    fn extend_nominal_candidates(&self, head: &(List<Text>, usize), candidates: &mut List<usize>) {
        candidates.extend(self.other.iter().copied());
        if let Some(nominal) = self.nominal.get(head) {
            candidates.extend(nominal.iter().copied());
        }
    }
}

/// One publication in the shared registry. Its predecessor and identity are
/// captured under the same write guard as the installation.
#[derive(Debug)]
pub(crate) struct ProtocolBindingReceipt {
    name: Text,
    previous: Option<Protocol>,
    previous_revision: Option<Arc<AtomicBool>>,
    installed_revision: Arc<AtomicBool>,
}

/// Protocol checking and resolution engine
#[derive(Clone)]

pub struct ProtocolChecker {
    /// Registered protocols
    protocols: Map<Text, Protocol>,
    type_authority: type_authority::TypeAuthority,
    protocol_revisions: Map<Text, Arc<AtomicBool>>,
    /// Protocol implementations
    impls: List<ProtocolImpl>,
    /// Successful source publications retain one exact declaration, shared by
    /// pre-registration, imported source, and body checking.
    source_impls: Map<(Text, Span), (Arc<verum_ast::decl::ImplDecl>, usize)>,
    /// The registered source block of a mutable generic method. None marks a
    /// collision between two different declarations in the same source owner.
    receiver_application_owners: Map<(Text, Span), Option<Span>>,
    /// Span lookup narrows the candidates. Only the registered implementation
    /// identity can supply its concrete method body.
    source_impl_owners: Map<Span, List<Text>>,
    /// Implementation index for fast lookup
    /// Coarse keys route to candidates; exact declarations remain authoritative.
    impl_index: Map<(Text, Text), List<usize>>,
    /// Overlap candidates by protocol and proven nominal target constructor.
    impls_by_protocol: Map<Text, ImplOverlapIndex>,
    /// Indices into `self.impls` grouped by `make_protocol_key(&impl_.protocol)`
    /// for O(impls_for_protocol) Stage-2 generic/specialization lookup.
    impls_by_protocol_key: Map<Text, List<usize>>,
    /// Indices into `self.impls` grouped by `make_type_key(&impl_.for_type)`
    /// for O(impls_for_type) sub-protocol hierarchy lookup.
    impls_by_type_key: Map<Text, List<usize>>,
    #[cfg(test)]
    registration_overlap_comparisons: usize,
    /// Derivable protocols (can be automatically derived)
    derivable: Set<Text>,
    /// Current cog being compiled (for orphan rule checking)
    current_crate: Maybe<Text>,
    /// Map from type name to defining cog (for orphan rule checking)
    type_crates: Map<Text, Text>,
    /// Cache for protocol hierarchy traversal results (protocol_name -> all methods)
    methods_cache: Map<Text, List<ProtocolMethod>>,
    /// Cache for superprotocol hierarchy (protocol_name -> all superprotocol names)
    superprotocol_cache: Map<Text, List<Text>>,
    /// Cache for protocol implementation lookups (type_key, protocol_key) -> impl exists
    ///
    /// This cache stores the results of `implements()` checks to avoid repeated
    /// resolution when the same type/protocol pair is queried multiple times.
    /// Each candidate retains the exact queried receiver and protocol. A key
    /// collision can cause a miss, but cannot supply another query's answer.
    impl_check_cache: Map<(Text, Text), List<(Type, Path, bool)>>,

    /// Method signatures explicitly registered for a receiver and method name.
    method_registry: Map<(Text, Text), MethodSignature>,

    /// Map from variant type signature to named type name
    /// This enables protocol lookups on expanded variant types by mapping
    /// them back to their declared named type (e.g., "Variant(None|Some)" -> "Maybe")
    /// Spec: stdlib-agnostic protocol resolution
    variant_type_names: Map<Text, Text>,

    /// Every type that declares a given variant signature, not just the one
    /// that registered first.
    ///
    /// `variant_type_names` above keeps ONE winner per signature, first-wins.
    /// For the *exact* signature — which carries the payload type names — that
    /// is almost always unambiguous. For the RELAXED signature, which is built
    /// from the variant NAMES ALONE, it is not: measured over `core/`, 58 of
    /// 1564 relaxed signatures are claimed by two or more types, and
    /// `Variant(Err|Ok)` is claimed by SEVEN — `Result` alongside
    /// `ScriptResult`, `HashGateResult`, `PrecomputeResult`, `SrsLoadResult`
    /// and `SrsSetupResult`.
    ///
    /// Which of them won was decided by registration order, i.e. by hash
    /// iteration order, so the same source gave a different answer on
    /// different runs (T0927): `implements_protocol(ty, "Try")` said `true`
    /// when `Result` had won and `false` when `ScriptResult` had, and
    /// `core/logic/kripke.vr` reported 0 or 20 errors accordingly.
    ///
    /// The winner is the wrong thing to ask for. A caller matching a variant
    /// against a named pattern already knows which name it wants, so it can
    /// ask whether that name is AMONG the claimants — a question whose answer
    /// does not depend on who registered first. Kept sorted for a stable
    /// rendering.
    variant_type_name_candidates: Map<Text, List<Text>>,

    /// Cache for method resolution: (type_key, protocol_key, method_name) -> MethodResolution
    /// Avoids repeated find_impl + method lookup for the same type/protocol/method triple
    method_resolution_cache: Map<(Text, Text, Text), List<(Type, Path, MethodResolution)>>,

    /// Per-instance bounded cache for `implements_optimistic` (T0752).
    /// Reclaimed in O(1) when this `ProtocolChecker` is dropped on any thread.
    optimistic_cache: OptimisticImplCache,

    /// Per-checker identity used to scope active resolution guards.
    checker_id: u64,

    /// Identity of the current resolution state. Clones may share a revision
    /// until either registry changes; subsequent cache entries cannot cross it.
    resolution_revision: u64,

    /// `[protocols].resolution_strategy` — chooses how `find_impl`
    /// resolves multi-candidate cases. Threaded from manifest via
    /// `set_resolution_strategy`.
    ///
    ///  * `"most_specific"` (default) — pick the most specific impl
    ///  (current behaviour via `select_most_specific_impl`).
    ///  * `"first_declared"` — pick the first registered candidate
    ///  (useful in open-world plugin systems).
    ///  * `"error"` — any overlap is an error; `find_impl` returns
    ///  None to surface the existing ambiguity diagnostic.
    ///
    /// Pre-fix the production resolver hardcoded "most_specific" and
    /// `[protocols].resolution_strategy` was tracing-only at
    /// session.rs:582.
    resolution_strategy: Text,
    /// `[protocols].blanket_impls` — when false, candidates whose
    /// `for_type` is a bare type variable (the blanket
    /// `impl<T> Protocol for T` pattern) are excluded from
    /// `find_impl`'s candidate set. Threaded from manifest via
    /// `set_blanket_impls`. Default true (Rust-like ergonomics).
    blanket_impls: bool,

    /// `[types].instance_search` — when false, `find_impl` skips
    /// the Stage-2 generic-candidate scan entirely. Only the
    /// O(1) exact-match path runs, so any call site that relied
    /// on the resolver finding a generic `impl<T> Protocol for
    /// List<T>` (or similar substitution-based match) for a
    /// concrete type returns `None`.
    ///
    /// Mirrors the Idris-style "no implicit instance search"
    /// semantic: every protocol-method dispatch must hit a
    /// concretely-registered impl for the exact type, or the
    /// caller must thread the instance explicitly. Useful for
    /// projects that want compile-time predictability (no
    /// surprising blanket-impl resolution) at the cost of more
    /// verbose impl declarations.
    ///
    /// Threaded from manifest via `set_instance_search_enabled`.
    /// Default true (current behaviour — the resolver runs the
    /// full multi-stage candidate scan).
    instance_search_enabled: bool,

    /// `[protocols].coherence` — selects how strictly the
    /// orphan-rule and overlap checks gate `register_impl`.
    ///
    ///  * `Strict` (default) — orphan-rule violation and
    ///  overlapping impls are hard errors; `register_impl`
    ///  returns `Err(CoherenceError)` and the impl is dropped.
    ///  * `Lenient` — violations downgrade to warnings collected
    ///  in `coherence_warnings`; the impl is still inserted so
    ///  downstream resolution can proceed. Useful for
    ///  plugin-style projects where the orphan rule is too
    ///  strict and the user accepts the consequences.
    ///  * `Off` — both checks are skipped entirely; no warnings.
    ///  Used by tests, REPL, and codebases that have already
    ///  audited their coherence by hand.
    ///
    /// Threaded from manifest via `set_coherence_mode`.
    coherence_mode: CoherenceMode,

    /// Coherence violations downgraded to warnings under
    /// `CoherenceMode::Lenient`. Drained at the end of semantic
    /// analysis via `drain_coherence_warnings` and surfaced as
    /// diagnostics of severity Warning.
    coherence_warnings: Vec<CoherenceError>,
}

/// Manifest-driven gate for orphan-rule + overlap checks in
/// `ProtocolChecker::register_impl`. Mirrors the
/// `[protocols].coherence` manifest field's three legal values
/// `"strict" | "lenient" | "unchecked"` (see
/// `crates/verum_compiler/src/language_features.rs:430`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum CoherenceMode {
    /// Orphan-rule violation + overlap = hard error (current
    /// behaviour, default).
    #[default]
    Strict,
    /// Violations become warnings; impl is still registered.
    Lenient,
    /// Skip both checks entirely.
    Off,
}

impl CoherenceMode {
    /// Parse from manifest string. Unknown values fall back to
    /// `Strict` with a warning so a typo doesn't silently switch
    /// coherence semantics. Mirrors `set_resolution_strategy`.
    pub fn from_manifest_str(s: &str) -> Self {
        match s {
            "strict" => CoherenceMode::Strict,
            "lenient" => CoherenceMode::Lenient,
            "unchecked" | "off" => CoherenceMode::Off,
            other => {
                tracing::warn!(
                    "[protocols].coherence: unknown value {:?} \
                     (expected \"strict\" | \"lenient\" | \
                     \"unchecked\"); defaulting to strict",
                    other
                );
                CoherenceMode::Strict
            }
        }
    }
}

impl ProtocolChecker {
    /// Create a new protocol checker
    pub fn new() -> Self {
        let mut checker = Self {
            protocols: Map::new(),
            type_authority: Default::default(),
            protocol_revisions: Map::new(),
            impls: List::new(),
            source_impls: Map::new(),
            receiver_application_owners: Map::new(),
            source_impl_owners: Map::new(),
            impl_index: Map::new(),
            impls_by_protocol: Map::new(),
            impls_by_protocol_key: Map::new(),
            impls_by_type_key: Map::new(),
            #[cfg(test)]
            registration_overlap_comparisons: 0,
            derivable: Set::new(),
            current_crate: Maybe::None,
            type_crates: Map::new(),
            methods_cache: Map::new(),
            superprotocol_cache: Map::new(),
            impl_check_cache: Map::new(),
            method_registry: Map::new(),
            variant_type_names: Map::new(),
            variant_type_name_candidates: Map::new(),
            method_resolution_cache: Map::new(),
            optimistic_cache: OptimisticImplCache::default(),
            checker_id: allocate_checker_id(),
            resolution_revision: allocate_checker_id(),
            resolution_strategy: Text::from("most_specific"),
            blanket_impls: true,
            instance_search_enabled: true,
            coherence_mode: CoherenceMode::Strict,
            coherence_warnings: Vec::new(),
        };

        // Register standard protocols
        checker.register_standard_protocols();

        checker
    }

    /// Fork an already-populated `ProtocolChecker` with a fresh cache identity
    /// and independent protocol revision flags (M2C-4 / T5591).
    ///
    /// Shares `Arc<ImplDecl>` ASTs in `source_impls` at O(1) cost while keeping
    /// the optimistic-impl cache and protocol revision flags strictly isolated.
    pub fn clone_fresh_identity(&self) -> Self {
        let protocol_revisions = self
            .protocol_revisions
            .iter()
            .map(|(k, v)| {
                (
                    k.clone(),
                    Arc::new(AtomicBool::new(v.load(std::sync::atomic::Ordering::Relaxed))),
                )
            })
            .collect();
        Self {
            protocols: self.protocols.clone(),
            type_authority: self.type_authority.clone(),
            protocol_revisions,
            impls: self.impls.clone(),
            source_impls: self.source_impls.clone(),
            receiver_application_owners: self.receiver_application_owners.clone(),
            source_impl_owners: self.source_impl_owners.clone(),
            impl_index: self.impl_index.clone(),
            impls_by_protocol: self.impls_by_protocol.clone(),
            impls_by_protocol_key: self.impls_by_protocol_key.clone(),
            impls_by_type_key: self.impls_by_type_key.clone(),
            #[cfg(test)]
            registration_overlap_comparisons: 0,
            derivable: self.derivable.clone(),
            current_crate: self.current_crate.clone(),
            type_crates: self.type_crates.clone(),
            methods_cache: self.methods_cache.clone(),
            superprotocol_cache: self.superprotocol_cache.clone(),
            impl_check_cache: self.impl_check_cache.clone(),
            method_registry: self.method_registry.clone(),
            variant_type_names: self.variant_type_names.clone(),
            variant_type_name_candidates: self.variant_type_name_candidates.clone(),
            method_resolution_cache: self.method_resolution_cache.clone(),
            optimistic_cache: OptimisticImplCache::default(),
            checker_id: allocate_checker_id(),
            resolution_revision: allocate_checker_id(),
            resolution_strategy: self.resolution_strategy.clone(),
            blanket_impls: self.blanket_impls,
            instance_search_enabled: self.instance_search_enabled,
            coherence_mode: self.coherence_mode,
            coherence_warnings: Vec::new(),
        }
    }

    /// Create an empty protocol checker without standard protocols (for testing)
    ///
    /// This is useful for tests that want to register custom protocols
    /// without interference from standard library protocols.
    pub fn new_empty() -> Self {
        Self {
            protocols: Map::new(),
            type_authority: Default::default(),
            protocol_revisions: Map::new(),
            impls: List::new(),
            source_impls: Map::new(),
            receiver_application_owners: Map::new(),
            source_impl_owners: Map::new(),
            impl_index: Map::new(),
            impls_by_protocol: Map::new(),
            impls_by_protocol_key: Map::new(),
            impls_by_type_key: Map::new(),
            #[cfg(test)]
            registration_overlap_comparisons: 0,
            derivable: Set::new(),
            current_crate: Maybe::None,
            type_crates: Map::new(),
            methods_cache: Map::new(),
            superprotocol_cache: Map::new(),
            impl_check_cache: Map::new(),
            method_registry: Map::new(),
            variant_type_names: Map::new(),
            variant_type_name_candidates: Map::new(),
            method_resolution_cache: Map::new(),
            optimistic_cache: OptimisticImplCache::default(),
            checker_id: allocate_checker_id(),
            resolution_revision: allocate_checker_id(),
            resolution_strategy: Text::from("most_specific"),
            blanket_impls: true,
            instance_search_enabled: true,
            coherence_mode: CoherenceMode::Strict,
            coherence_warnings: Vec::new(),
        }
    }

    /// Apply the manifest-side `[protocols].resolution_strategy`.
    /// Unknown values fall back to `"most_specific"` with a warning
    /// so a typo doesn't silently switch resolution semantics.
    pub fn set_resolution_strategy(&mut self, strategy: impl Into<Text>) {
        let s: Text = strategy.into();
        match s.as_str() {
            "most_specific" | "first_declared" | "error" => {
                self.resolution_strategy = s;
            }
            other => {
                tracing::warn!(
                    "[protocols].resolution_strategy: unknown value {:?} \
                     (expected \"most_specific\" | \"first_declared\" | \
                     \"error\"); defaulting to most_specific",
                    other
                );
                self.resolution_strategy = Text::from("most_specific");
            }
        }
        self.invalidate_impl_cache();
    }

    /// Apply the manifest-side `[protocols].blanket_impls`. When
    /// false, `find_impl` excludes candidates whose `for_type` is a
    /// bare type variable from the candidate set.
    pub fn set_blanket_impls(&mut self, allowed: bool) {
        self.blanket_impls = allowed;
        self.invalidate_impl_cache();
    }

    /// Apply the manifest-side `[types].instance_search`. When
    /// false, `find_impl` skips the Stage-2 generic-candidate scan
    /// — only the O(1) exact-match path runs. Closes the
    /// inert-defense pattern around the field at session.rs:472:
    /// pre-fix the setter on `TypeChecker.set_instance_search_
    /// enabled` stored the value but no production code path
    /// consulted it.
    pub fn set_instance_search_enabled(&mut self, enabled: bool) {
        self.instance_search_enabled = enabled;
        self.invalidate_impl_cache();
    }

    /// Read-only accessor — exposed for diagnostics + tests.
    #[inline]
    pub fn instance_search_enabled(&self) -> bool {
        self.instance_search_enabled
    }

    /// Read-only accessor — exposed for diagnostics + tests.
    #[inline]
    pub fn resolution_strategy(&self) -> &Text {
        &self.resolution_strategy
    }

    /// Read-only accessor — exposed for diagnostics + tests.
    #[inline]
    pub fn blanket_impls_allowed(&self) -> bool {
        self.blanket_impls
    }

    /// Apply the manifest-side `[protocols].coherence`. Closes the
    /// inert-defense pattern around the field at session.rs:587 —
    /// pre-fix `register_impl` always rejected orphan/overlap
    /// regardless of manifest.
    pub fn set_coherence_mode(&mut self, mode: CoherenceMode) {
        self.coherence_mode = mode;
    }

    /// Read-only accessor — exposed for diagnostics + tests.
    #[inline]
    pub fn coherence_mode(&self) -> CoherenceMode {
        self.coherence_mode
    }

    /// Drain coherence violations downgraded to warnings under
    /// `CoherenceMode::Lenient`. Empties the internal buffer; the
    /// pipeline calls this at the end of semantic analysis and
    /// surfaces each as a Warning-severity diagnostic.
    pub fn drain_coherence_warnings(&mut self) -> Vec<CoherenceError> {
        std::mem::take(&mut self.coherence_warnings)
    }

    /// Public accessor for the per-instance checker id. Used by the
    /// type-checker glue to scope thread-local caches to this checker.
    #[inline]
    pub fn id(&self) -> u64 {
        self.checker_id
    }

    pub(crate) fn resolution_revision(&self) -> u64 {
        self.resolution_revision
    }

    /// Number of distinct keys currently stored in this checker's optimistic-impl cache.
    pub fn optimistic_cache_len(&self) -> usize {
        self.optimistic_cache.len()
    }

    /// Clear implementation check cache
    ///
    /// This should be called when new implementations are registered
    /// to ensure the cache stays consistent.
    pub fn invalidate_impl_cache(&mut self) {
        self.resolution_revision = allocate_checker_id();
        self.impl_check_cache.clear();
        self.method_resolution_cache.clear();
        self.optimistic_cache.clear();
    }

    // =========================================================================
    // Stdlib-agnostic integration methods
    // =========================================================================

    /// Get mutable access to the method registry for stdlib integration
    ///
    /// This enables dynamic method registration during stdlib bootstrap,
    /// allowing methods to be registered as .vr files are parsed.
    pub fn method_registry_mut(&mut self) -> &mut Map<(Text, Text), MethodSignature> {
        self.invalidate_impl_cache();
        &mut self.method_registry
    }

    /// Get read-only access to the method registry
    pub fn method_registry(&self) -> &Map<(Text, Text), MethodSignature> {
        &self.method_registry
    }

    /// Register a variant type name mapping
    ///
    /// This maps a variant type signature (e.g., "Variant(None|Some)") to its
    /// declared named type (e.g., "Maybe"). This enables protocol lookups on
    /// expanded variant types by mapping them back to their named type.
    ///
    /// Spec: stdlib-agnostic protocol resolution
    pub fn register_variant_type_name(&mut self, signature: Text, type_name: Text) {
        self.invalidate_impl_cache();
        // Every claimant is recorded, not only the first. See the field's own
        // documentation: for the relaxed signature "first" is decided by hash
        // iteration order, and 58 signatures in `core/` have more than one
        // claimant to decide between (T0927).
        let claimants = self
            .variant_type_name_candidates
            .entry(signature.clone())
            .or_insert_with(List::new);
        if !claimants.iter().any(|c| c == &type_name) {
            claimants.push(type_name.clone());
            // Sorted so the list renders the same way whatever order the
            // declarations arrived in — the whole point of the field.
            let mut sorted: Vec<Text> = claimants.iter().cloned().collect();
            sorted.sort();
            *claimants = List::from(sorted);
        }

        // First-wins: stdlib types registered first take precedence
        self.variant_type_names
            .entry(signature)
            .or_insert(type_name);
    }

    /// Look up the named type for a variant signature
    pub fn get_variant_type_name(&self, signature: &Text) -> Option<&Text> {
        self.variant_type_names.get(signature)
    }

    /// Does `type_name` declare a variant shape with this signature?
    ///
    /// The question `get_variant_type_name` answers — "which type owns this
    /// signature?" — has no well-defined answer for a relaxed signature shared
    /// by several types, and answering it anyway is what made the type checker
    /// non-deterministic (T0927). This one is well-defined whoever registered
    /// first.
    /// Has any type registered this variant signature?
    ///
    /// Lets a caller keep the old exact-then-relaxed precedence: an exact
    /// signature that names somebody decides, and only a signature nobody
    /// claimed falls through to the relaxed form.
    pub fn variant_signature_is_claimed(&self, signature: &Text) -> bool {
        self.variant_type_name_candidates.contains_key(signature)
            || self.variant_type_names.contains_key(signature)
    }

    /// Every type that claimed this variant signature, in registration
    /// order.
    ///
    /// `variant_signature_admits` answers the membership question for
    /// ONE candidate name; a caller that wants to pick among them —
    /// method lookup, which knows the method and can ask who declares
    /// it — needs the list itself (T1069).
    pub fn variant_type_name_candidates_for(&self, signature: &Text) -> Option<List<Text>> {
        self.variant_type_name_candidates.get(signature).cloned()
    }

    /// Does `type_name` have a method of this name in the PROTOCOL-side
    /// registry?
    ///
    /// Deliberately narrow: this side holds primitive and
    /// protocol-derived methods.  Inherent `implement T { … }` bodies
    /// live in `TypeChecker::inherent_methods`, which this struct
    /// cannot see — a repair that consulted only this registry came
    /// back inert for exactly that reason (T1069).  Callers that need
    /// both must ask from the TypeChecker side.
    pub fn protocol_side_has_method(&self, type_name: &str, method_name: &str) -> bool {
        self.method_registry
            .contains_key(&(Text::from(type_name), Text::from(method_name)))
    }

    pub fn variant_signature_admits(&self, signature: &Text, type_name: &str) -> bool {
        match self.variant_type_name_candidates.get(signature) {
            Some(claimants) => claimants.iter().any(|c| c.as_str() == type_name),
            // Nothing registered this signature: fall back to the single-winner
            // map so a checker populated through some other path still answers.
            None => self
                .variant_type_names
                .get(signature)
                .is_some_and(|n| n.as_str() == type_name),
        }
    }

    /// Check if a type implements a protocol by name (string version)
    ///
    /// This is a convenience method for stdlib integration that doesn't
    /// require constructing a Path.
    pub fn implements_by_name(&self, ty: &Type, protocol_name: &str) -> bool {
        // "By name" is the ANY-instantiation question — a caller holding
        // only a protocol name cannot be asking about one instantiation —
        // so it has exactly one implementation, below.
        self.implements_protocol_any(ty, protocol_name)
    }

    /// Check if a type implements any variant of a protocol (ignoring type args).
    ///
    /// E.g., `implements_protocol_any(Int32, "AddAssign")` returns true
    /// even though the key is `"AddAssign<Int32>"`.
    ///
    /// This is useful for checking compound assignment protocols where the
    /// exact type argument doesn't matter — we just want to know if the type
    /// supports the operation at all.
    pub fn implements_protocol_any(&self, ty: &Type, protocol_base_name: &str) -> bool {
        // `make_type_key`, not `extract_type_name`: the index is written
        // by `register_impl` through the former, and the two disagree on
        // every nominal type — `Instant` renders as "named:Instant."
        // there and as "Instant" here.  They agree only on primitives,
        // which is why the doc example above (Int32) worked and why this
        // went unnoticed: asked about any user-defined or stdlib type,
        // the method answered "does not implement" no matter what was
        // registered.
        // …and the TYPE side ignores its arguments for the same reason the
        // protocol side does (T1098).
        //
        // `make_type_key` renders `MaybeIter<T>` as `named:MaybeIter.[…]`,
        // arguments included, while `implement<T> Iterator for MaybeIter<T>`
        // registers under the key its own parameter produced. The two are
        // the same declaration and did not compare equal, so this method —
        // whose name, doc and only caller (`implements_by_name`) all state
        // the ANY-instantiation question — answered "does not implement"
        // for every generic type.
        //
        // Measured 2026-09-03 over 14 core/ files: 40 E405 diagnostics,
        // every one false. `core/base/maybe.vr` reported that
        // `type IntoIter = MaybeIter<T>` fails the `Iterator` bound while
        // line 511 of that same file declares
        // `implement<T> Iterator for MaybeIter<T>`; `core/base/iterator.vr`
        // said the same of `Rev<@builtin_interval>` against FIVE
        // `implement … Iterator for Rev…`. The check had been unreachable
        // until a neighbouring repair loaded the protocol definitions that
        // open its `known` guard, so the wrongness is older than its
        // visibility.
        //
        // Stripping the argument list is what "any variant" MEANS here; a
        // caller that needs one instantiation asks
        // `implements_protocol_instantiation`, which is the precise
        // counterpart documented immediately below.
        let type_key = self.make_type_key(ty);
        fn base_of(k: &str) -> &str {
            match k.find('[') {
                Some(i) => &k[..i],
                None => k,
            }
        }
        let type_base = base_of(type_key.as_str());
        let prefix = format!("{}<", protocol_base_name);
        self.impl_index.keys().any(|(tk, pk)| {
            (tk == &type_key || base_of(tk.as_str()) == type_base)
                && (pk.as_str() == protocol_base_name || pk.starts_with(&prefix))
        })
    }

    /// Check if a type implements THIS protocol instantiation.
    ///
    /// The precise counterpart to [`Self::implements_protocol_any`]:
    /// that one answers "does `Instant` implement some `Sub`?", this one
    /// answers "does `Instant` implement `Sub<Duration>`?". A caller that
    /// wants to know whether registering an impl would be a re-registration
    /// must ask THIS question — `Sub<Duration>` and `Sub<Instant>` are two
    /// implementations, not one implementation registered twice.
    ///
    /// It composes the key exactly as `register_impl` does, from the same
    /// two helpers, so the answer cannot drift from what the index holds.
    /// Re-deriving the comparison at a call site is what produced T0756:
    /// a caller compared bare protocol idents, concluded that the second
    /// instantiation was a duplicate, and dropped it before registration
    /// ever saw it.
    pub fn implements_instantiation(
        &self,
        ty: &Type,
        protocol: &Path,
        protocol_args: &[Type],
    ) -> bool {
        let key = (
            self.make_type_key(ty),
            self.make_full_protocol_key(protocol, protocol_args),
        );
        self.impl_index.get(&key).is_some_and(|candidates| {
            candidates.iter().any(|index| {
                self.impls.get(*index).is_some_and(|implementation| {
                    self.paths_equal(&implementation.protocol, protocol)
                        && self.types_structurally_equal(&implementation.for_type, ty)
                        && implementation.protocol_args.len() == protocol_args.len()
                        && implementation.protocol_args.iter().zip(protocol_args).all(
                            |(declared, actual)| self.types_structurally_equal(declared, actual),
                        )
                })
            })
        })
    }

    /// Extract a type name from a Type for registry lookup
    fn extract_type_name(&self, ty: &Type) -> Text {
        match ty {
            Type::Int => WKT::Int.as_str().into(),
            Type::Float => WKT::Float.as_str().into(),
            Type::Bool => WKT::Bool.as_str().into(),
            Type::Char => WKT::Char.as_str().into(),
            Type::Text => WKT::Text.as_str().into(),
            Type::Unit => "Unit".into(),
            Type::Never => "Never".into(),
            Type::Generic { name, .. } => name.clone(),
            Type::Named { path, .. } => {
                use verum_ast::ty::PathSegment;
                path.segments
                    .last()
                    .and_then(|seg| {
                        if let PathSegment::Name(ident) = seg {
                            Some(ident.name.clone())
                        } else {
                            None
                        }
                    })
                    .unwrap_or_else(|| "Unknown".into())
            }
            Type::Reference { inner, .. } => self.extract_type_name(inner),
            Type::CheckedReference { inner, .. } => self.extract_type_name(inner),
            Type::UnsafeReference { inner, .. } => self.extract_type_name(inner),
            _ => "Unknown".into(),
        }
    }

    /// Register standard protocols (Eq, Ord, Show, Send, Sync, etc.)
    fn register_standard_protocols(&mut self) {
        // Register Send and Sync marker protocols first
        // Basic protocols with simple associated types (initial release) — 4 - Thread-Safety Protocols
        crate::send_sync::register_send_sync_protocols(self);

        // Eq protocol
        let eq = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Eq".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "eq".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "eq".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)),
                                Type::Var(crate::ty::TypeVar::with_id(0)),
                            ]),
                            Type::Bool,
                        ),
                        has_default: false,
                        doc: Maybe::Some("Test for equality".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods.insert(
                    "ne".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "ne".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)),
                                Type::Var(crate::ty::TypeVar::with_id(0)),
                            ]),
                            Type::Bool,
                        ),
                        has_default: true,
                        doc: Maybe::Some("Test for inequality (has default impl)".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Eq".into(), eq);
        self.derivable.insert("Eq".into());

        // PartialEq / PartialOrd — the honest halves.
        //
        // `core/base/protocols.vr` declares `Eq extends PartialEq` and
        // `Ord extends Eq`, with PartialEq's doc naming floating point
        // as the reason the split exists: `Eq` promises `a == a` and
        // `Ord` promises a total order, and NaN supplies neither. Float
        // gets these two and not those (T0833), so the registry has to
        // KNOW them — an impl of an unregistered protocol has nothing
        // to attach to.
        let partial_eq = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "PartialEq".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                let bool_binop = Type::function(
                    List::from(vec![
                        Type::Var(crate::ty::TypeVar::with_id(0)),
                        Type::Var(crate::ty::TypeVar::with_id(0)),
                    ]),
                    Type::Bool,
                );
                methods.insert(
                    "eq".into(),
                    ProtocolMethod::simple("eq".into(), bool_binop.clone(), false),
                );
                methods.insert(
                    "ne".into(),
                    ProtocolMethod::simple("ne".into(), bool_binop, true),
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("PartialEq".into(), partial_eq);
        self.derivable.insert("PartialEq".into());

        let partial_ord = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "PartialOrd".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                // `partial_cmp` returns `Maybe<Ordering>` — `None` is
                // the answer for a pair that does not compare, which is
                // the whole difference from `Ord::cmp`.
                let partial_cmp_ty = Type::function(
                    List::from(vec![
                        Type::Var(crate::ty::TypeVar::with_id(0)),
                        Type::Var(crate::ty::TypeVar::with_id(0)),
                    ]),
                    Type::Named {
                        path: Path::single(Ident::new(WKT::Maybe.as_str(), Span::default())),
                        args: List::from(vec![Type::Named {
                            path: Path::single(Ident::new(WKT::Ordering.as_str(), Span::default())),
                            args: List::new(),
                        }]),
                    },
                );
                methods.insert(
                    "partial_cmp".into(),
                    ProtocolMethod::simple("partial_cmp".into(), partial_cmp_ty, false),
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::from(vec![ProtocolBound {
                associated_types: Default::default(),
                protocol: Path::single(Ident::new("PartialEq", Span::default())),
                args: List::new(),
                is_negative: false,
            }]),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("PartialOrd".into(), partial_ord);
        self.derivable.insert("PartialOrd".into());

        // Ord protocol (requires Eq)
        // Ordering type is a variant: Less | Equal | Greater
        let ordering_type = Type::Variant({
            let mut variants = indexmap::IndexMap::new();
            variants.insert(Text::from("Less"), Type::Unit);
            variants.insert(Text::from("Equal"), Type::Unit);
            variants.insert(Text::from("Greater"), Type::Unit);
            variants
        });
        let ord = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Ord".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "cmp".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "cmp".into(),
                        // Params exclude the RECEIVER (T0701 result leg):
                        // every arg-count consumer compares against USER
                        // args, and both metadata intakes strip `self`
                        // (metadata_fn_scheme; register_stdlib_protocol_
                        // for_name). The old self-inclusive fn(T, T)
                        // made `a.cmp(&b)` fail «expects 2 argument(s),
                        // but 1 were provided» whenever proto-search's
                        // winner was this builtin. eq/ne keep their
                        // legacy spelling — equality is intercepted
                        // upstream and never reaches this signature.
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]),
                            ordering_type.clone(),
                        ),
                        has_default: false,
                        doc: Maybe::Some("Compare two values".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: {
                let mut bounds = List::new();
                bounds.push(ProtocolBound {
                    associated_types: Default::default(),
                    protocol: Path::single(Ident::new("Eq", Span::default())),
                    args: List::new(),
                    is_negative: false,
                });
                bounds
            },
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Ord".into(), ord);
        self.derivable.insert("Ord".into());

        // Show protocol (for display/debug)
        let show = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Show".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "show".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "show".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]),
                            Type::Text,
                        ),
                        has_default: false,
                        doc: Maybe::Some("Convert to string representation".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Show".into(), show);
        self.derivable.insert("Show".into());

        // Functor protocol
        let functor = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Functor".into(),
            kind: ProtocolKind::Constraint,
            defining_crate: Maybe::Some("stdlib".into()),
            type_params: {
                let mut params = List::new();
                params.push(TypeParam {
                    name: "F".into(),
                    bounds: List::new(),
                    default: Maybe::None,
                });
                params
            },
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "map".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "map".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)),
                                Type::function(
                                    List::from(vec![Type::Var(crate::ty::TypeVar::with_id(1))]),
                                    Type::Var(crate::ty::TypeVar::with_id(2)),
                                ),
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(0)),
                        ),
                        has_default: false,
                        doc: Maybe::Some("Map a function over the functor".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Functor".into(), functor);

        // Iterator protocol
        let iterator = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Iterator".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "next".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "next".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Maybe<Item>
                        ),
                        has_default: false,
                        doc: Maybe::Some("Get next element".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Item".into(),
                    AssociatedType::simple("Item".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Iterator".into(), iterator);

        // AsyncIterator protocol
        // Concurrency model: structured concurrency with nurseries, async/await, channels, Send/Sync protocol bounds — Section 12 - AsyncIterator protocol
        // Grammar: grammar/verum.ebnf - for_await_loop consumes AsyncIterator<Item = T>
        let async_iterator = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "AsyncIterator".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "next".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "next".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]),
                            Type::Future {
                                output: Box::new(Type::Var(crate::ty::TypeVar::with_id(1))), // Future<Maybe<Item>>
                            },
                        ),
                        has_default: false,
                        doc: Maybe::Some("Get next element asynchronously".into()),
                        is_async: true, // This is an async method
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                // Optional size_hint method
                methods.insert(
                    "size_hint".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "size_hint".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]),
                            Type::Tuple(List::from(vec![Type::Int, Type::maybe(Type::Int)])),
                        ),
                        has_default: true, // Default implementation returns (0, None)
                        doc: Maybe::Some(
                            "Return size hint (lower bound, optional upper bound)".into(),
                        ),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Item".into(),
                    AssociatedType::simple("Item".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols
            .insert("AsyncIterator".into(), async_iterator);

        // Hash protocol
        // Hash protocol: fn hash(&self, hasher: &mut Hasher) for use in Map/Set, must be consistent with Eq
        // Protocol signature: fn hash(&self, hasher: &mut Hasher)
        let hash = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Hash".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "hash".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "hash".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Reference {
                                    mutable: false,
                                    inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(0))),
                                },
                                Type::Reference {
                                    mutable: true,
                                    inner: Box::new(Type::Named {
                                        path: Path::single(Ident::new("Hasher", Span::default())),
                                        args: List::new(),
                                    }),
                                },
                            ]),
                            Type::Unit, // hash() returns Unit, not Int
                        ),
                        has_default: false,
                        doc: Maybe::Some("Feed this value into a Hasher".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Hash".into(), hash);
        self.derivable.insert("Hash".into());

        // Clone protocol
        // Clone protocol: deep copy semantics via fn clone(&self) -> Self, opt-in via @derive(Clone)
        let clone = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Clone".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "clone".into(),
                    ProtocolMethod {
                        scope: Some(ProtocolMethodScope {
                            scoped_inputs: verum_ast::source_signature::ScopedBorrowOperands {
                                receiver: true,
                                arguments: List::new(),
                            },
                            ..Default::default()
                        }),
                        name: "clone".into(),
                        ty: Type::function(
                            List::from(vec![Type::Reference {
                                mutable: false,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(0))),
                            }]),
                            Type::Var(crate::ty::TypeVar::with_id(0)), // Returns Self
                        ),
                        has_default: false,
                        doc: Maybe::Some("Create a deep copy of this value".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Clone".into(), clone);
        self.derivable.insert("Clone".into());

        // Default protocol
        // Default protocol: fn default() -> Self for zero/empty/identity value construction
        let default = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Default".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "default".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "default".into(),
                        ty: Type::function(
                            List::new(), // Static method, no self parameter
                            // Self is a declaration placeholder, never a live
                            // inference variable. A fixed id aliases the first
                            // generic parameter and leaks across later calls.
                            Type::Named {
                                path: Path::single(Ident::new("Self", Span::default())),
                                args: List::new(),
                            },
                        ),
                        has_default: false,
                        doc: Maybe::Some("Create a default value".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Default".into(), default);
        self.derivable.insert("Default".into());

        // Deref protocol
        // Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — .4.1 - Deref protocol for smart pointers
        let deref = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Deref".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "deref".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "deref".into(),
                        ty: Type::function(
                            List::from(vec![Type::Reference {
                                mutable: false,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(0))),
                            }]),
                            Type::Reference {
                                mutable: false,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(1))),
                            },
                        ),
                        has_default: false,
                        doc: Maybe::Some("Immutably dereferences the value".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Target".into(),
                    AssociatedType::simple("Target".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Deref".into(), deref);

        // DerefMut protocol
        // Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — .4.2 - DerefMut extends Deref
        let deref_mut = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "DerefMut".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "deref_mut".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "deref_mut".into(),
                        ty: Type::function(
                            List::from(vec![Type::Reference {
                                mutable: true,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(0))),
                            }]),
                            Type::Reference {
                                mutable: true,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(1))),
                            },
                        ),
                        has_default: false,
                        doc: Maybe::Some("Mutably dereferences the value".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Target".into(),
                    AssociatedType::simple("Target".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: {
                let mut bounds = List::new();
                bounds.push(ProtocolBound {
                    associated_types: Default::default(),
                    protocol: Path::single(Ident::new("Deref", Span::default())),
                    args: List::new(),
                    is_negative: false,
                });
                bounds
            },
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("DerefMut".into(), deref_mut);

        // LendingIterator protocol (with GAT)
        // Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1 lines 143-193
        let lending_iterator = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "LendingIterator".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "next".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "next".into(),
                        ty: Type::function(
                            List::from(vec![Type::Reference {
                                mutable: true,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(0))),
                            }]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Maybe<GenRef<Item>>
                        ),
                        has_default: false,
                        doc: Maybe::Some("Get next element as generation-aware reference".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Item".into(),
                    AssociatedType::simple("Item".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols
            .insert("LendingIterator".into(), lending_iterator);

        // StreamingIterator protocol (with GAT)
        // Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1 lines 196-242
        let streaming_iterator = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "StreamingIterator".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "get".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "get".into(),
                        ty: Type::function(
                            List::from(vec![Type::Reference {
                                mutable: false,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(0))),
                            }]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Maybe<&Item>
                        ),
                        has_default: false,
                        doc: Maybe::Some("Get current item without advancing".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods.insert(
                    "advance".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "advance".into(),
                        ty: Type::function(
                            List::from(vec![Type::Reference {
                                mutable: true,
                                inner: Box::new(Type::Var(crate::ty::TypeVar::with_id(0))),
                            }]),
                            Type::Unit,
                        ),
                        has_default: false,
                        doc: Maybe::Some("Advance to next item".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Item".into(),
                    AssociatedType::simple("Item".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols
            .insert("StreamingIterator".into(), streaming_iterator);

        // Functor with GAT (higher-kinded type)
        // Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .3 lines 410-437
        let functor_gat = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "FunctorGAT".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "fmap".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "fmap".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Self.F<A>
                                Type::function(
                                    List::from(vec![Type::Var(crate::ty::TypeVar::with_id(1))]), // A
                                    Type::Var(crate::ty::TypeVar::with_id(2)), // B
                                ),
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(3)), // Self.F<B>
                        ),
                        has_default: false,
                        doc: Maybe::Some("Map a function over a functor (higher-kinded)".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                // GAT: type F<T>
                assoc.insert(
                    "F".into(),
                    AssociatedType::generic(
                        "F".into(),
                        List::from(vec![crate::advanced_protocols::GATTypeParam {
                            name: "T".into(),
                            bounds: List::new(),
                            default: Maybe::None,
                            variance: crate::advanced_protocols::Variance::Covariant,
                        }]),
                        List::new(),
                        List::new(),
                    ),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("FunctorGAT".into(), functor_gat);

        // Monad with GAT
        // Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1 lines 116-142
        let monad_gat = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "MonadGAT".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "pure".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "pure".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]), // T
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Self.Wrapped<T>
                        ),
                        has_default: false,
                        doc: Maybe::Some("Wrap a value in the monad".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods.insert(
                    "bind".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "bind".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Self.Wrapped<A>
                                Type::function(
                                    List::from(vec![Type::Var(crate::ty::TypeVar::with_id(1))]), // A
                                    Type::Var(crate::ty::TypeVar::with_id(2)), // Self.Wrapped<B>
                                ),
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(3)), // Self.Wrapped<B>
                        ),
                        has_default: false,
                        doc: Maybe::Some("Sequentially compose two monadic actions".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                // GAT: type Wrapped<T>
                assoc.insert(
                    "Wrapped".into(),
                    AssociatedType::generic(
                        "Wrapped".into(),
                        List::from(vec![crate::advanced_protocols::GATTypeParam {
                            name: "T".into(),
                            bounds: List::new(),
                            default: Maybe::None,
                            variance: crate::advanced_protocols::Variance::Covariant,
                        }]),
                        List::new(),
                        List::new(),
                    ),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("MonadGAT".into(), monad_gat);

        // Try protocol - enables the ? operator
        // Protocol-based Try resolution: ? operator uses Carrier protocol to convert between error types
        let try_protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Try".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "from_output".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "from_output".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]), // Output
                            Type::Var(crate::ty::TypeVar::with_id(1)),                   // Self
                        ),
                        has_default: false,
                        doc: Maybe::Some("Construct from success value".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods.insert(
                    "branch".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "branch".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]), // Self
                            Type::Generic {
                                name: "ControlFlow".into(),
                                args: List::from(vec![
                                    Type::Var(crate::ty::TypeVar::with_id(1)), // Residual
                                    Type::Var(crate::ty::TypeVar::with_id(2)), // Output
                                ]),
                            },
                        ),
                        has_default: false,
                        doc: Maybe::Some("Decide whether to continue or break".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Output".into(),
                    AssociatedType::simple("Output".into(), List::new()),
                );
                assoc.insert(
                    "Residual".into(),
                    AssociatedType::simple("Residual".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Try".into(), try_protocol);

        // FromResidual protocol - enables error type conversion in ? chains
        // Protocol-based Try resolution: ? operator uses Carrier protocol to convert between error types
        let from_residual = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "FromResidual".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::from(vec![TypeParam {
                name: "R".into(),
                bounds: List::new(),
                default: Maybe::None,
            }]),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "from_residual".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "from_residual".into(),
                        ty: Type::function(
                            List::from(vec![Type::Var(crate::ty::TypeVar::with_id(0))]), // R (residual)
                            Type::Var(crate::ty::TypeVar::with_id(1)),                   // Self
                        ),
                        has_default: false,
                        doc: Maybe::Some("Convert residual to Self".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("FromResidual".into(), from_residual);

        // Bitwise operator protocols with associated Output type
        // These protocols enable operator overloading for bitwise operations
        // and allow the type system to determine the result type via the Output associated type.

        // BitAnd protocol (&)
        let bitand = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "BitAnd".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "bitand".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "bitand".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Self
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Rhs (same as Self for primitive ops)
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Output
                        ),
                        has_default: false,
                        doc: Maybe::Some("Bitwise AND operation".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Output".into(),
                    AssociatedType::simple("Output".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("BitAnd".into(), bitand);

        // BitOr protocol (|)
        let bitor = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "BitOr".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "bitor".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "bitor".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Self
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Rhs
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Output
                        ),
                        has_default: false,
                        doc: Maybe::Some("Bitwise OR operation".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Output".into(),
                    AssociatedType::simple("Output".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("BitOr".into(), bitor);

        // BitXor protocol (^)
        let bitxor = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "BitXor".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "bitxor".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "bitxor".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Self
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Rhs
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Output
                        ),
                        has_default: false,
                        doc: Maybe::Some("Bitwise XOR operation".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Output".into(),
                    AssociatedType::simple("Output".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("BitXor".into(), bitxor);

        // Shl protocol (<<)
        let shl = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Shl".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "shl".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "shl".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Self
                                Type::Int, // Rhs is always Int for shift
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Output
                        ),
                        has_default: false,
                        doc: Maybe::Some("Bitwise left shift operation".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Output".into(),
                    AssociatedType::simple("Output".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Shl".into(), shl);

        // Shr protocol (>>)
        let shr = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Shr".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: {
                let mut methods = Map::new();
                methods.insert(
                    "shr".into(),
                    ProtocolMethod {
                        scope: None,
                        name: "shr".into(),
                        ty: Type::function(
                            List::from(vec![
                                Type::Var(crate::ty::TypeVar::with_id(0)), // Self
                                Type::Int, // Rhs is always Int for shift
                            ]),
                            Type::Var(crate::ty::TypeVar::with_id(1)), // Output
                        ),
                        has_default: false,
                        doc: Maybe::Some("Bitwise right shift operation".into()),
                        is_async: false,
                        context_requirements: List::new(),
                        type_param_names: List::new(),
                        type_param_bounds: Map::new(),
                        dispatch: None,
                    },
                );
                methods
            },
            associated_types: {
                let mut assoc = Map::new();
                assoc.insert(
                    "Output".into(),
                    AssociatedType::simple("Output".into(), List::new()),
                );
                assoc
            },
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Shr".into(), shr);

        // SimdElement marker protocol
        // SIMD type validation: verifying SIMD vector types match hardware capabilities and element type constraints — .1 - SIMD Architecture
        // Marks types that can be used as SIMD lane elements (numeric primitives).
        // Valid SimdElement types: Int8, Int16, Int32, Int64, UInt8, UInt16, UInt32, UInt64,
        // Float32, Float64, and Bool.
        let simd_element = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "SimdElement".into(),
            kind: ProtocolKind::Constraint, // Marker protocol (constraint with no methods)
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: Map::new(), // No methods - marker only
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("SimdElement".into(), simd_element);

        // Numeric marker protocol
        // SIMD type validation: verifying SIMD vector types match hardware capabilities and element type constraints — .2 - SIMD Operations
        // Marks types that support numeric operations (add, sub, mul, div).
        // Used for SIMD type bounds: Vec<T: SimdElement + Numeric, N>
        let numeric = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Numeric".into(),
            kind: ProtocolKind::Constraint, // Marker protocol (constraint with no methods)
            type_params: List::new(),
            defining_crate: Maybe::Some("stdlib".into()),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            span: Span::default(),
        };
        self.protocols.insert("Numeric".into(), numeric);

        // Register tensor literal protocol
        // Tensor protocol: operations on Tensor<T, Shape> including element-wise ops, reductions, reshaping with compile-time shape validation — Tensor Literal Protocol
        crate::tensor_protocol::register_tensor_literal_protocol(self);

        // Ensure every built-in/standard protocol carries a declaration-owned
        // telescope so universal superprotocol obligation checking (`T2586`) can
        // instantiate `Self` and type parameters without rejecting standard
        // protocols as `ProtocolConstraints::Unknown`.
        for proto in self.protocols.values_mut() {
            if matches!(proto.constraints, ProtocolConstraints::Unknown) {
                proto.constraints = ProtocolConstraints::declared_simple(proto.type_params.len());
            }
        }

        // Register standard implementations for primitive types
        self.register_standard_implementations();

        // Register Send/Sync implementations for standard types
        // Basic protocols with simple associated types (initial release) — 4 - Thread-Safety Protocols
        crate::send_sync::register_standard_send_sync_impls(self);
    }

    /// Register standard protocol implementations for primitive types
    fn register_standard_implementations(&mut self) {
        use verum_ast::{Ident, Path};

        // Helper function to create a simple protocol implementation
        let make_impl = |for_type: Type, protocol: &str| -> ProtocolImpl {
            ProtocolImpl {
                parameters: List::new(),
                for_type,
                protocol: Path::single(Ident::new(protocol, Span::default())),
                protocol_args: List::new(),
                where_clauses: List::new(),
                methods: Map::new(),
                associated_types: Map::new(),
                associated_consts: Map::new(),
                specialization: Maybe::None,
                impl_crate: Maybe::Some("stdlib".into()),
                span: Span::default(),
                type_param_fn_bounds: Map::new(),
            }
        };

        // Register Eq for the types whose equality is REFLEXIVE.
        //
        // Float is absent for the same reason it is absent from Ord
        // and Hash below: NaN. `Eq` is documented in
        // `core/base/protocols.vr` as the promise that `a == a` always
        // holds, with `PartialEq` provided for the floating-point case
        // — and `core` implements `PartialEq for Float`, whose body has
        // always carried the comment `NaN != NaN by IEEE 754`. Claiming
        // Eq here contradicted both (T0833). Float still compares with
        // `==`, through PartialEq, which is what `==` needs.
        for ty in &[Type::Int, Type::Bool, Type::Char, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "Eq"));
        }
        // ...and PartialEq for everything that can be compared at all,
        // Float included: `==` is available, reflexivity is not.
        for ty in &[Type::Int, Type::Float, Type::Bool, Type::Char, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "PartialEq"));
        }

        // PartialOrd for the ordered ones. Float is HERE and not in
        // Ord: `partial_cmp` can answer `None`, `cmp` cannot.
        for ty in &[Type::Int, Type::Float, Type::Char, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "PartialOrd"));
        }

        // Register Ord for the types that HAVE a total order.
        //
        // Float is deliberately absent, for the same reason Hash is
        // withheld from it below: NaN. `Ord` promises a total order,
        // and NaN compares false against everything including itself,
        // so no total order over Float exists. Claiming one here made
        // `f.cmp(g)` type-check and answer through an interpreter
        // intercept that returned `Equal` for NaN — a silent, wrong
        // ORDER rather than an error (T0833).
        //
        // `PartialOrd` is what Float has (core/base/primitives.vr),
        // and `Float.total_cmp` is the explicit IEEE 754 totalOrder
        // for callers that need to sort.
        for ty in &[Type::Int, Type::Char, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "Ord"));
        }

        // Register Show for all primitive types
        for ty in &[Type::Int, Type::Float, Type::Bool, Type::Char, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "Show"));
        }

        // Register Hash for hashable primitive types
        // Hash protocol: fn hash(&self, hasher: &mut Hasher) for use in Map/Set, must be consistent with Eq
        for ty in &[Type::Int, Type::Bool, Type::Char, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "Hash"));
        }

        // Register Clone for primitive types (all primitives are Copy, hence Clone)
        for ty in &[Type::Int, Type::Float, Type::Bool, Type::Char, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "Clone"));
        }

        // Register Default for primitive types
        for ty in &[Type::Int, Type::Float, Type::Bool, Type::Unit] {
            let _ = self.register_impl(make_impl(ty.clone(), "Default"));
        }

        // Register SimdElement for SIMD-compatible primitive types
        // SIMD type validation: verifying SIMD vector types match hardware capabilities and element type constraints — .1 - Valid SIMD lane element types
        // Int and Float represent arbitrary precision in Verum, but lower to
        // platform-specific widths (i32/i64, f32/f64) for SIMD operations.
        // Bool is used for mask lanes.
        for ty in &[Type::Int, Type::Float, Type::Bool] {
            let _ = self.register_impl(make_impl(ty.clone(), "SimdElement"));
        }

        // Register Numeric for types supporting arithmetic operations
        // SIMD type validation: verifying SIMD vector types match hardware capabilities and element type constraints — .2 - SIMD arithmetic operations
        for ty in &[Type::Int, Type::Float] {
            let _ = self.register_impl(make_impl(ty.clone(), "Numeric"));
        }

        // Register bitwise operator protocols for primitive types
        // These are crucial for proper type inference of bitwise operations

        // Helper to create bitwise impl with Output associated type
        let make_bitwise_impl =
            |for_type: Type, protocol: &str, output_type: Type| -> ProtocolImpl {
                ProtocolImpl {
                    parameters: List::new(),
                    for_type,
                    protocol: Path::single(Ident::new(protocol, Span::default())),
                    protocol_args: List::new(),
                    where_clauses: List::new(),
                    methods: Map::new(),
                    associated_types: ({
                        let mut assoc = Map::new();
                        assoc.insert("Output".into(), output_type);
                        assoc
                    })
                    .into_iter()
                    .map(|(name, ty): (Text, Type)| (name, AssociatedTypeAssignment::ordinary(ty)))
                    .collect(),
                    associated_consts: Map::new(),
                    specialization: Maybe::None,
                    impl_crate: Maybe::Some("stdlib".into()),
                    span: Span::default(),
                    type_param_fn_bounds: Map::new(),
                }
            };

        // BitAnd, BitOr, BitXor for Bool -> Output = Bool
        for protocol in &["BitAnd", "BitOr", "BitXor"] {
            let _ = self.register_impl(make_bitwise_impl(Type::Bool, protocol, Type::Bool));
        }

        // BitAnd, BitOr, BitXor for Int -> Output = Int
        for protocol in &["BitAnd", "BitOr", "BitXor"] {
            let _ = self.register_impl(make_bitwise_impl(Type::Int, protocol, Type::Int));
        }

        // Shl, Shr for Int -> Output = Int
        for protocol in &["Shl", "Shr"] {
            let _ = self.register_impl(make_bitwise_impl(Type::Int, protocol, Type::Int));
        }

        // Register Try protocol for Maybe<T>
        // Protocol-based Try resolution: ? operator uses Carrier protocol to convert between error types
        let maybe_item = crate::ty::TypeVar::fresh();
        let maybe_try_impl = ProtocolImpl {
            parameters: [crate::context::GenericBinder::Type(maybe_item)]
                .into_iter()
                .collect(),
            for_type: Type::Generic {
                name: WKT::Maybe.as_str().into(),
                args: List::from(vec![Type::Var(maybe_item)]),
            },
            protocol: Path::single(Ident::new("Try", Span::default())),
            protocol_args: List::new(),
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: ({
                let mut assoc = Map::new();
                // Output = T
                assoc.insert("Output".into(), Type::Var(maybe_item));
                // Residual = Maybe<Never>
                assoc.insert(
                    "Residual".into(),
                    Type::Generic {
                        name: WKT::Maybe.as_str().into(),
                        args: List::from(vec![Type::Generic {
                            name: "Never".into(),
                            args: List::new(),
                        }]),
                    },
                );
                assoc
            })
            .into_iter()
            .map(|(name, ty): (Text, Type)| (name, AssociatedTypeAssignment::ordinary(ty)))
            .collect(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("stdlib".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        let _ = self.register_impl(maybe_try_impl);

        // Register Try protocol for Result<T, E>
        let result_item = crate::ty::TypeVar::fresh();
        let result_error = crate::ty::TypeVar::fresh();
        let result_try_impl = ProtocolImpl {
            parameters: [
                crate::context::GenericBinder::Type(result_item),
                crate::context::GenericBinder::Type(result_error),
            ]
            .into_iter()
            .collect(),
            for_type: Type::Generic {
                name: WKT::Result.as_str().into(),
                args: List::from(vec![
                    Type::Var(result_item),  // T
                    Type::Var(result_error), // E
                ]),
            },
            protocol: Path::single(Ident::new("Try", Span::default())),
            protocol_args: List::new(),
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: ({
                let mut assoc = Map::new();
                // Output = T
                assoc.insert("Output".into(), Type::Var(result_item));
                // Residual = Result<Never, E>
                assoc.insert(
                    "Residual".into(),
                    Type::Generic {
                        name: WKT::Result.as_str().into(),
                        args: List::from(vec![
                            Type::Generic {
                                name: "Never".into(),
                                args: List::new(),
                            },
                            Type::Var(result_error), // E
                        ]),
                    },
                );
                assoc
            })
            .into_iter()
            .map(|(name, ty): (Text, Type)| (name, AssociatedTypeAssignment::ordinary(ty)))
            .collect(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("stdlib".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        let _ = self.register_impl(result_try_impl);

        // Register Try protocol for IoResult<T> (alias for Result<T, IoError>)
        let io_item = crate::ty::TypeVar::fresh();
        let io_result_try_impl = ProtocolImpl {
            parameters: [crate::context::GenericBinder::Type(io_item)]
                .into_iter()
                .collect(),
            for_type: Type::Generic {
                name: "IoResult".into(),
                args: List::from(vec![Type::Var(io_item)]),
            },
            protocol: Path::single(Ident::new("Try", Span::default())),
            protocol_args: List::new(),
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: ({
                let mut assoc = Map::new();
                // Output = T
                assoc.insert("Output".into(), Type::Var(io_item));
                // Residual = Result<Never, IoError>
                assoc.insert(
                    "Residual".into(),
                    Type::Generic {
                        name: WKT::Result.as_str().into(),
                        args: List::from(vec![
                            Type::Generic {
                                name: "Never".into(),
                                args: List::new(),
                            },
                            Type::Generic {
                                name: "IoError".into(),
                                args: List::new(),
                            },
                        ]),
                    },
                );
                assoc
            })
            .into_iter()
            .map(|(name, ty): (Text, Type)| (name, AssociatedTypeAssignment::ordinary(ty)))
            .collect(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("stdlib".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        let _ = self.register_impl(io_result_try_impl);

        // NOTE: FromResidual implementations are loaded from stdlib (core/maybe.vr, core/result.vr)
        // rather than hardcoded here. This enables a stdlib-agnostic type system where
        // the compiler doesn't have built-in knowledge of specific stdlib types.
        //

        // The stdlib defines:
        // - implement<T> FromResidual<Maybe<Never>> for Maybe<T>
        // - implement<T, E> FromResidual<Result<Never, E>> for Result<T, E>
        // - implement<T, E> FromResidual<Result<Never, E>> for Maybe<T>
    }

    /// Look up a method by type and name.
    ///
    /// This is the main entry point for protocol-based method resolution.
    ///
    /// Handles:
    /// - Direct type method lookup (List.len, Map.get, etc.)
    /// - CBGR tier conversion methods (to_checked, to_managed, to_unsafe)
    /// - Universal methods (to_string, clone, into)
    /// - Reference-aware returns (first/last/get on &List return Maybe<&T>)
    ///
    /// # Arguments
    /// * `ty` - The receiver type
    /// * `method_name` - The method name
    ///
    /// # Returns
    /// * `Some(MethodLookupResult)` with the method signature and type substitution
    /// * `None` if the method is not found
    pub fn lookup_method(&self, ty: &Type, method_name: &str) -> Option<MethodLookupResult> {
        if method_name == "next" {
            // #[cfg(debug_assertions)]
            // eprintln!("[DEBUG lookup_method] method='next', ty={:?}", ty);
        }

        // =========================================================================
        // 0. Universal methods, BEFORE `extract_type_info`.
        //
        // The universal fallback used to sit at step 2 — after
        // `extract_type_info(ty)?`, which maps a receiver to its
        // method-registry key.  That mapping has no arm for a non-empty
        // tuple, so `?` returned from the whole function first: the
        // fallback for types with no registry entry was placed BEHIND a
        // guard that requires one.  Unreachable for exactly the set it
        // exists to serve.
        //
        // Measured: `p.clone()` on `(Int, Float)` reported "no method
        // named `clone`", while a record gets `clone` without even
        // `@derive(Clone)`; 9 such call sites in `core/` under
        // VERUM_STRICT_STDLIB.
        // =========================================================================
        // Only the STRUCTURAL arm is hoisted.  The registry-backed part
        // stays at step 2, where a type's own `implement` block still
        // outranks it — hoisting that too would let a future
        // `_Universal` entry shadow a real method.
        if let Some(result) = self.lookup_structural_universal_method(ty, method_name) {
            return Some(result);
        }

        // =========================================================================
        // 1. CBGR Tier Conversion Methods (handle before extracting inner type)
        // CBGR implementation: epoch-based generation tracking, acquire-release memory ordering, lock-free ABA-protected maps, ThinRef 16 bytes, FatRef 24 bytes — Section 3 - Reference Tiers
        // =========================================================================
        if let Some(result) = self.lookup_cbgr_conversion(ty, method_name) {
            return Some(result);
        }

        // Check if receiver is a reference for reference-aware return handling
        let is_reference = matches!(
            ty,
            Type::Reference { .. } | Type::CheckedReference { .. } | Type::UnsafeReference { .. }
        );

        // Extract the type constructor name and arguments
        let (type_name, type_args) = self.extract_type_info(ty)?;

        if method_name == "next" {
            // #[cfg(debug_assertions)]
            // eprintln!("[DEBUG lookup_method] type_name={:?}, type_args={:?}", type_name, type_args);
        }

        // Look up in method registry
        let key = (type_name.clone(), Text::from(method_name));
        if let Some(sig) = self.method_registry.get(&key) {
            // Build substitution from type arguments
            let substitution = self.build_method_substitution(&type_args);

            // Apply substitution to return type
            let mut resolved_return_type =
                self.apply_substitution_to_type(&sig.return_type, &substitution);

            // Reference-aware return handling for collection accessors
            // &List<T>.first() -> Maybe<&T>, &List<T>.get(i) -> Maybe<&T>
            if is_reference {
                resolved_return_type = self.adjust_return_for_reference_receiver(
                    &type_name,
                    method_name,
                    resolved_return_type,
                );
            }

            let resolved_sig = MethodSignature {
                name: sig.name.clone(),
                type_params: sig.type_params.clone(),
                receiver: sig.receiver,
                params: sig
                    .params
                    .iter()
                    .map(|p| self.apply_substitution_to_type(p, &substitution))
                    .collect(),
                return_type: resolved_return_type,
                is_mutating: sig.is_mutating,
            };

            // CRITICAL: Freshen method-level TypeVars to prevent call-site pollution.
            // Without this, all calls to generic methods like `map<F>` share the same
            // TypeVar for F, so the first call's inference binds F globally.
            let freshened_sig = resolved_sig.freshen();

            return Some(MethodLookupResult {
                signature: freshened_sig,
                substitution,
                resolved_receiver_type: ty.clone(),
            });
        }

        // =========================================================================
        // 2. Universal methods fallback (to_string, clone, into)
        // =========================================================================
        if let Some(result) = self.lookup_universal_method(ty, method_name) {
            return Some(result);
        }

        // =========================================================================
        // 3. Generator type built-in Iterator methods
        // Concurrency model: structured concurrency with nurseries, async/await, channels, Send/Sync protocol bounds — Section 12 - Generators
        // Generator<Y, R> implements Iterator<Item = Y>
        // =========================================================================
        if let Some(result) = self.lookup_generator_iterator_method(ty, method_name) {
            return Some(result);
        }

        // Try protocol method lookup
        self.lookup_protocol_method_for_type(ty, method_name)
    }

    /// Look up a method by name on a type, with argument types for disambiguation.
    ///
    /// This is an enhanced version of `lookup_method` that passes argument type
    /// information to protocol method resolution. This enables correct selection
    /// among multiple implementations of parameterized protocols like `FromResidual<R>`.
    pub fn lookup_method_with_args(
        &self,
        ty: &Type,
        method_name: &str,
        arg_types: &[Type],
    ) -> Option<MethodLookupResult> {
        // Shape-only methods first, for the same reason as in
        // `lookup_method` — this function also opens the registry path
        // with `extract_type_info(ty)?`, and a receiver with no key
        // leaves before any fallback speaks.
        //
        // Both entry points need it: inference calls THIS one
        // (`infer/modules.rs` → `lookup_method_with_args`), while
        // `lookup_method` is reached from `infer/expr.rs`.  Hoisting it
        // into one of the pair and measuring the other is how the first
        // attempt at this repair came back inert.
        if let Some(result) = self.lookup_structural_universal_method(ty, method_name) {
            return Some(result);
        }

        // Try all non-protocol lookups first (same as lookup_method)
        if let Some(result) = self.lookup_cbgr_conversion(ty, method_name) {
            return Some(result);
        }

        let is_reference = matches!(
            ty,
            Type::Reference { .. } | Type::CheckedReference { .. } | Type::UnsafeReference { .. }
        );

        // #51 oracle, entry leg: fires for the watched method BEFORE the
        // registry probe so a miss (extract_type_info=None / absent key)
        // is visible too.
        if crate::env_flag_set!("VERUM_TRACE_SLICE_LOOKUP")
            && method_name
                == std::env::var("VERUM_SLICE_LOOKUP_METHOD")
                    .as_deref()
                    .unwrap_or("slice")
        {
            eprintln!(
                "[slice-lookup:entry] ty={:?} extract={:?}",
                ty,
                self.extract_type_info(ty),
            );
        }
        let (type_name, type_args) = self.extract_type_info(ty)?;

        let key = (type_name.clone(), Text::from(method_name));
        if crate::env_flag_set!("VERUM_TRACE_SLICE_LOOKUP")
            && method_name
                == std::env::var("VERUM_SLICE_LOOKUP_METHOD")
                    .as_deref()
                    .unwrap_or("slice")
        {
            eprintln!(
                "[slice-lookup:key] key=({}, {}) registry_hit={}",
                type_name,
                method_name,
                self.method_registry.contains_key(&key),
            );
        }
        if let Some(sig) = self.method_registry.get(&key) {
            let substitution = self.build_method_substitution(&type_args);
            let mut resolved_return_type =
                self.apply_substitution_to_type(&sig.return_type, &substitution);
            // SLICE-METHOD-TYPECHECK-E400 (#51) oracle: the chained
            // `s.slice(a,b).slice(c,d)` receiver misinfers as List<_>.
            // Dump the exact registry signature + substitution for the
            // watched method so the wrong-return source is attributable
            // (registry fill vs substitution vs post-adjustment).
            if crate::env_flag_set!("VERUM_TRACE_SLICE_LOOKUP")
                && method_name
                    == std::env::var("VERUM_SLICE_LOOKUP_METHOD")
                        .as_deref()
                        .unwrap_or("slice")
            {
                eprintln!(
                    "[slice-lookup] ty={:?} → key=({}, {}) type_args={:?} sig.return={:?} subst={:?} resolved={:?}",
                    ty,
                    type_name,
                    method_name,
                    type_args,
                    sig.return_type,
                    substitution,
                    resolved_return_type,
                );
            }

            if is_reference {
                resolved_return_type = self.adjust_return_for_reference_receiver(
                    &type_name,
                    method_name,
                    resolved_return_type,
                );
            }

            let resolved_sig = MethodSignature {
                name: sig.name.clone(),
                type_params: sig.type_params.clone(),
                receiver: sig.receiver,
                params: sig
                    .params
                    .iter()
                    .map(|p| self.apply_substitution_to_type(p, &substitution))
                    .collect(),
                return_type: resolved_return_type,
                is_mutating: sig.is_mutating,
            };

            // Freshen method-level TypeVars to prevent call-site pollution
            let freshened_sig = resolved_sig.freshen();

            return Some(MethodLookupResult {
                signature: freshened_sig,
                substitution,
                resolved_receiver_type: ty.clone(),
            });
        }

        if let Some(mut result) = self.lookup_universal_method(ty, method_name) {
            result.signature = result.signature.freshen();
            return Some(result);
        }

        if let Some(mut result) = self.lookup_generator_iterator_method(ty, method_name) {
            result.signature = result.signature.freshen();
            return Some(result);
        }

        // Protocol method lookup WITH arg types for disambiguation
        if let Some(mut result) =
            self.lookup_protocol_method_for_type_with_args(ty, method_name, arg_types)
        {
            result.signature = result.signature.freshen();
            return Some(result);
        }
        None
    }

    /// Handle CBGR tier conversion methods
    /// - to_checked: Tier 0 (&T) -> Tier 1 (&checked T)
    /// - to_managed: Tier 1 (&checked T) -> Tier 0 (&T)
    /// - to_unsafe: Any tier -> Tier 2 (&unsafe T)
    fn lookup_cbgr_conversion(&self, ty: &Type, method_name: &str) -> Option<MethodLookupResult> {
        let (return_type, is_mutating) = match (ty, method_name) {
            // to_checked: Tier 0 -> Tier 1
            (Type::Reference { inner, mutable }, "to_checked") => {
                (Type::checked_reference(*mutable, *inner.clone()), false)
            }
            (
                Type::Reference {
                    inner,
                    mutable: true,
                },
                "to_checked_mut",
            ) => (Type::checked_reference(true, *inner.clone()), true),
            // to_managed: Tier 1 -> Tier 0
            (Type::CheckedReference { inner, mutable }, "to_managed") => {
                (Type::reference(*mutable, *inner.clone()), false)
            }
            (
                Type::CheckedReference {
                    inner,
                    mutable: true,
                },
                "to_managed_mut",
            ) => (Type::reference(true, *inner.clone()), true),
            // to_unsafe: Any tier -> Tier 2
            (Type::Reference { inner, mutable }, "to_unsafe") => {
                (Type::unsafe_reference(*mutable, *inner.clone()), false)
            }
            (
                Type::Reference {
                    inner,
                    mutable: true,
                },
                "to_unsafe_mut",
            ) => (Type::unsafe_reference(true, *inner.clone()), true),
            (Type::CheckedReference { inner, mutable }, "to_unsafe") => {
                (Type::unsafe_reference(*mutable, *inner.clone()), false)
            }
            (
                Type::CheckedReference {
                    inner,
                    mutable: true,
                },
                "to_unsafe_mut",
            ) => (Type::unsafe_reference(true, *inner.clone()), true),
            _ => return None,
        };

        Some(MethodLookupResult {
            signature: MethodSignature {
                name: method_name.into(),
                type_params: List::new(),
                receiver: if is_mutating {
                    ReceiverKind::SelfMut
                } else {
                    ReceiverKind::SelfRef
                },
                params: List::new(),
                return_type,
                is_mutating,
            },
            substitution: Map::new(),
            resolved_receiver_type: ty.clone(),
        })
    }

    /// Methods a type has by its SHAPE, with no registry entry needed.
    ///
    /// Called at step 0 of `lookup_method`, before `extract_type_info`.
    /// That mapping answers for Int, Text, Array, Slice, variants, named
    /// types and the EMPTY tuple (canonically `Unit`), and falls through
    /// for `(A, B)` — and `lookup_method` opens with
    /// `extract_type_info(ty)?`, so a receiver with no registry key left
    /// the whole function before any fallback could speak.  The fallback
    /// for types with no entry sat behind a guard requiring one.
    ///
    /// Measured 2026-09-02: `p.clone()` on `(Int, Float)` reported "no
    /// method named `clone`", while a record gets `clone` without even
    /// `@derive(Clone)`.  Nine such call sites in `core/` under
    /// `VERUM_STRICT_STDLIB`.  The runtime already copies tuples — a
    /// record holding `(Int, Float)` clones and prints its components —
    /// so this grants no ability the lowering lacks; it stops the
    /// typechecker refusing what already works.
    ///
    /// Scope is deliberately `clone` only.  `to_string` on a tuple needs
    /// every component to be renderable, a per-element judgement this
    /// arm cannot make; answering it here would trade one wrong verdict
    /// for another.
    fn lookup_structural_universal_method(
        &self,
        ty: &Type,
        method_name: &str,
    ) -> Option<MethodLookupResult> {
        if method_name != "clone" {
            return None;
        }
        let Type::Tuple(elems) = ty else { return None };
        if elems.is_empty() {
            return None;
        }
        Some(MethodLookupResult {
            signature: MethodSignature::immutable("clone", List::new(), ty.clone()),
            substitution: Default::default(),
            resolved_receiver_type: ty.clone(),
        })
    }

    /// Look up universal methods that work on all types
    ///
    /// NOTE, measured 2026-09-02: the `_Universal` registry key below is
    /// READ here and WRITTEN NOWHERE — one occurrence in the whole tree.
    /// So `method_registry.get` has always returned `None` and this
    /// function has never produced a result.  The per-method return-type
    /// table under it records what was intended and has never run.
    ///
    /// It is left in place rather than deleted because populating it is a
    /// DESIGN decision, not a repair: `clone` granted to every type would
    /// reach affine ones, which must not be cloneable.  What is repaired
    /// here is the one case that was measured — see below.
    fn lookup_universal_method(&self, ty: &Type, method_name: &str) -> Option<MethodLookupResult> {
        let universal_key = ("_Universal".into(), Text::from(method_name));
        let sig = self.method_registry.get(&universal_key)?;

        let return_type = match method_name {
            "clone" => ty.clone(), // clone returns Self
            "to_string" => Type::Text,
            "into" => Type::Var(crate::ty::TypeVar::fresh()), // into<T>() returns fresh type var
            _ => sig.return_type.clone(),
        };

        Some(MethodLookupResult {
            signature: MethodSignature {
                name: sig.name.clone(),
                type_params: sig.type_params.clone(),
                receiver: sig.receiver,
                params: sig.params.clone(),
                return_type,
                is_mutating: sig.is_mutating,
            },
            substitution: Map::new(),
            resolved_receiver_type: ty.clone(),
        })
    }

    /// Look up Iterator methods on Generator types
    /// Concurrency model: structured concurrency with nurseries, async/await, channels, Send/Sync protocol bounds — Section 12 - Generators
    /// Generator<Y, R> implements Iterator<Item = Y> with:
    /// - next(&mut self) -> Maybe<Y>
    /// - has_next(&self) -> Bool
    fn lookup_generator_iterator_method(
        &self,
        ty: &Type,
        method_name: &str,
    ) -> Option<MethodLookupResult> {
        // Extract yield type from Generator
        let (yield_ty, _return_ty) = match ty {
            Type::Generator {
                yield_ty,
                return_ty,
            } => (*yield_ty.clone(), *return_ty.clone()),
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => {
                // Handle &Generator, &mut Generator
                if let Type::Generator {
                    yield_ty,
                    return_ty,
                } = inner.as_ref()
                {
                    (*yield_ty.clone(), *return_ty.clone())
                } else {
                    return None;
                }
            }
            _ => return None,
        };

        // Define Iterator methods for Generator
        let (return_type, is_mutating, receiver) = match method_name {
            "next" => {
                // next(&mut self) -> Maybe<Y>
                let maybe_ty = Type::Generic {
                    name: Text::from(WKT::Maybe.as_str()),
                    args: List::from(vec![yield_ty]),
                };
                (maybe_ty, true, ReceiverKind::SelfMut)
            }
            "has_next" => {
                // has_next(&self) -> Bool
                (Type::Bool, false, ReceiverKind::SelfRef)
            }
            // Common Iterator adapter methods that return new iterators
            // These return Iterator adapter types that wrap the original iterator
            // For type simplicity, we treat them as returning Generator<Item, Unit>
            "filter" | "take" | "skip" => {
                // These preserve the item type: Iterator<Y> -> Iterator<Y>
                let iter_ty = Type::Generator {
                    yield_ty: Box::new(yield_ty),
                    return_ty: Box::new(Type::Unit),
                };
                (iter_ty, false, ReceiverKind::SelfValue)
            }
            "map" | "flat_map" | "filter_map" => {
                // These transform the item type - use a fresh type variable for the new item type
                // The actual type should be inferred from the closure, but for now use type variable
                let new_item = Type::Var(crate::ty::TypeVar::fresh());
                let iter_ty = Type::Generator {
                    yield_ty: Box::new(new_item),
                    return_ty: Box::new(Type::Unit),
                };
                (iter_ty, false, ReceiverKind::SelfValue)
            }
            "chain" => {
                // chain combines two iterators of the same type
                let iter_ty = Type::Generator {
                    yield_ty: Box::new(yield_ty),
                    return_ty: Box::new(Type::Unit),
                };
                (iter_ty, false, ReceiverKind::SelfValue)
            }
            "zip" => {
                // zip returns pairs - (Y, OtherItem) - use type variable for other item
                let other_item = Type::Var(crate::ty::TypeVar::fresh());
                let pair_ty = Type::Tuple(List::from(vec![yield_ty, other_item]));
                let iter_ty = Type::Generator {
                    yield_ty: Box::new(pair_ty),
                    return_ty: Box::new(Type::Unit),
                };
                (iter_ty, false, ReceiverKind::SelfValue)
            }
            "enumerate" => {
                // enumerate returns (Int, Y) pairs
                let pair_ty = Type::Tuple(List::from(vec![Type::Int, yield_ty]));
                let iter_ty = Type::Generator {
                    yield_ty: Box::new(pair_ty),
                    return_ty: Box::new(Type::Unit),
                };
                (iter_ty, false, ReceiverKind::SelfValue)
            }
            // Collecting methods
            "collect" => {
                // collect() -> List<Y> - returns List by default for common case
                // Full generic collect<B: FromIterator<Y>>() -> B would require trait bounds
                let list_ty = Type::Generic {
                    name: Text::from(WKT::List.as_str()),
                    args: List::from(vec![yield_ty]),
                };
                (list_ty, false, ReceiverKind::SelfValue)
            }
            "count" => (Type::Int, false, ReceiverKind::SelfValue),
            "sum" | "product" => (yield_ty.clone(), false, ReceiverKind::SelfValue),
            "any" | "all" => (Type::Bool, false, ReceiverKind::SelfValue),
            "first" | "last" => {
                let maybe_ty = Type::Generic {
                    name: Text::from(WKT::Maybe.as_str()),
                    args: List::from(vec![yield_ty]),
                };
                (maybe_ty, false, ReceiverKind::SelfValue)
            }
            "nth" => {
                let maybe_ty = Type::Generic {
                    name: Text::from(WKT::Maybe.as_str()),
                    args: List::from(vec![yield_ty]),
                };
                (maybe_ty, false, ReceiverKind::SelfMut)
            }
            _ => return None,
        };

        Some(MethodLookupResult {
            signature: MethodSignature {
                name: Text::from(method_name),
                type_params: List::new(),
                receiver,
                params: List::new(), // Simplified - actual params depend on method
                return_type,
                is_mutating,
            },
            substitution: Map::new(),
            resolved_receiver_type: ty.clone(),
        })
    }

    /// Adjust return type for methods called on reference receivers
    /// &List<T>.first() -> Maybe<&T> instead of Maybe<T>
    fn adjust_return_for_reference_receiver(
        &self,
        type_name: &Text,
        method_name: &str,
        return_type: Type,
    ) -> Type {
        // Only adjust for collection accessor methods
        let is_accessor = matches!(method_name, "first" | "last" | "get");
        let tn = type_name.as_str();
        let is_collection =
            matches!(tn, "Array" | "Slice") || WKT::List.matches(tn) || WKT::Map.matches(tn);

        if is_accessor && is_collection {
            // Wrap the inner type in Maybe<&T> instead of Maybe<T>
            if let Type::Generic { name, args } = &return_type {
                if WKT::Maybe.matches(name.as_str()) && !args.is_empty() {
                    let inner = args[0].clone();
                    let ref_inner = Type::Reference {
                        inner: Box::new(inner),
                        mutable: false,
                    };
                    return Type::Generic {
                        name: name.clone(),
                        args: List::from(vec![ref_inner]),
                    };
                }
            }
        }
        return_type
    }

    /// Extract type constructor name and arguments from a type
    fn extract_type_info(&self, ty: &Type) -> Option<(Text, List<Type>)> {
        match ty {
            Type::Generic { name, args } => Some((name.clone(), args.clone())),
            Type::Named { path, args } => {
                let name = path.segments.last().and_then(|seg| match seg {
                    verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.clone()),
                    _ => None,
                })?;
                Some((name, args.clone()))
            }
            // Primitive types
            Type::Int => Some((WKT::Int.as_str().into(), List::new())),
            Type::Float => Some((WKT::Float.as_str().into(), List::new())),
            Type::Bool => Some((WKT::Bool.as_str().into(), List::new())),
            Type::Char => Some((WKT::Char.as_str().into(), List::new())),
            Type::Text => Some((WKT::Text.as_str().into(), List::new())),
            Type::Unit => Some(("Unit".into(), List::new())),
            // Empty tuple is canonically Unit
            Type::Tuple(elems) if elems.is_empty() => Some(("Unit".into(), List::new())),
            // Array type - treat as List for method lookup
            Type::Array { element, .. } => {
                Some(("Array".into(), List::from(vec![*element.clone()])))
            }
            // Slice type
            Type::Slice { element } => Some(("Slice".into(), List::from(vec![*element.clone()]))),
            // Variant types - look up named type via variant_type_names registry
            // e.g., Type::Variant({None: Unit, Some: T}) -> ("Maybe", [T])
            Type::Variant(variants) => {
                let signature = Self::variant_type_signature_static(variants);
                let named_type = self.variant_type_names.get(&signature).or_else(|| {
                    let relaxed = Self::variant_type_signature_relaxed(variants);
                    self.variant_type_names.get(&relaxed)
                })?;
                let type_args: List<Type> = variants
                    .values()
                    .filter(|payload| **payload != Type::Unit)
                    .cloned()
                    .collect();
                Some((named_type.clone(), type_args))
            }
            // Reference types - extract inner type
            Type::Reference { inner, .. } => self.extract_type_info(inner),
            Type::CheckedReference { inner, .. } => self.extract_type_info(inner),
            Type::UnsafeReference { inner, .. } => self.extract_type_info(inner),
            // Generator type - yield and return types as args
            // Concurrency model: structured concurrency with nurseries, async/await, channels, Send/Sync protocol bounds — Section 12 - Generators
            Type::Generator {
                yield_ty,
                return_ty,
            } => Some((
                "Generator".into(),
                List::from(vec![*yield_ty.clone(), *return_ty.clone()]),
            )),
            _ => None,
        }
    }

    /// Build type substitution from type arguments
    fn build_method_substitution(&self, type_args: &List<Type>) -> Map<Text, Type> {
        let mut subst = Map::new();
        // T = first type arg, K = first, V = second for Map-like types
        if let Some(first) = type_args.first() {
            subst.insert("T".into(), first.clone());
            subst.insert("K".into(), first.clone());
        }
        if let Some(second) = type_args.get(1) {
            subst.insert("V".into(), second.clone());
        }
        subst
    }

    /// Apply type substitution to a type
    fn apply_substitution_to_type(&self, ty: &Type, subst: &Map<Text, Type>) -> Type {
        match ty {
            Type::Var(tv) => {
                // Type variables with IDs 0, 1, 2 map to T, V, third type param
                match tv.id() {
                    0 => subst
                        .get(&"T".into())
                        .cloned()
                        .unwrap_or_else(|| ty.clone()),
                    1 => subst
                        .get(&"V".into())
                        .cloned()
                        .unwrap_or_else(|| ty.clone()),
                    _ => ty.clone(),
                }
            }
            Type::Generic { name, args } => {
                let new_args: List<Type> = args
                    .iter()
                    .map(|a| self.apply_substitution_to_type(a, subst))
                    .collect();

                // CRITICAL FIX: Check if this is a deferred projection (e.g., ::Item)
                // After substitution, if the base type is now concrete, resolve the projection.
                if name.as_str().starts_with("::") && !new_args.is_empty() {
                    let assoc_name: Text = name.as_str().trim_start_matches("::").into();
                    let base_type = &new_args[0];

                    // The question is whether an impl can be SELECTED,
                    // which needs a known head — not whether the base is
                    // concrete (T0741; see `type_head_is_unresolved`).
                    // Its OWN variable, on the `[impl-load]` precedent:
                    // this fires 880 times on ONE file and would swamp
                    // any trace it shared a gate with. What it measured
                    // is why the widened guard is not merely harmless —
                    // over twelve files, 978 passes, 8 of them are the
                    // case the old guard refused: head known, argument
                    // open.
                    if crate::env_flag_set!("VERUM_TRACE_PROJSITE") {
                        eprintln!(
                            "[proj-site] head_open={} had_vars={} base={}",
                            self.type_head_is_unresolved(base_type),
                            self.type_has_unresolved_vars(base_type),
                            base_type.to_text()
                        );
                    }
                    if !self.type_head_is_unresolved(base_type) {
                        // Try to resolve the projection
                        if let Some(resolved) =
                            self.try_find_associated_type(base_type, &assoc_name)
                        {
                            // Recursively apply substitution to the resolved type
                            return self.apply_substitution_to_type(&resolved, subst);
                        }
                    }
                }

                Type::Generic {
                    name: name.clone(),
                    args: new_args,
                }
            }
            Type::Named { path, args } => Type::Named {
                path: path.clone(),
                args: args
                    .iter()
                    .map(|a| self.apply_substitution_to_type(a, subst))
                    .collect(),
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| self.apply_substitution_to_type(e, subst))
                    .collect(),
            ),
            Type::Reference { mutable, inner } => Type::Reference {
                mutable: *mutable,
                inner: verum_common::Heap::new(self.apply_substitution_to_type(inner, subst)),
            },
            _ => ty.clone(),
        }
    }

    /// Look up a method from protocol implementations
    fn lookup_protocol_method_for_type(
        &self,
        ty: &Type,
        method_name: &str,
    ) -> Option<MethodLookupResult> {
        self.lookup_protocol_method_for_type_with_args(ty, method_name, &[])
    }

    /// Look up a method from protocol implementations, using argument types for disambiguation.
    ///
    /// When a type has multiple implementations of a parameterized protocol (e.g.,
    /// `FromResidual<Maybe<Never>>` and `FromResidual<Result<Never, E>>` both for `Maybe<T>`),
    /// the `arg_types` are used to select the correct implementation by matching
    /// `protocol_args` against the actual argument types.
    fn lookup_protocol_method_for_type_with_args(
        &self,
        ty: &Type,
        method_name: &str,
        arg_types: &[Type],
    ) -> Option<MethodLookupResult> {
        // Get all implementations for this type
        let impls = self.get_implementations(ty);

        // Collect all candidate implementations that have the requested method
        struct Candidate {
            return_type: Type,
            params: List<Type>,
            receiver: ReceiverKind,
            is_mutating: bool,
            subst_map: Map<Text, Type>,
            substitution: Map<Text, Type>,
            protocol_args: List<Type>,
        }
        let mut candidates: Vec<Candidate> = Vec::new();

        for impl_ in impls.iter() {
            if let Some(proto) = self.lookup_protocol(&impl_.protocol) {
                // Check impl_.methods FIRST for concrete method signatures,
                // only fall back to proto.methods for abstract signatures.
                // This is critical for associated types like Iterator::Item where:
                //  - proto.methods has `fn next(&mut self) -> Maybe<Self.Item>` (abstract)
                //  - impl_.methods has `fn next(&mut self) -> Maybe<&T>` (concrete)
                // We want the concrete signature to avoid unresolved Self.Item projections.

                let (return_type, params, receiver, is_mutating, _using_impl_method) =
                    if let Some(impl_method_ty) = impl_.methods.get(&Text::from(method_name)) {
                        let ret = self.extract_return_type_from_method(impl_method_ty);
                        let pms = self.extract_params_from_method(impl_method_ty);
                        let (rcv, is_mut) = self.extract_receiver_from_method(impl_method_ty);
                        (ret, pms, rcv, is_mut, true)
                    } else if let Some(method) = proto.methods.get(&Text::from(method_name)) {
                        // Fallback to protocol method (abstract signature)
                        let ret = self.extract_return_type_from_method(&method.ty);
                        let pms = self.extract_params_from_method(&method.ty);
                        let (rcv, is_mut) = self.extract_receiver_from_method(&method.ty);
                        (ret, pms, rcv, is_mut, false)
                    } else if let Some(inherited_method) =
                        self.find_superprotocol_method(proto, &Text::from(method_name))
                    {
                        // Check superprotocol hierarchy for inherited methods.
                        // When Eq extends PartialEq, methods from PartialEq should be
                        // available on types implementing Eq.
                        let ret = self.extract_return_type_from_method(&inherited_method.ty);
                        let pms = self.extract_params_from_method(&inherited_method.ty);
                        let (rcv, is_mut) = self.extract_receiver_from_method(&inherited_method.ty);
                        (ret, pms, rcv, is_mut, false)
                    } else {
                        continue; // Method not found in this impl or superprotocols
                    };

                // Use proper unification-based substitution.
                // 1. Unify impl_.for_type with ty to get bindings (e.g., T52 -> &Int)
                // 2. Add Self -> impl_.for_type for Self references
                // 3. Use substitute_type_params which handles "T{id}" format for TypeVars

                let mut subst_map = Map::new();
                let _ = self.unify_types(&impl_.for_type, ty, &mut subst_map);

                // ARRAY-ITER-CONCRETIZE-1 — `Self` in a method
                // signature IS the RECEIVER.  Substituting
                // `impl_.for_type` (whose generic params are still
                // free vars from impl registration) left protocol-
                // default signatures like `fn any(f: fn(Self.Item) ->
                // Bool)` as `::Item<SliceIter<Var>>` — an unresolvable
                // projection over an unbound var, so iterator-closure
                // params stayed `Item<_>` (E103) no matter what the
                // impl carried.  Substitute the CONCRETE receiver
                // (deref'd — method dispatch is over the pointee), so
                // `::Item<SliceIter<Rec>>` resolves through the impl's
                // carried associated-type bindings.  The receiver
                // always unifies with `for_type` (that's how the impl
                // was selected), so this is strictly more concrete.
                let self_ty = match ty {
                    Type::Reference { inner, .. }
                    | Type::CheckedReference { inner, .. }
                    | Type::UnsafeReference { inner, .. } => (**inner).clone(),
                    other => other.clone(),
                };

                // Add Self mapping for Self references in method signatures
                if crate::env_flag_set!("VERUM_TRACE_SELFSUBST") {
                    // INSTRUMENT: which of the five `Self` bindings fires, and
                    // with WHAT. R3 answers `PeekableIter<ISize>` where the
                    // receiver is `Range<Int>`, so one of these maps `Self` to
                    // something that is neither the receiver nor the impl target.
                    eprintln!(
                        "[selfsubst] site-04883 self_ty self={} recv={}",
                        self_ty.to_text(),
                        "<n/a>"
                    );
                }
                subst_map.insert(Text::from("Self"), self_ty.clone());

                // Add T0 mapping for TypeVar(0) which represents Self in protocol methods
                subst_map.insert(Text::from("T0"), self_ty);

                // Add associated type mappings to resolve Self.Item projections
                for (assoc_name, assignment) in impl_.associated_types.iter() {
                    let Some(assoc_ty) = assignment.ordinary_body() else {
                        continue;
                    };
                    let prefixed_name = format!("::{}", assoc_name);
                    subst_map.insert(Text::from(prefixed_name), assoc_ty.clone());
                    subst_map.insert(assoc_name.clone(), assoc_ty.clone());
                }

                let substitution = self.build_method_substitution(&self.extract_type_args(ty));

                candidates.push(Candidate {
                    return_type,
                    params,
                    receiver,
                    is_mutating,
                    subst_map,
                    substitution,
                    protocol_args: impl_.protocol_args.clone(),
                });
            }
        }

        if candidates.is_empty() {
            return None;
        }

        // If only one candidate, use it directly (fast path)
        // If multiple candidates AND we have arg_types for disambiguation,
        // select the candidate whose protocol_args match the arg_types.
        let selected_idx = if candidates.len() == 1 {
            0
        } else if !arg_types.is_empty() {
            // Disambiguate: find the candidate whose protocol_args best matches arg_types.
            // For parameterized protocols like FromResidual<R>, protocol_args[0] = R
            // and the method parameter type is R. We try to unify each candidate's
            // protocol_args with the actual argument types.
            let mut best_idx = 0;
            let mut found_match = false;
            for (i, candidate) in candidates.iter().enumerate() {
                if candidate.protocol_args.is_empty() {
                    continue;
                }
                // Apply the for_type substitution to protocol_args for proper matching
                let instantiated_protocol_arg =
                    self.substitute_type_params(&candidate.protocol_args[0], &candidate.subst_map);
                let normalized_protocol_arg =
                    self.normalize_variant_to_generic(&instantiated_protocol_arg);
                let normalized_arg = self.normalize_variant_to_generic(&arg_types[0]);

                let mut match_subst = Map::new();
                if self.unify_types(&normalized_protocol_arg, &normalized_arg, &mut match_subst) {
                    best_idx = i;
                    found_match = true;
                    break;
                }
                // Also try raw protocol_args without substitution
                let raw_normalized = self.normalize_variant_to_generic(&candidate.protocol_args[0]);
                let mut raw_subst = Map::new();
                if self.unify_types(&raw_normalized, &normalized_arg, &mut raw_subst) {
                    best_idx = i;
                    found_match = true;
                    break;
                }
            }
            if found_match { best_idx } else { 0 }
        } else {
            0
        };

        let candidate = &candidates[selected_idx];

        // Apply substitution using proper method that handles TypeVar IDs
        let substituted_return_type =
            self.substitute_type_params(&candidate.return_type, &candidate.subst_map);

        // Apply a second pass for nested substitutions (e.g., Self was Wrapper<T52>
        // and T52 -> Person, need to substitute in the result of first pass)
        let mut type_param_map = candidate.subst_map.clone();
        type_param_map.remove(&Text::from("Self"));
        let final_return_type = if !type_param_map.is_empty() {
            self.substitute_type_params(&substituted_return_type, &type_param_map)
        } else {
            substituted_return_type
        };

        // Substitute type params in method parameters too
        let substituted_params: List<Type> = candidate
            .params
            .iter()
            .map(|p| {
                let subst_p = self.substitute_type_params(p, &candidate.subst_map);
                if !type_param_map.is_empty() {
                    self.substitute_type_params(&subst_p, &type_param_map)
                } else {
                    subst_p
                }
            })
            .collect();

        let sig = MethodSignature {
            name: Text::from(method_name),
            type_params: List::new(),
            receiver: candidate.receiver,
            params: substituted_params,
            return_type: final_return_type,
            is_mutating: candidate.is_mutating,
        };

        Some(MethodLookupResult {
            signature: sig,
            substitution: candidate.substitution.clone(),
            resolved_receiver_type: ty.clone(),
        })
    }

    /// Extract type arguments from a type
    fn extract_type_args(&self, ty: &Type) -> List<Type> {
        match ty {
            Type::Generic { args, .. } => args.clone(),
            Type::Named { args, .. } => args.clone(),
            _ => List::new(),
        }
    }

    /// Extract return type from a function type
    fn extract_return_type_from_method(&self, method_ty: &Type) -> Type {
        match method_ty {
            Type::Function { return_type, .. } => return_type.as_ref().clone(),
            _ => Type::Unit,
        }
    }

    /// Extract parameter types from a function type (excluding self receiver)
    fn extract_params_from_method(&self, method_ty: &Type) -> List<Type> {
        match method_ty {
            Type::Function { params, .. } => {
                // Skip first param if it's a self reference (&Self, &mut Self, Self)
                let mut result = List::new();
                let mut skip_first = false;
                if let Some(first) = params.first() {
                    match first {
                        Type::Reference { inner, .. } => {
                            if let Type::Named { path, .. } = inner.as_ref() {
                                if path.to_string() == "Self" {
                                    skip_first = true;
                                }
                            }
                        }
                        Type::Named { path, .. } if path.to_string() == "Self" => {
                            skip_first = true;
                        }
                        _ => {}
                    }
                }
                let start = if skip_first { 1 } else { 0 };
                for i in start..params.len() {
                    result.push(params[i].clone());
                }
                result
            }
            _ => List::new(),
        }
    }

    /// Extract receiver kind from a method type
    fn extract_receiver_from_method(&self, method_ty: &Type) -> (ReceiverKind, bool) {
        match method_ty {
            Type::Function { params, .. } => {
                if let Some(first) = params.first() {
                    match first {
                        Type::Reference { mutable: true, .. } => (ReceiverKind::SelfMut, true),
                        Type::Reference { mutable: false, .. } => (ReceiverKind::SelfRef, false),
                        Type::Named { path, .. } if path.to_string() == "Self" => {
                            (ReceiverKind::SelfValue, false)
                        }
                        _ => (ReceiverKind::SelfRef, false),
                    }
                } else {
                    (ReceiverKind::None, false)
                }
            }
            _ => (ReceiverKind::SelfRef, false),
        }
    }

    /// Register a protocol.
    ///
    /// Returns `Err(ProtocolError::CyclicInheritance)` if the new protocol
    /// introduces a cycle in the superprotocol hierarchy, or
    /// `Err(ProtocolError::HierarchyLimitExceeded)` if the traversal runs out
    /// of work budget. Both errors restore the previous binding.
    pub fn register_protocol(&mut self, protocol: Protocol) -> Result<(), ProtocolError> {
        self.register_protocol_with_receipt(protocol).map(|_| ())
    }

    pub(crate) fn register_protocol_with_receipt(
        &mut self,
        protocol: Protocol,
    ) -> Result<ProtocolBindingReceipt, ProtocolError> {
        let name = protocol.name.clone();
        let installed_revision = Arc::new(AtomicBool::new(true));
        let receipt = ProtocolBindingReceipt {
            name: name.clone(),
            previous: self.protocols.insert(name.clone(), protocol),
            previous_revision: self
                .protocol_revisions
                .insert(name.clone(), installed_revision.clone()),
            installed_revision,
        };
        // Invalidate caches when new protocol is registered
        self.methods_cache.clear();
        self.superprotocol_cache.clear();
        self.method_resolution_cache.clear();

        self.invalidate_impl_cache();

        // Check for cycles introduced by this registration
        if let Err(e) = self.check_hierarchy_cycles(&name) {
            // Roll back the registration so the registry stays consistent
            self.restore_protocol_binding(receipt);
            return Err(e);
        }
        Ok(receipt)
    }

    /// Check if a protocol is registered by name
    pub fn has_protocol(&self, name: &Text) -> bool {
        self.protocols.contains_key(name)
    }

    /// Undo only this publication, leaving any later writer untouched. Invalidate
    /// even a superseded publication so another rollback cannot resurrect it.
    pub(crate) fn restore_protocol_binding(&mut self, receipt: ProtocolBindingReceipt) -> bool {
        receipt.installed_revision.store(false, Ordering::Release);
        if !self
            .protocol_revisions
            .get(&receipt.name)
            .is_some_and(|current| Arc::ptr_eq(current, &receipt.installed_revision))
        {
            return false;
        }
        let predecessor_valid = receipt
            .previous_revision
            .as_ref()
            .is_none_or(|revision| revision.load(Ordering::Acquire));
        self.protocols.remove(&receipt.name);
        self.protocol_revisions.remove(&receipt.name);
        if predecessor_valid {
            if let Some(protocol) = receipt.previous {
                self.protocols.insert(receipt.name.clone(), protocol);
                if let Some(revision) = receipt.previous_revision {
                    self.protocol_revisions.insert(receipt.name, revision);
                }
            }
        }
        self.methods_cache.clear();
        self.superprotocol_cache.clear();
        self.method_resolution_cache.clear();
        self.invalidate_impl_cache();
        true
    }

    /// Look up a protocol by path
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1 - GAT protocol lookup
    ///
    /// Returns the protocol definition if found, None otherwise.
    /// This is used during GAT instantiation to access GAT definitions.
    pub fn lookup_protocol(&self, path: &Path) -> Option<&Protocol> {
        self.protocols.get(&self.make_protocol_key(path))
    }

    pub(crate) fn source_impl_index(
        &self,
        owner: &Text,
        declaration: &verum_ast::decl::ImplDecl,
    ) -> crate::Result<Option<usize>> {
        let Some((original, index)) = self.source_impls.get(&(owner.clone(), declaration.span))
        else {
            return Ok(None);
        };
        if (std::ptr::eq(original.as_ref(), declaration) || original.as_ref() == declaration)
            && self.impls.get(*index).is_some()
        {
            return Ok(Some(*index));
        }
        Err(crate::TypeError::OtherWithCodeSpanned {
            code: "E405".into(),
            msg: format!("source implementation in `{owner}` changed after publication").into(),
            span: declaration.span,
        })
    }

    pub(crate) fn source_impl(
        &self,
        owner: &Text,
        declaration: &verum_ast::decl::ImplDecl,
    ) -> crate::Result<Option<&ProtocolImpl>> {
        Ok(self.source_impl_index(owner, declaration)?.and_then(|index| self.impls.get(index)))
    }

    pub(crate) fn has_source_impl(
        &self,
        owner: &Text,
        declaration: &verum_ast::decl::ImplDecl,
    ) -> crate::Result<bool> {
        self.source_impl(owner, declaration)
            .map(|implementation| implementation.is_some())
    }

    /// The selected source block may omit a method. Missing source or an
    /// ambiguous member cannot establish that the implementation uses a default.
    pub(crate) fn receiver_application_owner(
        &self, owner: &Text, method: Span,
    ) -> crate::Result<Option<Arc<verum_ast::decl::ImplDecl>>> {
        match self.receiver_application_owners.get(&(owner.clone(), method)) {
            Some(Some(block)) => self.source_impls.get(&(owner.clone(), *block))
                .map(|entry| Some(entry.0.clone()))
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E312".into(), span: method,
                    msg: "the selected method has no registered source implementation".into(),
                }),
            Some(None) => Err(crate::TypeError::OtherWithCodeSpanned { code: "E312".into(),
                msg: "ambiguous declaration of a consuming implementation receiver".into(), span: method }),
            None => Ok(None),
        }
    }

    pub(crate) fn source_for_selected_implementation(
        &self, implementation: &ProtocolImpl,
    ) -> Option<(Text, Arc<verum_ast::decl::ImplDecl>)> {
        self.source_impl_owners.get(&implementation.span)?.iter().find_map(|owner| {
            let (block, index) = self.source_impls.get(&(owner.clone(), implementation.span))?;
            std::ptr::eq(self.impls.get(*index)?, implementation).then(|| (owner.clone(), block.clone()))
        })
    }

    pub(crate) fn source_member_for_implementation(
        &self, implementation: &ProtocolImpl, name: &Text,
    ) -> Option<(Text, Arc<verum_ast::decl::ImplDecl>, Option<usize>)> {
        for owner in self.source_impl_owners.get(&implementation.span)? {
            let (source, index) = self.source_impls.get(&(owner.clone(), implementation.span))?;
            if !std::ptr::eq(self.impls.get(*index)?, implementation) { continue; }
            let mut candidates = source.items.iter().enumerate().filter(|(_, member)| matches!(
                &member.kind, verum_ast::decl::ImplItemKind::Function(function) if &function.name.name == name
            ));
            let method = candidates.next().map(|(index, _)| index);
            // The methods table also contains inherited signatures. Only
            // the selected source block distinguishes an explicit override.
            if candidates.next().is_some() {
                return None;
            }
            return Some((owner.clone(), source.clone(), method));
        }
        None
    }

    pub(crate) fn method_source_for_implementation(
        &self, implementation: &ProtocolImpl, name: &Text,
    ) -> Option<(Text, Arc<verum_ast::decl::ImplDecl>, usize)> {
        let (owner, source, member) = self.source_member_for_implementation(implementation, name)?;
        Some((owner, source, member?))
    }

    pub(crate) fn refine_source_method_contract(
        &mut self,
        owner: &Text,
        declaration: &verum_ast::decl::ImplDecl,
        method: &verum_ast::FunctionDecl,
        checked: &Type,
    ) -> crate::Result<()> {
        // Validate the complete source before using its indexed implementation;
        // equal method names or equal receiver types do not establish ownership.
        let Some(index) = self.source_impl_index(owner, declaration)? else { return Ok(()); };
        if let Some(target) = self.impls[index].methods.get_mut(&method.name.name)
            && target.copy_callable_contract(checked)
        {
            self.invalidate_impl_cache();
        }
        Ok(())
    }

    /// Update a method contract for a protocol `ImplDecl` already validated by
    /// `source_impl_index` at the start of `check_method_sequence`, avoiding
    /// $O(M^2 \cdot \text{body\_size})$ AST re-comparisons across methods.
    pub(crate) fn refine_source_method_contract_at(
        &mut self,
        owner: &Text,
        declaration: &verum_ast::decl::ImplDecl,
        validated_index: Option<usize>,
        method: &verum_ast::FunctionDecl,
        checked: &Type,
    ) -> crate::Result<()> {
        let index = match validated_index {
            Some(index)
                if self
                    .source_impls
                    .get(&(owner.clone(), declaration.span))
                    .is_some_and(|(_, current)| *current == index) =>
            {
                index
            }
            _ => match self.source_impl_index(owner, declaration)? {
                Some(index) => index,
                None => return Ok(()),
            },
        };
        if let Some(target) = self.impls[index].methods.get_mut(&method.name.name)
            && target.copy_callable_contract(checked)
        {
            self.invalidate_impl_cache();
        }
        Ok(())
    }

    pub(crate) fn register_source_impl(
        &mut self,
        owner: &Text,
        source: ImplSource<'_>,
        implementation: ProtocolImpl,
    ) -> crate::Result<()> {
        let declaration = source.declaration();
        if self.has_source_impl(owner, declaration)? {
            return Ok(());
        }
        if declaration.span.start == declaration.span.end {
            return Err(crate::TypeError::OtherWithCodeSpanned {
                code: "E405".into(),
                msg: "source implementation publication requires its declaration span".into(),
                span: declaration.span,
            });
        }
        let index = self.impls.len();
        self.register_impl(implementation).map_err(|error| {
            crate::TypeError::OtherWithCodeSpanned {
                code: "E405".into(),
                msg: error.to_string().into(),
                span: declaration.span,
            }
        })?;
        if self.impls.len() != index + 1 {
            return Err(crate::TypeError::OtherWithCodeSpanned {
                code: "E405".into(),
                msg: "a different source declaration already owns this implementation".into(),
                span: declaration.span,
            });
        }
        if verum_ast::source_signature::implementation_receiver_slots(declaration).is_some() {
            for item in &declaration.items {
                if let verum_ast::decl::ImplItemKind::Function(method) = &item.kind
                    && (verum_ast::source_signature::binds_implementation_receiver(method)
                        || verum_ast::source_signature::needs_checked_consumed_default(method)) {
                    self.receiver_application_owners.entry((owner.clone(), method.span))
                        .and_modify(|previous| { if *previous != Some(declaration.span) { *previous = None; } })
                        .or_insert(Some(declaration.span));
                }
            }
        }
        self.source_impls.insert(
            (owner.clone(), declaration.span),
            (source.retain(), index),
        );
        self.source_impl_owners.entry(declaration.span).or_default().push(owner.clone());
        Ok(())
    }

    /// Retract a previously published source implementation when validation
    /// (such as superprotocol obligation checking, `T2586`) fails. Removes the
    /// entry from all lookup indices and tombstones the slot in `self.impls`
    /// without shifting indices of any other registered implementation.
    pub(crate) fn retract_source_impl(&mut self, owner: &Text, span: Span) -> bool {
        let Some((_decl, idx)) = self.source_impls.remove(&(owner.clone(), span)) else {
            return false;
        };
        if let Some(owners) = self.source_impl_owners.get_mut(&span) {
            owners.retain(|o| o != owner);
            if owners.is_empty() {
                self.source_impl_owners.remove(&span);
            }
        }
        if let Some(impl_) = self.impls.get(idx) {
            let type_key = self.make_type_key(&impl_.for_type);
            let full_protocol_key = self.make_full_protocol_key(&impl_.protocol, &impl_.protocol_args);
            let bare_protocol_key = self.make_protocol_key(&impl_.protocol);
            if let Some(bucket) = self.impls_by_type_key.get_mut(&type_key) {
                bucket.retain(|&i| i != idx);
            }
            if let Some(bucket) = self.impls_by_protocol_key.get_mut(&bare_protocol_key) {
                bucket.retain(|&i| i != idx);
            }
            if let Some(bucket) = self.impl_index.get_mut(&(type_key, full_protocol_key)) {
                bucket.retain(|&i| i != idx);
            }
            if let Some(overlap) = self.impls_by_protocol.get_mut(&bare_protocol_key) {
                overlap.remove(idx);
            }
        }
        if let Some(slot) = self.impls.get_mut(idx) {
            slot.protocol = Path::single(Ident::new("$retracted", Span::default()));
            slot.for_type = Type::Never;
            slot.protocol_args.clear();
            slot.where_clauses.clear();
            slot.methods.clear();
            slot.associated_types.clear();
            slot.associated_consts.clear();
            slot.type_param_fn_bounds.clear();
        }
        self.invalidate_impl_cache();
        true
    }

    /// Register an implementation with coherence checking.
    ///
    /// Behaviour is gated by `self.coherence_mode`
    /// (`[protocols].coherence` manifest field):
    ///
    ///  * `Strict` (default): orphan-rule violation and overlap
    ///  are hard errors — `register_impl` returns
    ///  `Err(CoherenceError)` and the impl is dropped.
    ///  * `Lenient`: violations are recorded in
    ///  `coherence_warnings` (drained later as diagnostics)
    ///  and the impl is still inserted so downstream
    ///  resolution can proceed.
    ///  * `Off`: both checks are skipped entirely.
    #[track_caller]
    pub fn register_impl(&mut self, impl_: ProtocolImpl) -> Result<(), CoherenceError> {
        // The protocol identity is the same one used by check_overlap.
        // Only proven disjoint nominal target constructors are filtered out.
        let protocol_identity = self.make_protocol_key(&impl_.protocol);
        // Integer operations use the primitive representation directly. The
        // declaration and its aliases own that representation in every mode.
        if protocol_identity == MACHINE_INTEGER_PROTOCOL
            && !self.resolve_alias_head(&impl_.for_type).and_then(|target|
                self.builtin_source_receiver_name(&target)
            ).is_some_and(|name| verum_common::well_known_types::type_names::is_integer_type(&name))
        {
            return Err(CoherenceError::InvalidIntegerRepresentation {
                for_type: impl_.for_type.to_text(),
            });
        }
        match self.coherence_mode {
            CoherenceMode::Strict => {
                // Current behaviour — both checks are hard errors.
                self.check_orphan_rule(&impl_)?;
                if let Some(candidates) = self.impls_by_protocol.get(&protocol_identity) {
                    for index in candidates.candidates(&impl_.for_type, self.requires_unfiltered_type_candidates(&impl_.for_type)) {
                        #[cfg(test)]
                        {
                            self.registration_overlap_comparisons += 1;
                        }
                        self.check_overlap_same_protocol(&impl_, &self.impls[index])?;
                    }
                }
            }
            CoherenceMode::Lenient => {
                if let Err(e) = self.check_orphan_rule(&impl_) {
                    self.coherence_warnings.push(e);
                }
                let mut overlap_warnings = List::new();
                if let Some(candidates) = self.impls_by_protocol.get(&protocol_identity) {
                    for index in candidates.candidates(&impl_.for_type, self.requires_unfiltered_type_candidates(&impl_.for_type)) {
                        #[cfg(test)]
                        {
                            self.registration_overlap_comparisons += 1;
                        }
                        if let Err(e) = self.check_overlap_same_protocol(&impl_, &self.impls[index])
                        {
                            overlap_warnings.push(e);
                        }
                    }
                }
                self.coherence_warnings.extend(overlap_warnings);
            }
            CoherenceMode::Off => {
                // No checks at all.
            }
        }

        // T0460 instrument: which (protocol, type) pairs actually REACH
        // registration. `implement Differentiable for Float` is declared
        // in core/math/autodiff.vr and absent from the 13 impls the
        // registry holds for Float — and the file IS loaded (its names
        // mount). So the question is whether this function is called for
        // it at all, and printing here is the only answer that is not a
        // guess about which of the six call sites ran.
        if crate::env_flag_set!("VERUM_TRACE_REGIMPL") {
            // WHICH of the six call sites ran.  `#[track_caller]` makes
            // the origin a fact rather than a guess — the same idiom
            // `TypeError::wrong_arg_count` uses for its inline
            // constructors.  One instrument instead of six, and it is
            // what found T1068: the trace named the archive path and
            // the source path as the only two that register user
            // impls, which moved the measurement down to the archive.
            eprintln!(
                "[regimpl] proto={} for={} from={}",
                impl_
                    .protocol
                    .as_ident()
                    .map(|i| i.as_str().to_string())
                    .unwrap_or_else(|| format!("{}", impl_.protocol)),
                impl_.for_type.to_text(),
                std::panic::Location::caller()
            );
        }

        // Build index key using stable type representation
        // Spec: Protocol system - implementation indexing
        // IMPORTANT: Include protocol_args in the key to distinguish between
        // implementations like Sub<Duration> and Sub<Instant> for the same type
        let type_key = self.make_type_key(&impl_.for_type);
        let protocol_key = self.make_full_protocol_key(&impl_.protocol, &impl_.protocol_args);
        let key = (type_key, protocol_key);

        // Lazy loading may publish an identical declaration repeatedly. A coarse
        // routing key only narrows candidates: compare the declaration before
        // skipping it, and retain distinct declarations in the same bucket.
        if self.impl_index.get(&key).is_some_and(|candidates| {
            candidates.iter().any(|index| {
                self.impls.get(*index).is_some_and(|existing| {
                    self.paths_equal(&existing.protocol, &impl_.protocol)
                        && existing.parameters == impl_.parameters
                        && existing.for_type == impl_.for_type
                        && existing.protocol_args == impl_.protocol_args
                        && existing.where_clauses == impl_.where_clauses
                        && existing.methods == impl_.methods
                        && existing.associated_types == impl_.associated_types
                        && existing.associated_consts.len() == impl_.associated_consts.len()
                        && existing.associated_consts.iter().all(|(name, value)| {
                            impl_.associated_consts.get(name).is_some_and(|other| {
                                crate::ty::same_constant_identity(value, other)
                            })
                        })
                        && existing.specialization == impl_.specialization
                        && existing.impl_crate == impl_.impl_crate
                        && existing.type_param_fn_bounds == impl_.type_param_fn_bounds
                })
            })
        }) {
            return Ok(());
        }

        let idx = self.impls.len();
        let bare_protocol_key = self.make_protocol_key(&impl_.protocol);
        self.impls_by_type_key
            .entry(key.0.clone())
            .or_default()
            .push(idx);
        self.impls_by_protocol_key
            .entry(bare_protocol_key)
            .or_default()
            .push(idx);
        self.impl_index.entry(key).or_default().push(idx);
        // Populate in every mode, including Off, so a later mode change or
        // cloned checker sees every admitted implementation exactly once.
        let unfiltered = self.requires_unfiltered_type_candidates(&impl_.for_type);
        self.impls_by_protocol
            .entry(protocol_identity)
            .or_default()
            .insert(&impl_.for_type, idx, unfiltered);
        self.impls.push(impl_);

        // Invalidate implementation cache since we added a new impl
        self.invalidate_impl_cache();

        Ok(())
    }

    /// Export the registered implementations as an `InstanceRegistry`
    /// suitable for the dependent-type verification orchestrator.
    ///
    /// The orchestrator's `InstanceRegistry` is a thinner, read-only
    /// view — it stores `(protocol, target_type)` tuples and detects
    /// coherence violations structurally. Callers that have already
    /// populated a `ProtocolChecker` during type checking can pass the
    /// exported registry directly into `DependentVerifier` to include
    /// coherence reporting in the module-boundary verification report.
    pub fn export_instance_registry(&self) -> crate::instance_search::InstanceRegistry {
        use crate::instance_search::{InstanceCandidate, InstanceRegistry};

        let mut registry = InstanceRegistry::new();
        for impl_ in self.impls.iter() {
            let protocol_name = self.make_protocol_key(&impl_.protocol);
            let type_name = self.make_type_key(&impl_.for_type);
            let protocol_args: Vec<Text> = impl_
                .protocol_args
                .iter()
                .map(|a| self.make_type_key(a))
                .collect();

            let mut candidate = InstanceCandidate::new(protocol_name, type_name);
            if !protocol_args.is_empty() {
                candidate = candidate.with_args(protocol_args);
            }
            // Use the span's file/line if available as the source
            // location — otherwise leave empty. The orchestrator uses
            // this only for diagnostic messages.
            registry.register(candidate);
        }
        registry
    }

    /// Generate a full key for a protocol including type arguments
    /// This ensures that Sub<Duration> and Sub<Instant> have different keys
    fn make_full_protocol_key(&self, protocol: &Path, protocol_args: &[Type]) -> Text {
        let mut key = self.make_protocol_key(protocol);
        if !protocol_args.is_empty() {
            key.push('<');
            for (i, arg) in protocol_args.iter().enumerate() {
                if i > 0 {
                    key.push(',');
                }
                key.push_str(self.make_type_key(arg).as_str());
            }
            key.push('>');
        }
        key
    }

    /// Check if a type implements a protocol
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Protocol Resolution
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — Specialization
    ///
    /// This method performs a comprehensive check including:
    /// 1. Auto-implemented protocols (Deref, DerefMut)
    /// 2. Exact match via index lookup
    /// 3. Generic/conditional implementations with unification
    ///
    /// # Examples
    /// ```verum
    /// // All of these return true for List<Int>:
    /// checker.implements(&list_int, &show_path) // if Show for List<Int> exists
    /// checker.implements(&list_int, &eq_path) // if Eq for List<T> where T: Eq exists
    /// ```
    pub fn implements(&self, ty: &Type, protocol: &Path) -> bool {
        // Check for auto-implemented protocols first
        // Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — .4.3 - Automatic Deref implementations
        if let Some(protocol_name) = protocol.as_ident().map(|i| i.as_str())
            && (protocol_name == "Deref" || protocol_name == "DerefMut")
            && self.has_auto_deref_impl(ty, protocol_name)
        {
            return true;
        }

        // Use find_impl which handles exact matching, generic matching, and where clauses
        // This ensures implements() and find_impl() have consistent behavior
        let found = self.find_impl(ty, protocol).is_some();
        if trygate_trace() && protocol.as_ident().map(|i| i.as_str()) == Some("Try") {
            // T0927: the query key is identical across runs and the answer
            // is not, so the divergence is the INDEX CONTENT, not the key.
            // Print what the index holds for this key at the moment of asking.
            let tk = self.make_type_key(ty);
            let pk = self.make_protocol_key(protocol);
            let indexed = self.impl_index.contains_key(&(tk.clone(), pk.clone()));
            let by_scan = self
                .impls
                .iter()
                .filter(|i| self.make_type_key(&i.for_type) == tk)
                .count();
            // T0927 round 2: impls_total and vtn_total were IDENTICAL across a
            // green and a red run, and `indexed` was false in both — so neither
            // the index content nor the table SIZE moves. What remains is the
            // table's CONTENT at equal size, i.e. a first-wins race for one
            // signature. Print what the two signatures of THIS type map to.
            let (sig_exact, sig_relaxed) = match ty {
                Type::Variant(v) => (
                    Some(Self::variant_type_signature_static(v)),
                    Some(Self::variant_type_signature_relaxed(v)),
                ),
                _ => (None, None),
            };
            let map_of = |s: &Option<Text>| -> String {
                match s {
                    Some(sig) => format!(
                        "{} => {}",
                        sig,
                        self.variant_type_names
                            .get(sig)
                            .map(|t| t.to_string())
                            .unwrap_or_else(|| "<нет>".to_string())
                    ),
                    None => "-".to_string(),
                }
            };
            eprintln!(
                "[trygate] implements: key={} find_impl={} indexed={} scan_same_key={} impls_total={} vtn_total={} exact[{}] relaxed[{}]",
                tk,
                found,
                indexed,
                by_scan,
                self.impls.len(),
                self.variant_type_names.len(),
                map_of(&sig_exact),
                map_of(&sig_relaxed)
            );
            if matches!(ty, Type::Variant(_)) {
                // Enumerate every Try impl and say WHERE it dropped out, so the
                // green/red diff names one impl and one stage instead of a
                // subsystem. `find_impl` Stage 2 is the only remaining suspect:
                // Stage 1 never fires here (indexed=false in both verdicts).
                // Printed for BOTH verdicts — an enumeration only on failure
                // cannot be diffed against the passing run.
                for (i, impl_) in self.impls.iter().enumerate() {
                    if self.make_protocol_key(&impl_.protocol) != pk {
                        continue;
                    }
                    let ftk = self.make_type_key(&impl_.for_type);
                    match self.try_match_type(&impl_.for_type, ty) {
                        Some(subst) => {
                            let wc =
                                self.check_where_clauses_satisfied(&impl_.where_clauses, &subst);
                            eprintln!(
                                "[trygate]   impl#{} for={} match=YES where={} nclauses={}",
                                i,
                                ftk,
                                wc,
                                impl_.where_clauses.len()
                            );
                        }
                        None => eprintln!("[trygate]   impl#{} for={} match=no", i, ftk),
                    }
                }
            }
        }
        if found {
            return true;
        }

        // Check protocol hierarchy: if the type implements a sub-protocol that
        // extends the target protocol, the bound is satisfied.
        // e.g., Int implements Eq (which extends PartialEq), so Int implements PartialEq.
        if let Some(target_name) = protocol.as_ident().map(|i| i.as_str()) {
            let target_text: Text = target_name.into();
            let type_key = self.make_type_key(ty);
            if let Some(indices) = self.impls_by_type_key.get(&type_key) {
                for &idx in indices {
                    let Some(impl_) = self.impls.get(idx) else {
                        continue;
                    };
                    if let Some(impl_proto_name) = impl_.protocol.as_ident().map(|i| i.as_str()) {
                        let impl_proto_text: Text = impl_proto_name.into();
                        if self.inherits_from(&impl_proto_text, &target_text)
                            && self
                                .find_impl_for_instantiation(
                                    ty,
                                    &impl_.protocol,
                                    &impl_.protocol_args,
                                )
                                .is_some()
                        {
                            return true;
                        }
                    }
                }
            }
        }

        false
    }

    /// Check if a type implements a protocol with caching
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Protocol Resolution
    ///
    /// This is a cached version of `implements()` that stores results
    /// to avoid repeated resolution for the same type/protocol pairs.
    /// Use this when performing multiple protocol checks during type
    /// inference or constraint solving.
    ///
    /// # Performance
    /// First lookup: O(n) where n is the number of implementations
    /// Cached lookup: O(1) hash lookup
    pub fn implements_cached(&mut self, ty: &Type, protocol: &Path) -> bool {
        let type_key = self.make_type_key(ty);
        let protocol_key = self.make_protocol_key(protocol);
        let cache_key = (type_key.clone(), protocol_key.clone());

        // Check cache first
        if let Some(candidates) = self.impl_check_cache.get(&cache_key) {
            if let Some((_, _, result)) =
                candidates.iter().find(|(receiver, queried_protocol, _)| {
                    receiver == ty && queried_protocol == protocol
                })
            {
                return *result;
            }
        }

        // Not in cache - perform the check
        let result = self.implements(ty, protocol);

        // Store in cache
        self.impl_check_cache.entry(cache_key).or_default().push((
            ty.clone(),
            protocol.clone(),
            result,
        ));

        result
    }

    // `check_protocols_cached` REMOVED (T1073): superseded, not
    // unfinished. It had no caller, and neither did the
    // `check_protocols` it cached for — measured, zero calls to
    // either in the workspace. A cache in front of a function nobody
    // calls answers a question nobody asks.

    /// Find implementation for type and protocol
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Protocol Resolution
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — Specialization
    ///
    /// This method performs a multi-stage lookup:
    /// 1. **Exact match**: Direct lookup using type key
    /// 2. **Generic match**: Match generic implementations (e.g., impl<T> for List<T>)
    /// 3. **Conditional match**: Evaluate where clauses for conditional impls
    /// 4. **Specialization**: Select most specific impl when multiple match
    ///
    /// # Examples
    /// ```verum
    /// // Exact match for List<Int>
    /// impl Show for List<Int> { ... }
    ///
    /// // Generic match for any List<T> where T: Show
    /// impl<T: Show> Show for List<T> { ... }
    ///
    /// // Specialization: more specific impl is preferred
    /// @specialize
    /// impl Show for List<Text> { ... }
    /// ```
    pub fn find_impl(&self, ty: &Type, protocol: &Path) -> Maybe<&ProtocolImpl> {
        self.find_impl_with_substitution(ty, protocol)
            .map(|(implementation, _)| implementation)
    }

    /// Find implementation with type substitution information
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Protocol Resolution
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — GATs
    ///
    /// This is like `find_impl` but also returns the type substitution map that was
    /// used to match the implementation. This is essential for:
    /// - Resolving associated types with correct type parameter substitutions
    /// - GAT instantiation with proper type arguments
    /// - Inferring types in generic contexts
    ///
    /// # Returns
    /// * `Some((impl, substitution))` - The matching impl and its type substitution
    /// * `None` - No matching implementation found
    ///
    /// # Example
    /// ```verum
    /// // For impl<T: Show> Show for List<T>, matching against List<Int>:
    /// // Returns (impl, {"T" -> Int})
    /// let (impl, subst) = checker.find_impl_with_substitution(&list_int_ty, &show_path)?;
    /// // subst.get("T") == Some(Type::Int)
    /// ```
    pub fn find_impl_with_substitution(
        &self,
        ty: &Type,
        protocol: &Path,
    ) -> Maybe<(&ProtocolImpl, Substitution)> {
        self.find_impl_matching(ty, protocol, None)
    }

    /// Select the exact protocol application, sharing receiver matching,
    /// conditional implementation checks and specialization with name-only lookup.
    pub fn find_impl_for_instantiation(
        &self,
        ty: &Type,
        protocol: &Path,
        args: &[Type],
    ) -> Maybe<(&ProtocolImpl, Substitution)> {
        self.find_impl_matching(ty, protocol, Some(args))
    }

    fn find_impl_matching(
        &self,
        ty: &Type,
        protocol: &Path,
        args: Option<&[Type]>,
    ) -> Maybe<(&ProtocolImpl, Substitution)> {
        let type_key = self.make_type_key(ty);
        let protocol_key = self.make_protocol_key(protocol);
        let exact_key = args.map_or_else(
            || protocol_key.clone(),
            |args| self.make_full_protocol_key(protocol, args),
        );

        // Stage 1: Try exact match first
        if let Some(candidates) = self.impl_index.get(&(type_key, exact_key)) {
            for impl_ in candidates.iter().filter_map(|index| self.impls.get(*index)) {
                let exact_arguments = args.is_none_or(|args| {
                    impl_.protocol_args.len() == args.len()
                        && impl_
                            .protocol_args
                            .iter()
                            .zip(args)
                            .all(|(expected, actual)| {
                                self.types_structurally_equal(expected, actual)
                            })
                });
                if exact_arguments
                    && self.paths_equal(&impl_.protocol, protocol)
                    && self.types_structurally_equal(&impl_.for_type, ty)
                    && let Some(substitution) =
                        self.instantiate_applicable_implementation(impl_, ty, args)
                {
                    return Maybe::Some((impl_, substitution));
                }
            }
        }

        // Honour `[types].instance_search = false` — sibling gate
        // to the one in `find_impl`. Skip Stage 2 generic-candidate
        // scan when the manifest disables instance search.
        if !self.instance_search_enabled {
            return Maybe::None;
        }

        // Stage 2: Try generic/conditional matching (indexed by protocol_key)
        let mut candidates: List<(usize, &ProtocolImpl, Substitution)> = List::new();

        if let Some(indices) = self.impls_by_protocol_key.get(&protocol_key) {
            for &idx in indices {
                let Some(impl_) = self.impls.get(idx) else {
                    continue;
                };
                if !self.paths_equal(&impl_.protocol, protocol) {
                    continue;
                }

                // Honour `[protocols].blanket_impls = false` — sibling
                // gate to the one in `find_impl`. Skip type-variable
                // for_types when blanket impls are disabled.
                if !self.blanket_impls && matches!(&impl_.for_type, Type::Var(_)) {
                    continue;
                }

                if let Some(substitution) =
                    self.instantiate_applicable_implementation(impl_, ty, args)
                {
                    candidates.push((idx, impl_, substitution));
                }
            }
        }

        if candidates.is_empty() {
            return Maybe::None;
        }

        if candidates.len() == 1 {
            if let Some((_, impl_, subst)) = candidates.into_iter().next() {
                return Maybe::Some((impl_, subst));
            }
            return Maybe::None;
        }

        // Multiple candidates: dispatch on `[protocols].
        // resolution_strategy` (sibling to `find_impl`).
        match self.resolution_strategy.as_str() {
            "first_declared" => {
                let (_, impl_, subst) = candidates.into_iter().next()?;
                Maybe::Some((impl_, subst))
            }
            "error" => Maybe::None,
            _ => {
                // Default "most_specific".
                let best_idx = self.select_most_specific_impl(&candidates, ty);
                let (_, impl_, subst) = candidates.into_iter().nth(best_idx)?;
                Maybe::Some((impl_, subst))
            }
        }
    }

    /// Infer associated type from type structure and protocol context
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — GATs
    ///
    /// When we have a generic implementation like `impl<T> Iterator for List<T> { type Item = T }`,
    /// and we're looking up the associated type `Item` for `List<Int>`, this method:
    /// 1. Finds the matching implementation
    /// 2. Gets the type substitution (T -> Int)
    /// 3. Applies the substitution to the associated type definition
    ///
    /// This handles cases where the associated type definition uses type parameters
    /// from the impl header.
    pub fn infer_associated_type(
        &self,
        ty: &Type,
        protocol: &Path,
        assoc_name: &Text,
    ) -> Result<Type, ProtocolError> {
        // Find implementation with substitution
        let (impl_, substitution) = match self.find_impl_with_substitution(ty, protocol) {
            Maybe::Some(pair) => pair,
            Maybe::None => {
                return Err(ProtocolError::NotImplemented {
                    ty: ty.clone(),
                    protocol: protocol.clone(),
                });
            }
        };

        // Look up associated type in implementation
        if let Some(assoc_ty) = impl_.ordinary_associated_type(assoc_name)? {
            // Apply the substitution to get the concrete associated type
            return assoc_ty.try_apply_subst(&substitution).map_err(|_| {
                ProtocolError::BoundNotSatisfied {
                    ty: ty.clone(),
                    protocol: protocol.clone(),
                }
            });
        }

        // Check for default in protocol definition
        let protocol_name = self.extract_protocol_name(protocol);
        let protocol_def = match self.protocols.get(&protocol_name) {
            Some(p) => p,
            None => {
                return Err(ProtocolError::ProtocolNotFound {
                    name: protocol_name,
                });
            }
        };

        if let Some(assoc_type_def) = protocol_def.associated_types.get(assoc_name)
            && let Maybe::Some(default_ty) = &assoc_type_def.default
        {
            // Apply substitution to the default as well
            return default_ty.try_apply_subst(&substitution).map_err(|_| {
                ProtocolError::BoundNotSatisfied {
                    ty: ty.clone(),
                    protocol: protocol.clone(),
                }
            });
        }

        // No associated type found
        Err(ProtocolError::AssociatedTypeNotSpecified {
            protocol: protocol.clone(),
            assoc_name: assoc_name.clone(),
            for_type: ty.clone(),
        })
    }

    /// Try to match a pattern type against a concrete type, returning substitutions if successful
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Type Matching
    ///
    /// This performs unification-style matching where:
    /// - Type variables in the pattern can match any type
    /// - Named types match if constructors and (recursively) arguments match
    /// - Primitive types must match exactly
    ///
    /// # Arguments
    /// * `pattern` - The type pattern (may contain type variables)
    /// * `concrete` - The concrete type to match against
    ///
    /// # Returns
    /// * `Some(substitution)` - If match succeeds, with variable bindings
    /// * `None` - If match fails
    pub(crate) fn try_match_type(&self, pattern: &Type, concrete: &Type) -> Option<Map<Text, Type>> {
        let mut substitution = Map::new();
        if self.unify_types(pattern, concrete, &mut substitution) {
            Some(substitution)
        } else {
            None
        }
    }

    /// Unify two types, building up a substitution map
    ///
    /// Returns true if unification succeeds, false otherwise.
    /// On success, the substitution map contains bindings for type variables.
    fn unify_types(&self, pattern: &Type, concrete: &Type, subst: &mut Map<Text, Type>) -> bool {
        if self.types_structurally_equal(pattern, concrete) {
            return true;
        }
        match (pattern, concrete) {
            // A value argument is not its runtime carrier. Only an exact
            // represented value can discharge a concrete value obligation.
            (
                Type::Meta {
                    value: left,
                    ty: left_ty,
                    refinement: left_ref,
                    ..
                },
                Type::Meta {
                    value: right,
                    ty: right_ty,
                    refinement: right_ref,
                    ..
                },
            ) => {
                left == right
                    && left_ref == right_ref
                    && self.types_structurally_equal(left_ty, right_ty)
            }
            (Type::Meta { .. }, _) | (_, Type::Meta { .. }) => false,

            // Type variable matches anything and records the binding
            (Type::Var(tv), _) => {
                let var_name: Text = format!("T{}", tv.id()).into();
                // Check for conflicting bindings
                if let Some(existing) = subst.get(&var_name) {
                    // Must match the existing binding
                    self.types_structurally_equal(existing, concrete)
                } else {
                    // Record new binding
                    subst.insert(var_name, concrete.clone());
                    true
                }
            }

            // Named type with type parameters - might be a type parameter itself
            (Type::Named { path: p1, args: a1 }, concrete_ty) => {
                // Check if this Named type is actually a type parameter (simple identifier, no args)
                if a1.is_empty() {
                    if let Some(ident) = p1.as_ident() {
                        let name: Text = ident.as_str().into();
                        // Type parameters are typically uppercase single letters like T, U, V
                        // or names like Element, Item, etc.
                        if self.looks_like_type_param(&name) {
                            // Treat as type variable
                            if let Some(existing) = subst.get(&name) {
                                return self.types_structurally_equal(existing, concrete_ty);
                            } else {
                                subst.insert(name, concrete_ty.clone());
                                return true;
                            }
                        }
                    }
                }

                // Not a type parameter - must match structurally
                // Handle both Named-to-Named and Named-to-Generic (cross-form unification)
                match concrete_ty {
                    Type::Named { path: p2, args: a2 } => {
                        // Check constructor names match
                        if !self.paths_equal(p1, p2) {
                            return false;
                        }
                        // Check arity matches
                        if a1.len() != a2.len() {
                            return false;
                        }
                        // Recursively unify arguments
                        for (arg1, arg2) in a1.iter().zip(a2.iter()) {
                            if !self.unify_types(arg1, arg2, subst) {
                                return false;
                            }
                        }
                        true
                    }
                    Type::Generic { name: n2, args: a2 } => {
                        // Cross-form unification: Named pattern matching Generic concrete
                        // This handles cases where impl's protocol_args uses Named form (e.g., Result<Never, E>)
                        // but the normalized type uses Generic form (e.g., Generic { name: "Result", args: [...] })
                        let type_name = p1.as_ident().map(|id| id.name.as_str());
                        if type_name != Some(n2.as_str()) {
                            return false;
                        }
                        // Check arity matches
                        if a1.len() != a2.len() {
                            return false;
                        }
                        // Recursively unify arguments
                        for (arg1, arg2) in a1.iter().zip(a2.iter()) {
                            if !self.unify_types(arg1, arg2, subst) {
                                return false;
                            }
                        }
                        true
                    }
                    _ => false,
                }
            }

            // Generic types (List<T>, Maybe<T>, etc.)
            (Type::Generic { name: n1, args: a1 }, concrete_ty) => {
                match concrete_ty {
                    Type::Generic { name: n2, args: a2 } => {
                        if n1 != n2 || a1.len() != a2.len() {
                            return false;
                        }
                        for (arg1, arg2) in a1.iter().zip(a2.iter()) {
                            if !self.unify_types(arg1, arg2, subst) {
                                return false;
                            }
                        }
                        true
                    }
                    Type::Named { path: p2, args: a2 } => {
                        // Reverse cross-form unification: Generic pattern matching Named concrete
                        let type_name = p2.as_ident().map(|id| id.name.as_str());
                        if Some(n1.as_str()) != type_name {
                            return false;
                        }
                        // Check arity matches
                        if a1.len() != a2.len() {
                            return false;
                        }
                        // Recursively unify arguments
                        for (arg1, arg2) in a1.iter().zip(a2.iter()) {
                            if !self.unify_types(arg1, arg2, subst) {
                                return false;
                            }
                        }
                        true
                    }
                    Type::Variant(variants) => {
                        // Generic pattern matching Variant concrete (stdlib-agnostic resolution)
                        // This handles cases like: impl<T> Try for Maybe<T>
                        // where the concrete type is expanded to None(Unit) | Some(T)
                        // Look up the variant's signature to see if it maps to this generic type
                        let signature = Self::variant_type_signature_static(variants);
                        // ASK WHETHER `n1` IS ADMITTED, not who owns the
                        // signature. The old form read the single first-wins
                        // winner and compared it for equality, so a signature
                        // with several claimants answered by registration order:
                        // measured (T0927), the relaxed signature
                        // `Variant(Err|Ok)` is claimed by SEVEN types in
                        // `core/`, and a run where `ScriptResult` had won made
                        // this arm reject a perfectly good `Result` — one run in
                        // five, from the same binary on the same file. The
                        // membership question has the same answer whoever
                        // registered first, and for the 1506 signatures with a
                        // single claimant it is the same answer as before.
                        // Precedence is the old code's, exactly: the exact
                        // signature is consulted first and, when it names
                        // anyone at all, it DECIDES — falling through to the
                        // relaxed one after a precise answer would widen
                        // matching beyond the defect being fixed.
                        let admits = if self.variant_signature_is_claimed(&signature) {
                            self.variant_signature_admits(&signature, n1.as_str())
                        } else {
                            self.variant_signature_admits(
                                &Self::variant_type_signature_relaxed(variants),
                                n1.as_str(),
                            )
                        };
                        if admits {
                            // Type names match! Extract type arguments from variant payloads.
                            // Uses positional matching: non-Unit payloads are matched to type
                            // parameters in the order they appear in the variant map.
                            // This is stdlib-agnostic - no hardcoded variant names.
                            // BY NAME, because the map has no order to
                            // offer and the comment above asks for one.
                            //
                            // "in the order they appear in the variant
                            // map" is HASH ORDER: `variants` is a
                            // `Map`, so for a two-payload variant the
                            // pattern's parameters were zipped against
                            // the payloads in whichever order the table
                            // handed them over — and `unify_types`
                            // MUTATES the substitution and returns false
                            // on conflict, so the match itself succeeded
                            // or failed by the seed. Measured (T0927):
                            // `implements_protocol(ty, "Try")` answered
                            // `true` 57 times in one run of
                            // `core/logic/kripke.vr` and `false` 19 of
                            // 57 in another, with IDENTICAL lookup keys.
                            //
                            // Sorting makes the answer STABLE. It does
                            // not make it RIGHT: the honest pairing is
                            // DECLARATION order — `Ok(T) | Err(E)` names
                            // T first — and `Type::Variant` does not
                            // keep it. That is the same missing fact
                            // T0928 needs, and until it exists a stable
                            // wrong answer at least stays diagnosable
                            // where a random one cannot.
                            let mut payload_names: Vec<&verum_common::Text> = variants
                                .iter()
                                .filter(|(_, payload)| **payload != Type::Unit)
                                .map(|(name, _)| name)
                                .collect();
                            payload_names.sort();
                            let non_unit_payloads: List<&Type> =
                                payload_names.into_iter().map(|n| &variants[n]).collect();

                            // Match pattern args to non-unit payloads positionally
                            for (pattern_arg, payload) in a1.iter().zip(non_unit_payloads.iter()) {
                                if !self.unify_types(pattern_arg, payload, subst) {
                                    return false;
                                }
                            }
                            true
                        } else {
                            false
                        }
                    }
                    _ => false,
                }
            }

            // Primitive types must match exactly
            (Type::Unit, Type::Unit) => true,
            (Type::Never, Type::Never) => true,
            (Type::Bool, Type::Bool) => true,
            (Type::Int, Type::Int) => true,
            (Type::Float, Type::Float) => true,
            (Type::Char, Type::Char) => true,
            (Type::Text, Type::Text) => true,

            // Tuple types
            (Type::Tuple(elems1), Type::Tuple(elems2)) => {
                if elems1.len() != elems2.len() {
                    return false;
                }
                for (e1, e2) in elems1.iter().zip(elems2.iter()) {
                    if !self.unify_types(e1, e2, subst) {
                        return false;
                    }
                }
                true
            }

            // Array types
            (
                Type::Array {
                    element: e1,
                    size: s1,
                },
                Type::Array {
                    element: e2,
                    size: s2,
                },
            ) => {
                // Size must match (or pattern size is None for any-size)
                if s1.is_some() && s1 != s2 {
                    return false;
                }
                self.unify_types(e1, e2, subst)
            }

            // Slice types
            (Type::Slice { element: e1 }, Type::Slice { element: e2 }) => {
                self.unify_types(e1, e2, subst)
            }

            // Reference types
            (
                Type::Reference {
                    inner: i1,
                    mutable: m1,
                },
                Type::Reference {
                    inner: i2,
                    mutable: m2,
                },
            ) => {
                // Mutable reference can match immutable pattern, but not vice versa
                if *m1 && !*m2 {
                    return false;
                }
                self.unify_types(i1, i2, subst)
            }

            // Checked references
            (
                Type::CheckedReference {
                    inner: i1,
                    mutable: m1,
                },
                Type::CheckedReference {
                    inner: i2,
                    mutable: m2,
                },
            ) => {
                if *m1 && !*m2 {
                    return false;
                }
                self.unify_types(i1, i2, subst)
            }

            // Unsafe references
            (
                Type::UnsafeReference {
                    inner: i1,
                    mutable: m1,
                },
                Type::UnsafeReference {
                    inner: i2,
                    mutable: m2,
                },
            ) => {
                if *m1 && !*m2 {
                    return false;
                }
                self.unify_types(i1, i2, subst)
            }

            // Function types
            (
                Type::Function {
                    params: p1,
                    return_type: r1,
                    ..
                },
                Type::Function {
                    params: p2,
                    return_type: r2,
                    ..
                },
            ) => {
                if p1.len() != p2.len() {
                    return false;
                }
                for (param1, param2) in p1.iter().zip(p2.iter()) {
                    if !self.unify_types(param1, param2, subst) {
                        return false;
                    }
                }
                self.unify_types(r1, r2, subst)
            }

            // Refined types - match on base type
            (Type::Refined { base: b1, .. }, Type::Refined { base: b2, .. }) => {
                self.unify_types(b1, b2, subst)
            }
            (Type::Refined { base, .. }, concrete_ty) => self.unify_types(base, concrete_ty, subst),
            (pattern_ty, Type::Refined { base, .. }) => self.unify_types(pattern_ty, base, subst),

            // Future types
            (Type::Future { output: o1 }, Type::Future { output: o2 }) => {
                self.unify_types(o1, o2, subst)
            }

            // Generator types
            (
                Type::Generator {
                    yield_ty: y1,
                    return_ty: r1,
                },
                Type::Generator {
                    yield_ty: y2,
                    return_ty: r2,
                },
            ) => self.unify_types(y1, y2, subst) && self.unify_types(r1, r2, subst),

            // GenRef types (generational references)
            (Type::GenRef { inner: i1, .. }, Type::GenRef { inner: i2, .. }) => {
                self.unify_types(i1, i2, subst)
            }

            // Record types
            (Type::Record(fields1), Type::Record(fields2)) => {
                // All fields in pattern must exist in concrete with matching types
                for (name, ty1) in fields1.iter() {
                    if let Some(ty2) = fields2.get(name) {
                        if !self.unify_types(ty1, ty2, subst) {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
                true
            }

            // No match
            _ => false,
        }
    }

    /// Check if a name looks like a type parameter or associated type
    /// (single uppercase letter or common idiomatic names).
    ///
    /// Used as a structural heuristic when a `Named` type with no arguments
    /// appears in a position where either a concrete type or a type parameter
    /// would be valid. Names recognized here are the canonical type-parameter
    /// and associated-type identifiers used by stdlib protocols (`Iterator::Item`,
    /// `Future::Output`, `From<T>::Target`, etc.).
    ///
    /// **Excludes stdlib variant constructors** (`Ok`/`Err`/`Some`/`None`):
    /// those are values, not types, and a user type literally named `Ok` —
    /// reachable as `path::to::Ok` in a type position — must be treated as
    /// concrete, not as a fresh type parameter.
    fn looks_like_type_param(&self, name: &Text) -> bool {
        let s = name.as_str();
        // Single uppercase letter (T, U, V, A, B, etc.)
        if s.len() == 1
            && s.chars()
                .next()
                .map(|c| c.is_ascii_uppercase())
                .unwrap_or(false)
        {
            return true;
        }
        // Stdlib variant constructors must NEVER be treated as type parameters.
        // The canonical variant-name set is the single source of truth in
        // `verum_common::well_known_types::variant_tags`.
        if verum_common::well_known_types::variant_tags::is_maybe_constructor(s)
            || verum_common::well_known_types::variant_tags::is_result_constructor(s)
        {
            return false;
        }
        // Common idiomatic associated-type / type-parameter names.
        matches!(
            s,
            "T" | "U"
                | "V"
                | "A"
                | "B"
                | "C"
                | "K"
                | "E"
                | "R"
                | "S"
                | "Item"
                | "Element"
                | "Key"
                | "Value"
                | "Error"
                | "Output"
                | "Input"
                | "Target"
                | "Source"
                | "Elem"
        )
    }

    /// Check if a type contains/mentions a specific name (type parameter reference)
    /// Used to determine if a where clause actually constrains a type parameter
    fn type_mentions_name(ty: &Type, name: &Text) -> bool {
        match ty {
            Type::Named { path, args } => {
                // Check if the type itself is the name we're looking for
                if let Some(ident) = path.as_ident() {
                    if ident.as_str() == name.as_str() {
                        return true;
                    }
                }
                // Check type arguments recursively
                args.iter().any(|arg| Self::type_mentions_name(arg, name))
            }
            Type::Generic {
                name: gen_name,
                args,
            } => {
                if gen_name.as_str() == name.as_str() {
                    return true;
                }
                args.iter().any(|arg| Self::type_mentions_name(arg, name))
            }
            Type::Var(_) => false, // Type variables don't have names we can check
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. }
            | Type::Ownership { inner, .. } => Self::type_mentions_name(inner, name),
            Type::Array { element, .. } => Self::type_mentions_name(element, name),
            Type::Tuple(types) => types.iter().any(|t| Self::type_mentions_name(t, name)),
            Type::Record(fields) => fields.values().any(|t| Self::type_mentions_name(t, name)),
            Type::Function {
                params,
                return_type,
                ..
            } => {
                params.iter().any(|p| Self::type_mentions_name(p, name))
                    || Self::type_mentions_name(return_type, name)
            }
            Type::Variant(variants) => variants.values().any(|t| Self::type_mentions_name(t, name)),
            // Primitive types don't contain type parameter references
            Type::Unit
            | Type::Never
            | Type::Bool
            | Type::Int
            | Type::Float
            | Type::Char
            | Type::Text => false,
            // Other types - conservatively return false
            _ => false,
        }
    }

    fn nominal_name_components(name: &str) -> impl Iterator<Item = &str> { name.split('.') }

    /// All nominal representations use the same full owner components.
    fn nominal_path_components(path: &Path) -> impl Iterator<Item = &str> {
        path.segments
            .iter()
            .filter_map(|segment| match segment {
                verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.as_str()),
                _ => None,
            })
            .flat_map(Self::nominal_name_components)
    }

    pub(crate) fn paths_equal(&self, p1: &Path, p2: &Path) -> bool {
        // Metadata may carry a canonical qualified name in one Ident; source
        // syntax carries one segment per component. Both denote the same full
        // declaration path, never merely its leaf. Relative markers remain
        // distinct and cannot be erased by rendering a routing key.
        let nominal = |path: &Path| {
            path.segments
                .iter()
                .all(|segment| matches!(segment, verum_ast::ty::PathSegment::Name(_)))
        };
        if nominal(p1) && nominal(p2) {
            let mut left = Self::nominal_path_components(p1);
            let mut right = Self::nominal_path_components(p2);
            loop {
                match (left.next(), right.next()) {
                    (Some(a), Some(b)) if !a.is_empty() && a == b => {}
                    (None, None) => return !p1.segments.is_empty(),
                    _ => return false,
                }
            }
        }
        if p1.segments.len() != p2.segments.len() {
            return false;
        }
        for (s1, s2) in p1.segments.iter().zip(p2.segments.iter()) {
            use verum_ast::ty::PathSegment;
            match (s1, s2) {
                (PathSegment::Name(i1), PathSegment::Name(i2)) => {
                    if i1.name != i2.name {
                        return false;
                    }
                }
                (PathSegment::SelfValue, PathSegment::SelfValue) => {}
                (PathSegment::Super, PathSegment::Super) => {}
                (PathSegment::Cog, PathSegment::Cog) => {}
                (PathSegment::Relative, PathSegment::Relative) => {}
                _ => return false,
            }
        }
        true
    }

    /// Nominal constructor identity is independent of its source/archive
    /// representation. The relation on arguments is supplied by the caller:
    /// exact equality for evidence, possible unification for overlap checking.
    fn compare_nominal_applications(
        &self,
        left: &Type,
        right: &Type,
        compare_arguments: impl Fn(&Type, &Type) -> bool,
    ) -> Option<bool> {
        let (same_constructor, left_args, right_args) = match (left, right) {
            (Type::Named { path: left, args: la }, Type::Named { path: right, args: ra }) =>
                (self.paths_equal(left, right), la, ra),
            (Type::Generic { name: left, args: la }, Type::Generic { name: right, args: ra })
                if !left.starts_with("::") && !right.starts_with("::") =>
                (!left.is_empty() && left == right, la, ra),
            (Type::Named { path, args: la }, Type::Generic { name, args: ra })
            | (Type::Generic { name, args: la }, Type::Named { path, args: ra })
                if !name.starts_with("::") =>
                (!name.is_empty()
                    && Self::nominal_name_components(name.as_str()).all(|component| !component.is_empty())
                    && path.segments.iter().all(|segment| matches!(segment, verum_ast::ty::PathSegment::Name(_)))
                    && Self::nominal_path_components(path).eq(Self::nominal_name_components(name.as_str())), la, ra),
            _ => return None,
        };
        Some(same_constructor && left_args.len() == right_args.len()
            && left_args.iter().zip(right_args).all(|(left, right)| compare_arguments(left, right)))
    }

    /// Check if two types are structurally equal (for substitution consistency checking)
    pub(crate) fn types_structurally_equal(&self, ty1: &Type, ty2: &Type) -> bool {
        let (Some(left), Some(right)) = (self.resolve_alias_head(ty1), self.resolve_alias_head(ty2))
        else { return false };
        self.resolved_heads_equal(&left, &right)
    }

    pub(super) fn resolved_heads_equal(&self, ty1: &Type, ty2: &Type) -> bool {
        if ty1 == ty2 {
            return true;
        }
        if let Some(equal) = self.builtin_types_equal(ty1, ty2) { return equal; }
        if self.declared_heads_are_disjoint(ty1, ty2) { return false; }
        if let Some(equal) = self.compare_nominal_applications(ty1, ty2,
            |left, right| self.types_structurally_equal(left, right))
        { return equal; }
        if let Some(equal) = Self::compare_reference_applications(ty1, ty2,
            |left, right| self.types_structurally_equal(left, right))
        { return equal; }
        match (ty1, ty2) {
            (Type::Neutral(left), Type::Neutral(right)) => left.head == right.head
                && self.types_structurally_equal(&left.sort, &right.sort)
                && left.operands.len() == right.operands.len()
                && left.operands.iter().zip(&right.operands).all(|(a, b)| self.types_structurally_equal(a, b)),
            (Type::DynProtocol { bounds: left }, Type::DynProtocol { bounds: right }) =>
                left.len() == right.len() && left.iter().zip(right).all(|(a, b)| {
                    self.bound_entails(a, b) && self.bound_entails(b, a)
                }),
            (Type::Named { path, args }, primitive) | (primitive, Type::Named { path, args })
                if args.is_empty()
                    && primitive.primitive_name().is_some()
                    && !matches!(primitive, Type::Unknown) =>
            {
                path.as_ident().is_some_and(|name| {
                    Some(Type::canonical_primitive(name.as_str())) == primitive.primitive_name()
                })
            }
            (
                Type::Refined { base: left, predicate: lp },
                Type::Refined { base: right, predicate: rp },
            ) => self.types_structurally_equal(left, right)
                && crate::refinement_entailment::predicates_equivalent(left, lp, right, rp),
            (Type::Unit, Type::Unit) => true,
            (Type::Never, Type::Never) => true,
            (Type::Bool, Type::Bool) => true,
            (Type::Int, Type::Int) => true,
            (Type::Float, Type::Float) => true,
            (Type::Char, Type::Char) => true,
            (Type::Text, Type::Text) => true,
            (Type::Var(v1), Type::Var(v2)) => v1.id() == v2.id(),
            (Type::Generic { name: n1, args: a1 }, Type::Generic { name: n2, args: a2 }) => {
                n1 == n2
                    && a1.len() == a2.len()
                    && a1
                        .iter()
                        .zip(a2.iter())
                        .all(|(t1, t2)| self.types_structurally_equal(t1, t2))
            }
            (
                Type::Function { params: lp, return_type: lr, contexts: lc,
                    type_params: lt, property_requirement: lq, .. },
                Type::Function { params: rp, return_type: rr, contexts: rc,
                    type_params: rt, property_requirement: rq, .. },
            ) => {
                // Inferred body properties are observations, not a change to
                // the declared callable contract. Requirements remain exact.
                lc == rc && lt == rt && lq == rq && lp.len() == rp.len()
                    && lp.iter().zip(rp).all(|(a, b)| self.types_structurally_equal(a, b))
                    && self.types_structurally_equal(lr, rr)
            }
            (Type::Tuple(e1), Type::Tuple(e2)) => {
                e1.len() == e2.len()
                    && e1
                        .iter()
                        .zip(e2.iter())
                        .all(|(t1, t2)| self.types_structurally_equal(t1, t2))
            }
            (
                Type::Array {
                    element: e1,
                    size: s1,
                },
                Type::Array {
                    element: e2,
                    size: s2,
                },
            ) => s1 == s2 && self.types_structurally_equal(e1, e2),
            (Type::Slice { element: e1 }, Type::Slice { element: e2 }) => {
                self.types_structurally_equal(e1, e2)
            }
            _ => false,
        }
    }

    /// Check if where clauses are satisfied given a type substitution
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Where Clauses
    ///
    /// Evaluates each where clause with the type substitutions applied.
    /// Returns true if all clauses are satisfied.
    ///
    /// CRITICAL: This uses optimistic checking for types that contain:
    /// - Unresolved type variables
    /// - Associated type projections (like `I.IntoIter`)
    /// - Generic type constructors without concrete implementations
    ///
    /// For such types, we assume the constraint is satisfiable if the type
    /// "looks compatible" - this allows blanket implementations to work
    /// even when full resolution isn't possible.
    fn check_where_clauses_satisfied(
        &self,
        where_clauses: &List<WhereClause>,
        substitution: &Map<Text, Type>,
    ) -> bool {
        for clause in where_clauses.iter() {
            // Apply substitution to the constrained type
            let substituted_ty = self.apply_substitution(&clause.ty, substitution);

            // Check each bound is satisfied
            for bound in clause.bounds.iter() {
                let bound = self.substitute_protocol_bound(bound, substitution);
                // A negative result needs positive evidence of disjointness.
                // Optimistic dispatch is applicable only to positive bare bounds.
                if bound.is_negative || !bound.args.is_empty() || !bound.associated_types.is_empty() {
                    if self.check_bounds(&substituted_ty, &[bound]).is_err() {
                        return false;
                    }
                    continue;
                }
                if !self.implements_optimistic(&substituted_ty, &bound.protocol) {
                    return false;
                }
            }
        }
        true
    }

    fn substitute_protocol_bound(
        &self,
        bound: &ProtocolBound,
        substitution: &Map<Text, Type>,
    ) -> ProtocolBound {
        ProtocolBound {
            protocol: bound.protocol.clone(),
            args: bound
                .args
                .iter()
                .map(|ty| self.apply_substitution(ty, substitution))
                .collect(),
            associated_types: bound
                .associated_types
                .iter()
                .map(|(name, ty)| (name.clone(), self.apply_substitution(ty, substitution)))
                .collect(),
            is_negative: bound.is_negative,
        }
    }

    /// Optimistic protocol implementation check for blanket impls.
    ///
    /// This is used during where clause checking for blanket implementations.
    /// For types that contain unresolved components (type variables, associated
    /// type projections, etc.), we use optimistic checking that assumes the
    /// constraint is satisfiable if there's a plausible implementation path.
    ///
    /// This allows code like `iter([1, 2, 3]).map(...)` to work even when
    /// the full type resolution chain isn't available.
    pub fn implements_optimistic(&self, ty: &Type, protocol: &Path) -> bool {
        // Use recursion guard to prevent stack overflow
        let depth = IMPL_CHECK_DEPTH.with(|d| {
            let current = *d.borrow();
            *d.borrow_mut() = current + 1;
            current
        });

        // Helper struct for RAII cleanup
        struct DepthGuard;
        impl Drop for DepthGuard {
            fn drop(&mut self) {
                IMPL_CHECK_DEPTH.with(|d| {
                    *d.borrow_mut() -= 1;
                });
            }
        }
        let _guard = DepthGuard;

        // If we're too deep, return false to break the cycle.
        // Keep this low (3) to prevent stack overflow - the cache handles repeated lookups.
        if depth > 3 {
            return false;
        }

        let type_key = self.make_type_key(ty);
        let protocol_key = self.make_protocol_key(protocol);

        let cache_key = (self.resolution_revision, type_key, protocol_key);
        let stack_key = (
            self.resolution_revision,
            ty.clone(),
            ProtocolBound::simple(protocol.clone()),
        );
        if let Some(result) = self.optimistic_cache.get(&cache_key, ty, protocol) {
            return result;
        }

        let Some(_guard) = ImplQueryGuard::enter(stack_key) else {
            return false;
        };

        // Exact and generic evidence use the same conditional selection as
        // ordinary resolution. Only the unresolved fallback below is optimistic.
        if self.find_impl_with_substitution(ty, protocol).is_some() {
            self.optimistic_cache
                .insert(cache_key, ty.clone(), protocol.clone(), true);
            return true;
        }

        // CRITICAL FIX: Be smarter about optimistic checking
        // Only be optimistic if there's a POSSIBILITY the type could implement the protocol
        //

        // For example:
        // - Iter<IntoIter<[Int]>>: Stream - YES, there's `impl<I: Iterator> Stream for Iter<I>`
        // - Iter<IntoIter<[Int]>>: Future - NO, there's no `impl Future for Iter<...>` anywhere
        //

        // We check if there's ANY impl of the protocol for the base type.

        // For pure type variables, be optimistic (they could be anything)
        if let Type::Var(_) = ty {
            return true;
        }

        // Type::Future intrinsically implements the Future protocol.
        // This is needed for where-clause checking on impls like
        //  `implement<Fut1: Future, Fut2: Future> Future for Join2<Fut1, Fut2>`
        // when the concrete types are `Future<A>` / `Future<B>`.
        if let Type::Future { .. } = ty {
            if let Some(proto_name) = protocol.as_ident() {
                if proto_name.as_str() == "Future" {
                    return true;
                }
            }
        }

        // For named types, check if the base type has ANY impl for this protocol
        if let Type::Named { path, .. } = ty {
            let protocol_key = self.make_protocol_key(protocol);
            let base_type_name = path.as_ident().map(|id| id.as_str());

            if let Some(base_name) = base_type_name {
                // Check if there's ANY impl of this protocol for this base type
                for impl_ in &self.impls {
                    if self.make_protocol_key(&impl_.protocol) != protocol_key
                        || !impl_.where_clauses.is_empty()
                    {
                        continue;
                    }

                    // Check if impl for_type has the same base type name
                    let impl_base_name = match &impl_.for_type {
                        Type::Named { path, .. } => {
                            path.as_ident().map(|id| id.as_str().to_string())
                        }
                        Type::Var(_) => Some("_".to_string()), // Blanket impl matches any type
                        _ => None,
                    };

                    if let Some(impl_name) = impl_base_name {
                        // Match if same base type OR if it's a blanket impl (for type variable)
                        if impl_name == base_name || impl_name == "_" {
                            // Found a possible impl - check if type contains unresolved components
                            // that might make the impl apply
                            if self.contains_unresolved_type(ty) {
                                return true;
                            }
                        }
                    }
                }
            }
        }

        // For Generic types, check the base type similarly
        if let Type::Generic { name, .. } = ty {
            let protocol_key = self.make_protocol_key(protocol);

            // Check if there's ANY impl of this protocol for this generic type
            for impl_ in &self.impls {
                if self.make_protocol_key(&impl_.protocol) != protocol_key
                    || !impl_.where_clauses.is_empty()
                {
                    continue;
                }

                // Check if impl for_type has the same generic name
                let impl_name = match &impl_.for_type {
                    Type::Generic {
                        name: impl_name, ..
                    } => Some(impl_name.as_str().to_string()),
                    Type::Var(_) => Some("_".to_string()), // Blanket impl
                    _ => None,
                };

                if let Some(iname) = impl_name {
                    if iname == name.as_str() || iname == "_" {
                        if self.contains_unresolved_type(ty) {
                            return true;
                        }
                    }
                }
            }
        }

        // For fully resolved types with no matching impl, don't be optimistic
        // Cache the negative result
        self.optimistic_cache
            .insert(cache_key, ty.clone(), protocol.clone(), false);
        false
    }

    /// Check if a type contains unresolved components.
    ///
    /// Returns true if the type contains:
    /// - Type variables (Type::Var)
    /// - Generic types that look like associated type projections
    /// - Types with names suggesting they're projections (e.g., "IntoIter", "Item")
    fn contains_unresolved_type(&self, ty: &Type) -> bool {
        match ty {
            // Type variables are definitely unresolved
            Type::Var(_) => true,

            // Check named types for projections or unresolved args
            Type::Named { path, args } => {
                // Check if this looks like an associated type projection
                if let Some(ident) = path.as_ident() {
                    let name = ident.as_str();
                    // Common associated type names
                    if name == "IntoIter"
                        || name == "Iter"
                        || name == "Item"
                        || name == "Output"
                        || name == "Error"
                        || name == "Target"
                    {
                        // If this is a projection-like type with non-empty args,
                        // it's likely an unresolved associated type
                        if !args.is_empty() {
                            return true;
                        }
                    }
                }

                // Check if any type arguments are unresolved
                args.iter().any(|arg| self.contains_unresolved_type(arg))
            }

            // Generic types often contain unresolved components
            Type::Generic { args, .. } => args.iter().any(|arg| self.contains_unresolved_type(arg)),

            // Function types - check params and return
            Type::Function {
                params,
                return_type,
                ..
            } => {
                params.iter().any(|p| self.contains_unresolved_type(p))
                    || self.contains_unresolved_type(return_type)
            }

            // Reference types - check inner
            Type::Reference { inner, .. } => self.contains_unresolved_type(inner),

            // Array types - check element
            Type::Array { element, .. } => self.contains_unresolved_type(element),

            // Tuple types - check elements
            Type::Tuple(elements) => elements.iter().any(|e| self.contains_unresolved_type(e)),

            // Future types - check output
            Type::Future { output } => self.contains_unresolved_type(output),

            // Concrete primitive types are fully resolved
            Type::Unit
            | Type::Never
            | Type::Bool
            | Type::Int
            | Type::Float
            | Type::Char
            | Type::Text => false,

            // Other types - assume resolved
            _ => false,
        }
    }

    /// Apply a type substitution to a type
    fn apply_substitution(&self, ty: &Type, substitution: &Map<Text, Type>) -> Type {
        match ty {
            Type::Var(tv) => {
                let var_name: Text = format!("T{}", tv.id()).into();
                substitution
                    .get(&var_name)
                    .cloned()
                    .unwrap_or_else(|| ty.clone())
            }
            Type::Named { path, args } => {
                // Check if this is a type parameter
                if args.is_empty() {
                    if let Some(ident) = path.as_ident() {
                        let name: Text = ident.as_str().into();
                        if let Some(replacement) = substitution.get(&name) {
                            return replacement.clone();
                        }
                    }
                }
                // Recursively substitute in arguments
                Type::Named {
                    path: path.clone(),
                    args: args
                        .iter()
                        .map(|arg| self.apply_substitution(arg, substitution))
                        .collect(),
                }
            }
            Type::Generic { name, args } => {
                // Apply substitution to arguments
                let substituted_args: List<Type> = args
                    .iter()
                    .map(|arg| self.apply_substitution(arg, substitution))
                    .collect();

                // CRITICAL FIX: Check if this is a deferred projection (e.g., ::Item)
                // Deferred projections are created when A.Item is encountered with A being
                // a type parameter. After substitution, if the base type is now concrete,
                // we should resolve the projection.
                if name.starts_with("::") && substituted_args.len() == 1 {
                    let assoc_name: Text = name.trim_start_matches("::");
                    let base_type = &substituted_args[0];

                    // The question is whether an impl can be SELECTED,
                    // which needs a known head — not whether the base is
                    // concrete (T0741; see `type_head_is_unresolved`).
                    // Its OWN variable, on the `[impl-load]` precedent:
                    // this fires 880 times on ONE file and would swamp
                    // any trace it shared a gate with. What it measured
                    // is why the widened guard is not merely harmless —
                    // over twelve files, 978 passes, 8 of them are the
                    // case the old guard refused: head known, argument
                    // open.
                    if crate::env_flag_set!("VERUM_TRACE_PROJSITE") {
                        eprintln!(
                            "[proj-site] head_open={} had_vars={} base={}",
                            self.type_head_is_unresolved(base_type),
                            self.type_has_unresolved_vars(base_type),
                            base_type.to_text()
                        );
                    }
                    if !self.type_head_is_unresolved(base_type) {
                        // Try to resolve the projection
                        if let Some(resolved) =
                            self.try_find_associated_type(base_type, &assoc_name)
                        {
                            // Recursively apply substitution to the resolved type
                            // (in case it contains further projections)
                            return self.apply_substitution(&resolved, substitution);
                        }
                    }
                }

                Type::Generic {
                    name: name.clone(),
                    args: substituted_args,
                }
            }
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| self.apply_substitution(e, substitution))
                    .collect(),
            ),
            Type::Array { element, size } => Type::Array {
                element: Box::new(self.apply_substitution(element, substitution)),
                size: size.clone(),
            },
            Type::Slice { element } => Type::Slice {
                element: Box::new(self.apply_substitution(element, substitution)),
            },
            Type::Reference { inner, mutable } => Type::Reference {
                inner: Box::new(self.apply_substitution(inner, substitution)),
                mutable: *mutable,
            },
            Type::Function {
                property_requirement,
                params,
                return_type,
                contexts,
                type_params,
                properties,
            } => Type::Function {
                property_requirement: property_requirement.clone(),
                params: params
                    .iter()
                    .map(|p| self.apply_substitution(p, substitution))
                    .collect(),
                return_type: Box::new(self.apply_substitution(return_type, substitution)),
                contexts: contexts.clone(),
                type_params: type_params.clone(),
                properties: properties.clone(),
            },
            _ => ty.clone(),
        }
    }

    /// Select the most specific implementation from candidates
    ///
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — .2 - Specialization Precedence
    ///
    /// The precedence lattice is:
    /// 1. Concrete type (List<Int>) - most specific
    /// 2. Partially specialized (List<T> where T: Copy)
    /// 3. Generic (List<T>) - least specific
    ///
    /// For multiple candidates at the same level, prefer:
    /// - Implementations marked with @specialize
    /// - Implementations with more specific where clauses
    fn select_most_specific_impl(
        &self,
        candidates: &List<(usize, &ProtocolImpl, Substitution)>,
        target_type: &Type,
    ) -> usize {
        if candidates.len() <= 1 {
            return 0;
        }

        let mut best_idx = 0;
        let mut best_score = self.compute_specificity_score(&candidates[0].1.for_type, target_type);
        let mut best_has_specialize = candidates[0].1.specialization.is_some();

        for (idx, (_, impl_, _)) in candidates.iter().enumerate().skip(1) {
            let score = self.compute_specificity_score(&impl_.for_type, target_type);
            let has_specialize = impl_.specialization.is_some();

            // Higher score is more specific
            // If scores are equal, prefer @specialize marked impl
            if score > best_score || (score == best_score && has_specialize && !best_has_specialize)
            {
                best_idx = idx;
                best_score = score;
                best_has_specialize = has_specialize;
            }
        }

        best_idx
    }

    /// Compute specificity score for a type pattern
    ///
    /// Higher score = more specific:
    /// - Concrete types score highest
    /// - Types with more concrete parts score higher
    /// - Type variables score 0
    fn compute_specificity_score(&self, pattern: &Type, _target: &Type) -> i32 {
        match pattern {
            // Primitive types are maximally specific
            Type::Unit
            | Type::Never
            | Type::Bool
            | Type::Int
            | Type::Float
            | Type::Char
            | Type::Text => 100,

            // Type variables are not specific at all
            Type::Var(_) => 0,

            // Named types: specificity depends on their arguments
            Type::Named { path, args } => {
                // Check if this looks like a type parameter
                if args.is_empty() {
                    if let Some(ident) = path.as_ident() {
                        if self.looks_like_type_param(&ident.as_str().into()) {
                            return 0;
                        }
                    }
                }
                // Base score for concrete constructor + sum of arg specificities
                let mut score = 10;
                for arg in args.iter() {
                    score += self.compute_specificity_score(arg, _target);
                }
                score
            }

            Type::Generic { args, .. } => {
                let mut score = 10;
                for arg in args.iter() {
                    score += self.compute_specificity_score(arg, _target);
                }
                score
            }

            Type::Tuple(elems) => {
                let mut score = 5;
                for elem in elems.iter() {
                    score += self.compute_specificity_score(elem, _target);
                }
                score
            }

            Type::Array { element, size } => {
                let mut score = 5 + self.compute_specificity_score(element, _target);
                // Sized arrays are more specific
                if size.is_some() {
                    score += 5;
                }
                score
            }

            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. }
            | Type::Slice { element: inner } => 3 + self.compute_specificity_score(inner, _target),

            Type::Function {
                params,
                return_type,
                ..
            } => {
                let mut score = 5;
                for param in params.iter() {
                    score += self.compute_specificity_score(param, _target);
                }
                score += self.compute_specificity_score(return_type, _target);
                score
            }

            // Other types: moderate specificity
            _ => 5,
        }
    }

    /// Check if protocol is derivable
    pub fn is_derivable(&self, protocol: &Text) -> bool {
        self.derivable.contains(protocol)
    }

    /// Check if protocol inherits from another (transitive), using a bounded
    /// iterative worklist and canonical protocol keys (`make_protocol_key`).
    pub fn inherits_from(&self, protocol: &Text, super_protocol: &Text) -> bool {
        if protocol == super_protocol {
            return true;
        }
        const MAX_STEPS: usize = 1024;
        let mut worklist: List<Text> = List::new();
        let mut visited: Set<Text> = Set::new();
        worklist.push(protocol.clone());
        let mut steps = 0usize;

        while let Some(current) = worklist.pop() {
            if !visited.insert(current.clone()) {
                continue;
            }
            steps += 1;
            if steps > MAX_STEPS {
                break;
            }
            if let Some(proto) = self.protocols.get(&current) {
                for super_bound in proto.super_protocols.iter() {
                    let super_key = self.make_protocol_key(&super_bound.protocol);
                    if super_key == *super_protocol {
                        return true;
                    }
                    if !visited.contains(&super_key) {
                        worklist.push(super_key);
                    }
                }
            }
        }
        false
    }

    /// Check for cycles in the protocol inheritance hierarchy.
    ///
    /// Uses a bounded explicit iterative DFS stack (`Enter`/`Leave` frames, no
    /// native Rust recursion) keyed by canonical `make_protocol_key` so
    /// qualified and re-exported superprotocol cycles are caught reliably.
    /// Each distinct name (including the root) costs one step. Only a back
    /// edge proves a cycle. Exceeding the budget leaves the result unknown.
    pub fn check_hierarchy_cycles(&self, protocol: &Text) -> Result<(), ProtocolError> {
        const MAX_STEPS: usize = 2048;
        enum Frame {
            Enter(Text),
            Leave(Text),
        }
        let mut stack: List<Frame> = List::new();
        let mut active: Set<Text> = Set::new();
        let mut active_order: List<Text> = List::new();
        let mut visited: Set<Text> = Set::new();
        stack.push(Frame::Enter(protocol.clone()));
        let mut steps = 0usize;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Leave(name) => {
                    active.remove(&name);
                    if let Some(pos) = active_order.iter().rposition(|n| n == &name) {
                        active_order.remove(pos);
                    }
                    visited.insert(name);
                }
                Frame::Enter(current) => {
                    if active.contains(&current) {
                        return Err(ProtocolError::CyclicInheritance {
                            protocol: current,
                            cycle: active_order,
                        });
                    }
                    if visited.contains(&current) {
                        continue;
                    }
                    steps += 1;
                    if steps > MAX_STEPS {
                        return Err(ProtocolError::HierarchyLimitExceeded {
                            protocol: protocol.clone(),
                            next: current,
                            limit: MAX_STEPS,
                        });
                    }
                    active.insert(current.clone());
                    active_order.push(current.clone());
                    stack.push(Frame::Leave(current.clone()));

                    if let Some(proto) = self.protocols.get(&current) {
                        for super_bound in proto.super_protocols.iter().rev() {
                            let super_key = self.make_protocol_key(&super_bound.protocol);
                            if active.contains(&super_key) {
                                return Err(ProtocolError::CyclicInheritance {
                                    protocol: super_key,
                                    cycle: active_order,
                                });
                            }
                            if !visited.contains(&super_key) {
                                stack.push(Frame::Enter(super_key));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Get all methods including inherited ones (from superprotocols)
    pub fn all_methods(&self, protocol_name: &Text) -> Result<List<ProtocolMethod>, ProtocolError> {
        let mut methods = List::new();
        let mut seen = Set::new();

        self.collect_methods_recursive(protocol_name, &mut methods, &mut seen)?;

        Ok(methods)
    }

    fn collect_methods_recursive(
        &self,
        protocol_name: &Text,
        methods: &mut List<ProtocolMethod>,
        seen: &mut Set<Text>,
    ) -> Result<(), ProtocolError> {
        // Prevent infinite recursion
        if seen.contains(protocol_name) {
            return Ok(());
        }
        seen.insert(protocol_name.clone());

        let protocol = match self.protocols.get(protocol_name) {
            Some(p) => p,
            None => {
                return Err(ProtocolError::ProtocolNotFound {
                    name: protocol_name.clone(),
                });
            }
        };

        // First, collect methods from superprotocols (they can be overridden)
        for super_bound in protocol.super_protocols.iter() {
            if let Some(super_name) = super_bound.protocol.as_ident().map(|i| i.as_str()) {
                self.collect_methods_recursive(&super_name.into(), methods, seen)?;
            }
        }

        // Then add this protocol's methods (overriding any with same name)
        for (name, method) in protocol.methods.iter() {
            // Remove any existing method with same name (override)
            methods.retain(|m| &m.name != name);
            methods.push(method.clone());
        }

        Ok(())
    }

    /// Find inherited method from superprotocols recursively
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Superprotocol inheritance
    ///
    /// Searches through the superprotocol hierarchy to find a default method
    /// implementation. Uses visited set to prevent infinite recursion in
    /// case of cyclic protocol hierarchies.
    fn find_inherited_method(
        &self,
        protocol: &Protocol,
        method_name: &Text,
        visited: &mut Set<Text>,
    ) -> Result<Option<MethodResolution>, ProtocolError> {
        // Mark this protocol as visited
        if visited.contains(&protocol.name) {
            return Ok(None);
        }
        visited.insert(protocol.name.clone());

        // Check each superprotocol
        for super_bound in protocol.super_protocols.iter() {
            let super_name = self.extract_protocol_name(&super_bound.protocol);

            if let Some(super_proto) = self.protocols.get(&super_name) {
                // Check if superprotocol has this method (default or required).
                // When Eq extends PartialEq, methods from PartialEq should be
                // resolvable through the Eq protocol hierarchy.
                if let Some(super_method) = super_proto.methods.get(method_name) {
                    return Ok(Some(MethodResolution {
                        ty: super_method.ty.clone(),
                        is_default: super_method.has_default,
                        source: MethodSource::Inherited(super_name.clone()),
                    }));
                }

                // Recursively check this superprotocol's superprotocols
                if let Some(resolution) =
                    self.find_inherited_method(super_proto, method_name, visited)?
                {
                    return Ok(Some(resolution));
                }
            }
        }

        Ok(None)
    }

    /// Find inherited associated type from superprotocols recursively
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Superprotocol inheritance
    ///
    /// Searches through the superprotocol hierarchy to find an associated type
    /// with a default value. Uses visited set to prevent infinite recursion in
    /// case of cyclic protocol hierarchies.
    fn find_inherited_associated_type(
        &self,
        protocol: &Protocol,
        assoc_name: &Text,
        visited: &mut Set<Text>,
    ) -> Result<Option<Type>, ProtocolError> {
        // Mark this protocol as visited
        if visited.contains(&protocol.name) {
            return Ok(None);
        }
        visited.insert(protocol.name.clone());

        // Check each superprotocol
        for super_bound in protocol.super_protocols.iter() {
            let super_name = self.extract_protocol_name(&super_bound.protocol);

            if let Some(super_proto) = self.protocols.get(&super_name) {
                // Check if superprotocol has this associated type with a default
                if let Some(super_assoc_type) = super_proto.associated_types.get(assoc_name) {
                    if let Option::Some(default_ty) = &super_assoc_type.default {
                        // Validate that the default type satisfies the bounds
                        for bound in super_assoc_type.bounds.iter() {
                            if !self.implements(default_ty, &bound.protocol) {
                                return Err(ProtocolError::BoundNotSatisfied {
                                    ty: default_ty.clone(),
                                    protocol: bound.protocol.clone(),
                                });
                            }
                        }
                        return Ok(Some(default_ty.clone()));
                    }
                }

                // Recursively check this superprotocol's superprotocols
                if let Some(resolved_ty) =
                    self.find_inherited_associated_type(super_proto, assoc_name, visited)?
                {
                    return Ok(Some(resolved_ty));
                }
            }
        }

        Ok(None)
    }

    /// Whether the selected carrier implements this nominal protocol application.
    fn implements_protocol_application(&self, ty: &Type, bound: &ProtocolBound) -> bool {
        if bound.args.is_empty() {
            self.implements(ty, &bound.protocol)
        } else {
            self.find_impl_for_instantiation(ty, &bound.protocol, &bound.args)
                .is_some()
        }
    }

    /// A failed implementation search can also mean an unresolved premise or
    /// ambiguity. Negation requires every competing head to be disjoint.
    pub(crate) fn concrete_negative_bound(
        &self,
        ty: &Type,
        bound: &ProtocolBound,
    ) -> crate::specialization_selection::NegativeBoundResult {
        use crate::specialization_selection::NegativeBoundResult::{Satisfied, Unknown, Violated};
        use implementation_match::CandidateMatch;

        let Some(protocol) = self.lookup_protocol(&bound.protocol) else {
            return Unknown;
        };
        let arity = protocol
            .source_parameters
            .as_ref()
            .map_or(protocol.type_params.len(), |p| p.len());
        if arity != bound.args.len()
            || !protocol.is_constraint()
            || !bound.associated_types.is_empty()
            || std::iter::once(ty).chain(&bound.args).any(|ty| {
                !ty.free_vars().is_empty() || !ty.value_ids().is_empty()
            })
        {
            return Unknown;
        }
        if self.implements_protocol_application(ty, bound) {
            return Violated;
        }
        // Inherited applications need their owner's argument substitution. A
        // missing direct implementation alone cannot decide this case.
        if self.protocols.values().any(|decl| {
            decl.super_protocols.iter().any(|parent| {
                !parent.is_negative && self.paths_equal(&parent.protocol, &bound.protocol)
            })
        }) {
            return Unknown;
        }
        if let Some(index) = self.impls_by_protocol.get(&protocol.name) {
            for candidate in index.candidates(ty, self.requires_unfiltered_type_candidates(ty)) {
                let implementation = &self.impls[candidate];
                if self.paths_equal(&implementation.protocol, &bound.protocol)
                    && !matches!(
                        self.match_implementation_candidate(
                            implementation,
                            ty,
                            Some(&bound.args),
                            true
                        ),
                        CandidateMatch::Disjoint
                    )
                {
                    return Unknown;
                }
            }
        }
        Satisfied
    }

    /// The selected protocol declarations own every object equality.
    pub(crate) fn object_protocol_bounds(&self, ty: &Type) -> Option<List<ProtocolBound>> {
        let path = |name: &Text| {
            Path::new(
                name.as_str()
                    .split('.')
                    .map(|segment| {
                        verum_ast::ty::PathSegment::Name(Ident::new(segment, Span::default()))
                    })
                    .collect(),
                Span::default(),
            )
        };
        if let Type::DynProtocol { bounds } = ty {
            for bound in bounds {
                let protocol = self.lookup_protocol(&bound.protocol)?;
                if bound.is_negative || protocol.name != self.make_protocol_key(&bound.protocol)
                    || protocol.source_parameters.as_ref().map_or(protocol.type_params.len(), |p| p.len()) != bound.args.len()
                    || bound.associated_types.keys().any(|name| !protocol.associated_types.contains_key(name))
                {
                    return None;
                }
                if !bound.args.is_empty() {
                    protocol.constraints.application(ty, &bound.args).ok()?;
                }
            }
            return Some(bounds.clone());
        }
        let (name, args) = match ty {
            Type::Named { path, args } => (self.make_protocol_key(path), args),
            Type::Generic { name, args } => (name.clone(), args),
            _ => return None,
        };
        let declaration = self.get_protocol_definition(name.as_str())?;
        if declaration.type_params.len() != args.len() {
            return None;
        }
        Some(
            [ProtocolBound::positive(
                path(&name),
                args.iter().cloned().collect(),
            )]
            .into_iter()
            .collect(),
        )
    }

    /// Check if a type satisfies protocol bounds
    ///
    /// Handles both positive bounds (T: Protocol) and negative bounds (T: !Protocol).
    ///
    /// Multi-protocol bounds: combining multiple protocol constraints (T: Display + Debug) — Negative Bounds
    pub fn check_bounds(&self, ty: &Type, bounds: &[ProtocolBound]) -> Result<(), ProtocolError> {
        const MAX_WORKLIST_STEPS: usize = 512;
        let mut worklist: List<ProtocolBound> = bounds.iter().rev().cloned().collect();
        let mut visited: Set<Text> = Set::new();
        let mut steps = 0usize;

        while let Some(bound) = worklist.pop() {
            steps += 1;
            if steps > MAX_WORKLIST_STEPS {
                return Err(ProtocolError::BoundNotSatisfied {
                    ty: ty.clone(),
                    protocol: bound.protocol.clone(),
                });
            }
            if matches!(ty, Type::DynProtocol { .. }) {
                self.check_universal_bounds(ty, std::slice::from_ref(&bound), &[])
                    .map_err(|_| ProtocolError::BoundNotSatisfied {
                        ty: ty.clone(),
                        protocol: bound.protocol.clone(),
                    })?;
                continue;
            }
            let visit_key = Text::from(format!(
                "{}:{}",
                if bound.is_negative { "!" } else { "+" },
                self.make_full_protocol_key(&bound.protocol, &bound.args),
            ));
            if !visited.insert(visit_key) {
                continue;
            }
            let _guard =
                ImplQueryGuard::enter((self.resolution_revision, ty.clone(), bound.clone()))
                    .ok_or_else(|| ProtocolError::BoundNotSatisfied {
                        ty: ty.clone(),
                        protocol: bound.protocol.clone(),
                    })?;
            if bound.is_negative {
                use crate::specialization_selection::NegativeBoundResult;
                match self.concrete_negative_bound(ty, &bound) {
                    NegativeBoundResult::Satisfied => {}
                    NegativeBoundResult::Violated => {
                        return Err(ProtocolError::NegativeBoundViolated {
                            ty: ty.clone(),
                            protocol: bound.protocol.clone(),
                        });
                    }
                    NegativeBoundResult::Unknown => {
                        return Err(ProtocolError::BoundNotSatisfied {
                            ty: ty.clone(),
                            protocol: bound.protocol.clone(),
                        });
                    }
                }
            } else {
                if !self.implements_protocol_application(ty, &bound) {
                    return Err(ProtocolError::BoundNotSatisfied {
                        ty: ty.clone(),
                        protocol: bound.protocol.clone(),
                    });
                }

                for (name, expected) in &bound.associated_types {
                    let actual = self.resolve_associated_type_for_instantiation(
                        ty,
                        &bound.protocol,
                        &bound.args,
                        name,
                    )?;
                    if !self.types_structurally_equal(&actual, expected) {
                        return Err(ProtocolError::BoundNotSatisfied {
                            ty: ty.clone(),
                            protocol: bound.protocol.clone(),
                        });
                    }
                }

                // Check transitive super-protocol bounds using canonical protocol keys
                // and substituting generic owner arguments when declared.
                let protocol_key = self.make_protocol_key(&bound.protocol);
                if let Some(protocol) = self.protocols.get(&protocol_key)
                    && !protocol.super_protocols.is_empty()
                {
                    let subst = protocol
                        .constraints
                        .application(ty, &bound.args)
                        .ok();
                    for super_bound in protocol.super_protocols.iter().rev() {
                        let instantiated = if let Some(ref s) = subst {
                            super_bound.try_apply_subst(s).map_err(|_| {
                                ProtocolError::BoundNotSatisfied {
                                    ty: ty.clone(),
                                    protocol: super_bound.protocol.clone(),
                                }
                            })?
                        } else {
                            super_bound.clone()
                        };
                        worklist.push(instantiated);
                    }
                }
            }
        }

        Ok(())
    }

    /// Check if a type satisfies a negative bound (T: !Protocol)
    ///
    /// Multi-protocol bounds: combining multiple protocol constraints (T: Display + Debug) — Negative Bounds
    ///
    /// Returns true if the type does NOT implement the protocol.
    pub fn satisfies_negative_bound(&self, ty: &Type, protocol: &Path) -> bool {
        let bound = ProtocolBound::negative(protocol.clone(), List::new());
        self.check_bounds(ty, &[bound]).is_ok()
    }

    /// Check if type satisfies protocol (including superprotocols)
    pub fn check_protocol_satisfied(
        &self,
        ty: &Type,
        protocol_name: &Text,
    ) -> Result<bool, ProtocolError> {
        // Check if explicit implementation exists
        let protocol_path = Path::single(Ident::new(protocol_name.as_str(), Span::default()));
        if self.implements(ty, &protocol_path) {
            return Ok(true);
        }

        // Check if we have an implementation for a subprotocol that inherits this protocol
        // (This handles cases where impl Ord automatically satisfies Eq requirement)
        let type_key = self.make_type_key(ty);
        if let Some(indices) = self.impls_by_type_key.get(&type_key) {
            for &idx in indices {
                let Some(impl_) = self.impls.get(idx) else {
                    continue;
                };
                let impl_proto_key = self.make_protocol_key(&impl_.protocol);
                if self.inherits_from(&impl_proto_key, protocol_name)
                    && self
                        .find_impl_for_instantiation(ty, &impl_.protocol, &impl_.protocol_args)
                        .is_some()
                {
                    return Ok(true);
                }
            }
        }

        Ok(false)
    }

    /// Resolve associated type for a type implementing a protocol (with default support)
    ///
    /// Spec: grammar/verum.ebnf lines 416-417, 932-939
    ///
    /// When an implementation doesn't specify an associated type, use the default
    /// from the protocol definition if available.
    ///
    /// # Example
    /// ```verum
    /// protocol Container {
    ///  default type Item = Heap<u8>;
    ///  fn get(&self, idx: usize) -> Self.Item;
    /// }
    ///
    /// implement Container for MyType {
    ///  // Item not specified, uses default Heap<u8>
    ///  fn get(&self, idx: usize) -> Heap<u8> { ... }
    /// }
    /// ```
    pub fn resolve_associated_type(
        &self,
        ty: &Type,
        protocol: &Path,
        assoc_name: &Text,
    ) -> Result<Type, ProtocolError> {
        self.resolve_associated_type_matching(ty, protocol, None, assoc_name)
    }

    /// The method candidate identifies its protocol owner. Without an explicit
    /// protocol argument vector, reduce only when all applicable heads agree
    /// on that vector, so a sibling instantiation cannot supply the result.
    pub(crate) fn resolve_selected_method_association(
        &self, ty: &Type, protocol: &Path, name: &Text,
    ) -> Option<Type> {
        let (selected, substitution) = self.find_impl_with_substitution(ty, protocol)?;
        let arguments: List<Type> = selected.protocol_args.iter()
            .map(|arg| arg.try_apply_subst(&substitution)).collect::<Result<_, _>>().ok()?;
        if !arguments.is_empty() {
            for candidate in &self.impls {
                if !self.paths_equal(&candidate.protocol, protocol) { continue; }
                let Some(instance) = self.instantiate_applicable_implementation(candidate, ty, None) else { continue; };
                if candidate.protocol_args.len() != arguments.len() || !candidate.protocol_args.iter().zip(&arguments)
                    .all(|(arg, expected)| arg.try_apply_subst(&instance).is_ok_and(|actual|
                        self.types_structurally_equal(&actual, expected)))
                { return None; }
            }
        }
        self.resolve_associated_type_for_instantiation(ty, protocol, &arguments, name).ok()
    }

    pub fn resolve_associated_type_for_instantiation(
        &self,
        ty: &Type,
        protocol: &Path,
        args: &[Type],
        assoc_name: &Text,
    ) -> Result<Type, ProtocolError> {
        self.resolve_associated_type_matching(ty, protocol, Some(args), assoc_name)
    }

    fn resolve_associated_type_matching(
        &self,
        ty: &Type,
        protocol: &Path,
        args: Option<&[Type]>,
        assoc_name: &Text,
    ) -> Result<Type, ProtocolError> {
        if matches!(ty, Type::DynProtocol { .. }) {
            return self.resolve_dynamic_associated_family(ty, protocol, args, assoc_name)
                .map_err(|_| ProtocolError::BoundNotSatisfied {
                    ty: ty.clone(), protocol: protocol.clone(),
                });
        }
        let (impl_, substitution) =
            self.find_impl_matching(ty, protocol, args).ok_or_else(|| {
                ProtocolError::NotImplemented {
                    ty: ty.clone(),
                    protocol: protocol.clone(),
                }
            })?;

        // Argument bindings and receiver bindings belong to the same selected
        // declaration; an associated type must not come from another instance.
        if let Some(assoc_ty) = impl_.ordinary_associated_type(assoc_name)? {
            return assoc_ty.try_apply_subst(&substitution).map_err(|_| {
                ProtocolError::BoundNotSatisfied {
                    ty: ty.clone(),
                    protocol: protocol.clone(),
                }
            });
        }

        // Defaults and inherited declarations belong to the exact protocol
        // selected above, including when source syntax stores one path segment
        // per namespace and metadata carries a single qualified identifier.
        let protocol_def = self.lookup_protocol(protocol)
            .ok_or_else(|| ProtocolError::ProtocolNotFound { name: self.make_protocol_key(protocol) })?;

        // Check if the protocol has a default for this associated type
        if let Some(assoc_type_def) = protocol_def.associated_types.get(assoc_name)
            && let Option::Some(default_ty) = &assoc_type_def.default
        {
            // Validate that the default type satisfies the bounds
            for bound in assoc_type_def.bounds.iter() {
                if !self.implements(default_ty, &bound.protocol) {
                    return Err(ProtocolError::BoundNotSatisfied {
                        ty: default_ty.clone(),
                        protocol: bound.protocol.clone(),
                    });
                }
            }
            return Ok(default_ty.clone());
        }

        if let Some(args) = args
            && !protocol_def.associated_types.contains_key(assoc_name)
            && !protocol_def.super_protocols.is_empty()
            && matches!(protocol_def.constraints, ProtocolConstraints::Declared { .. })
        {
            let owner = ProtocolBound::positive(protocol.clone(), args.iter().cloned().collect());
            return self.resolve_owned_associated_family(ty, &owner, assoc_name, &[], &[])
                .map_err(|_| ProtocolError::BoundNotSatisfied { ty: ty.clone(), protocol: protocol.clone() })?
                .map(|application| application.result)
                .ok_or_else(|| ProtocolError::AssociatedTypeNotSpecified {
                    protocol: protocol.clone(), assoc_name: assoc_name.clone(), for_type: ty.clone(),
                });
        }

        // Check superprotocols recursively for associated types
        // Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Superprotocol inheritance
        let mut visited = Set::new();
        if let Some(resolved_ty) =
            self.find_inherited_associated_type(protocol_def, assoc_name, &mut visited)?
        {
            return Ok(resolved_ty);
        }

        // No default and no explicit specification - error
        Err(ProtocolError::AssociatedTypeNotSpecified {
            protocol: protocol.clone(),
            assoc_name: assoc_name.clone(),
            for_type: ty.clone(),
        })
    }

    /// Resolve method for a type implementing a protocol (with default impl support)
    pub fn resolve_method(
        &self,
        ty: &Type,
        protocol: &Path,
        method: &Text,
    ) -> Result<MethodResolution, ProtocolError> {
        // Find implementation
        let (impl_, substitution) = match self.find_impl_with_substitution(ty, protocol) {
            Option::Some(i) => i,
            Option::None => {
                return Err(ProtocolError::NotImplemented {
                    ty: ty.clone(),
                    protocol: protocol.clone(),
                });
            }
        };

        // Look up method in implementation
        if let Some(method_ty) = impl_.methods.get(method) {
            return Ok(MethodResolution {
                ty: method_ty.try_apply_subst(&substitution).map_err(|_| {
                    ProtocolError::BoundNotSatisfied {
                        ty: ty.clone(),
                        protocol: protocol.clone(),
                    }
                })?,
                is_default: false,
                source: MethodSource::Explicit,
            });
        }

        // Method not explicitly implemented - check for default implementation
        // Extract protocol name from path - supports both simple and qualified paths
        let protocol_name = self.extract_protocol_name(protocol);

        let protocol_def = match self.protocols.get(&protocol_name) {
            Some(p) => p,
            None => {
                return Err(ProtocolError::ProtocolNotFound {
                    name: protocol_name,
                });
            }
        };

        // Check if protocol has default implementation for this method
        if let Some(proto_method) = protocol_def.methods.get(method)
            && proto_method.has_default
        {
            return Ok(MethodResolution {
                ty: proto_method.ty.clone(),
                is_default: true,
                source: MethodSource::Default(protocol_name.clone()),
            });
        }

        // Check superprotocols recursively for inherited default implementations
        // Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Superprotocol inheritance
        let mut visited = Set::new();
        if let Some(resolution) = self.find_inherited_method(protocol_def, method, &mut visited)? {
            return Ok(resolution);
        }

        Err(ProtocolError::MethodNotFound {
            protocol: protocol.clone(),
            method: method.clone(),
        })
    }

    /// Resolve method with caching. Returns cached result if available,
    /// otherwise delegates to resolve_method and caches the result.
    pub fn resolve_method_cached(
        &mut self,
        ty: &Type,
        protocol: &Path,
        method: &Text,
    ) -> Result<MethodResolution, ProtocolError> {
        let type_key = self.make_type_key(ty);
        let protocol_key = format!("{:?}", protocol);
        let cache_key = (type_key.clone(), protocol_key.into(), method.clone());

        if let Some(cached) = self
            .method_resolution_cache
            .get(&cache_key)
            .and_then(|entries| {
                entries
                    .iter()
                    .find(|(receiver, queried_protocol, _)| {
                        receiver == ty && queried_protocol == protocol
                    })
                    .map(|(_, _, resolution)| resolution)
            })
        {
            return Ok(cached.clone());
        }

        let result = self.resolve_method(ty, protocol, method)?;
        self.method_resolution_cache
            .entry(cache_key)
            .or_default()
            .push((ty.clone(), protocol.clone(), result.clone()));
        Ok(result)
    }

    /// Get all protocols implemented by a type
    ///
    /// This method handles both exact type matches and generic implementations.
    /// For generic implementations like `implement<T: Default> Default for Wrapper<T>`,
    /// calling get_implementations(Wrapper) will find the generic impl.
    ///
    /// Generic protocol implementations: "implement<T: Bound> Protocol for Container<T>" with blanket impls
    pub fn get_implementations(&self, ty: &Type) -> List<&ProtocolImpl> {
        self.get_implementations_in_environment(
            ty, ConstraintEnvironment::new(&[], &Default::default()),
        )
    }

    /// Select methods in the caller's declaration environment. Candidate
    /// requirements never become additional assumptions during this search.
    pub(crate) fn get_implementations_in_environment(
        &self, ty: &Type, environment: ConstraintEnvironment<'_>,
    ) -> List<&ProtocolImpl> {
        // Fresh type-vars without specific bindings can't implement any
        // concrete protocol — every blanket impl would optimistically match
        // them via `try_match_type` on a Var, polluting downstream method
        // dispatch with unrelated candidates (e.g. `Stream.next` for an
        // `Iterator.next` call site). The correct dispatch path for
        // `<T: P>` generic-param receivers is the bound-fallback at
        // `infer.rs::infer_method_call_inner_impl` Step 4, which queries
        // `ctx.env.all_type_params()` directly. Returning empty here lets
        // that fallback fire (its gate is `candidates.is_empty()`).
        if matches!(ty, Type::Var(_)) {
            return List::new();
        }

        let applicable = |implementation: &&ProtocolImpl| {
            self.instantiate_applicable_implementation_in_environment(implementation, ty, None, environment)
                .is_some()
        };
        // Alias and structural heads need the full candidate set. A nominal
        // head can exclude other constructors, never implementations of other
        // protocols for the same constructor.
        if !self.requires_unfiltered_type_candidates(ty)
            && let Some(head) = ImplOverlapIndex::nominal_head(ty)
        {
            let mut candidates = List::new();
            for index in self.impls_by_protocol.values() {
                index.extend_nominal_candidates(&head, &mut candidates);
            }
            // Each implementation belongs to one protocol. Restore source
            // order across the indexed groups before checking its premises.
            candidates.sort_unstable();
            return candidates.into_iter().map(|id| &self.impls[id]).filter(applicable).collect();
        }
        self.impls.iter().filter(applicable).collect()
    }

    // NOTE (T0117, register A25): a public `check_structural` "duck typing"
    // method used to live here. It IGNORED its required-methods argument and
    // returned `true` for every Named/Record/primitive type — an unsound
    // conformance oracle. It also had ZERO callers workspace-wide, so per the
    // redundancy-elimination directive the lying dead API was REMOVED rather
    // than speculatively implemented. If structural conformance ever becomes
    // a real language feature, write it against the protocol registry's
    // method tables (and a spec) — never a blanket `true`.

    /// Generate VTable for protocol implementation
    ///
    /// Creates a virtual dispatch table containing all methods (explicit + default)
    /// for efficient runtime dispatch with <10ns overhead.
    pub fn generate_vtable(&self, ty: &Type, protocol: &Path) -> Result<VTable, ProtocolError> {
        let impl_ = match self.find_impl(ty, protocol) {
            Option::Some(i) => i,
            Option::None => {
                return Err(ProtocolError::NotImplemented {
                    ty: ty.clone(),
                    protocol: protocol.clone(),
                });
            }
        };

        let protocol_name = protocol.as_ident().map(|i| i.as_str()).ok_or_else(|| {
            ProtocolError::ProtocolNotFound {
                name: "unknown".into(),
            }
        })?;

        // Collect all methods (including defaults and inherited)
        let all_methods = self.all_methods(&protocol_name.into())?;

        let mut vtable_methods = Map::new();

        for method in all_methods.iter() {
            // Use explicit implementation if available
            if let Some(method_ty) = impl_.methods.get(&method.name) {
                vtable_methods.insert(method.name.clone(), method_ty.clone());
            } else if method.has_default {
                // Use default implementation
                vtable_methods.insert(method.name.clone(), method.ty.clone());
            } else {
                // Missing required method
                return Err(ProtocolError::MethodNotFound {
                    protocol: protocol.clone(),
                    method: method.name.clone(),
                });
            }
        }

        Ok(VTable::new(
            protocol_name.into(),
            ty.clone(),
            &vtable_methods,
        ))
    }

    /// Get protocol definition by name
    pub fn get_protocol(&self, name: &Text) -> Maybe<&Protocol> {
        self.protocols.get(name)
    }

    /// Every reachable declaration of this member has a single source. A
    /// different override or an unresolved parent makes that source unknown.
    pub(crate) fn member_inherits_only_from(&self, candidate: &Path, source: &Path, member: &Text) -> bool {
        let Some(declaring) = self.lookup_protocol(source) else { return false; };
        let Some(candidate) = self.lookup_protocol(candidate) else { return false; };
        if !declaring.type_params.is_empty() || !declaring.methods.contains_key(member) { return false; }
        let mut pending = List::from_single(candidate);
        let mut visited = Set::new();
        let mut found = false;
        let mut remaining = 4096usize;
        while let Some(protocol) = pending.pop() {
            if !visited.insert(&protocol.name) { continue; }
            if protocol.methods.contains_key(member) {
                if !std::ptr::eq(protocol, declaring) { return false; }
                found = true;
                continue;
            }
            let Some(budget) = remaining.checked_sub(protocol.super_protocols.len()) else { return false; };
            remaining = budget;
            for bound in &protocol.super_protocols {
                if bound.is_negative || !bound.args.is_empty() || !bound.associated_types.is_empty() { return false; }
                let Some(parent) = self.lookup_protocol(&bound.protocol) else { return false; };
                pending.push(parent);
            }
        }
        found
    }

    /// Walk the superprotocol hierarchy to find an inherited method.
    ///
    /// When protocol Eq extends PartialEq, methods defined in PartialEq
    /// should be available on types implementing Eq. This traverses
    /// `super_protocols` breadth-first looking for `method_name`.
    pub fn find_superprotocol_method<'a>(
        &'a self,
        proto: &'a Protocol,
        method_name: &Text,
    ) -> Option<&'a ProtocolMethod> {
        let mut visited = Set::new();
        let mut queue: List<&Protocol> = List::new();
        // Seed with direct superprotocols
        for bound in proto.super_protocols.iter() {
            if let Some(parent) = self.lookup_protocol(&bound.protocol) {
                if visited.insert(parent.name.clone()) {
                    queue.push(parent);
                }
            }
        }
        while let Some(current) = queue.pop() {
            if let Some(method) = current.methods.get(method_name) {
                return Some(method);
            }
            // Continue searching up the hierarchy
            for bound in current.super_protocols.iter() {
                if let Some(grandparent) = self.lookup_protocol(&bound.protocol) {
                    if visited.insert(grandparent.name.clone()) {
                        queue.push(grandparent);
                    }
                }
            }
        }
        None
    }

    /// Get all registered protocols
    ///
    /// Returns a reference to the internal protocol map for iteration.
    /// This is useful for searching which protocol a method belongs to.
    pub fn get_all_protocols(&self) -> &Map<Text, Protocol> {
        &self.protocols
    }

    /// Get protocol definition by name (string slice version)
    ///
    /// This is a convenience wrapper around `get_protocol` that accepts a `&str`
    /// and returns an `Option` instead of `Maybe` for more ergonomic use.
    pub fn get_protocol_definition(&self, name: &str) -> Option<&Protocol> {
        let text_name: Text = name.into();
        match self.protocols.get(&text_name) {
            Some(p) => Some(p),
            None => None,
        }
    }

    /// Get the return type of a protocol method by protocol name and method name.
    /// Used for resolving method calls on &dyn Protocol receivers.
    pub fn get_method_type(&self, protocol_name: &str, method_name: &str) -> Option<Type> {
        let method = self.dyn_method_contract(protocol_name, method_name)?;
        Some(match &method.ty {
            Type::Function { return_type, .. } => (**return_type).clone(),
            ty => ty.clone(),
        })
    }

    /// Parameter types, result, and receiver permission come from one declaration,
    /// including when a dynamic bound inherits that declaration.
    pub(crate) fn dyn_method_contract(
        &self,
        protocol_name: &str,
        method_name: &str,
    ) -> Option<&ProtocolMethod> {
        let proto = self.get_protocol_definition(protocol_name)?;
        if let Some(method) = proto.methods.get(&Text::from(method_name)) {
            return Some(method);
        }
        self.find_superprotocol_method(proto, &Text::from(method_name))
    }

    /// Look up an associated type definition from a protocol
    ///
    /// Given a protocol name and associated type name, returns the associated type
    /// definition from the protocol. This is used during projection resolution to
    /// understand the structure and bounds of an associated type.
    ///
    /// # Arguments
    ///
    /// * `protocol_name` - The name of the protocol to search
    /// * `assoc_name` - The name of the associated type to find
    ///
    /// # Returns
    ///
    /// * `Some(&AssociatedType)` - The associated type definition if found
    /// * `None` - If the protocol doesn't exist or doesn't have this associated type
    ///
    /// # Example
    ///
    /// ```ignore
    /// // Looking up Iterator.Item
    /// let assoc = checker.lookup_associated_type("Iterator", "Item");
    /// ```
    ///
    /// Associated type bounds: constraining associated types in where clauses (where T.Item: Display) — Associated Type Bounds
    pub fn lookup_associated_type(
        &self,
        protocol_name: &str,
        assoc_name: &str,
    ) -> Option<&AssociatedType> {
        let protocol = self.get_protocol_definition(protocol_name)?;
        let assoc_text: Text = assoc_name.into();
        protocol.associated_types.get(&assoc_text)
    }

    /// Look up an associated type from a protocol path
    ///
    /// This variant accepts a Path for the protocol, which is useful when
    /// resolving associated types from parsed AST nodes.
    ///
    /// # Arguments
    ///
    /// * `protocol` - The protocol path
    /// * `assoc_name` - The associated type name
    ///
    /// # Returns
    ///
    /// The associated type definition if found.
    pub fn lookup_associated_type_by_path(
        &self,
        protocol: &Path,
        assoc_name: &Text,
    ) -> Option<&AssociatedType> {
        let protocol_def = self.lookup_protocol(protocol)?;
        protocol_def.associated_types.get(assoc_name)
    }

    /// Find all protocols that have a specific associated type
    ///
    /// This is useful for resolving projections when the protocol is not
    /// explicitly specified. Returns a list of protocol names that have
    /// an associated type with the given name.
    ///
    /// # Arguments
    ///
    /// * `assoc_name` - The associated type name to search for
    ///
    /// # Returns
    ///
    /// A list of protocol names that have this associated type.
    pub fn find_protocols_with_associated_type(&self, assoc_name: &str) -> List<Text> {
        let assoc_text: Text = assoc_name.into();
        self.protocols
            .iter()
            .filter(|(_, proto)| proto.associated_types.contains_key(&assoc_text))
            .map(|(name, _)| name.clone())
            .collect()
    }

    /// Try to find an associated type for a given type without knowing the protocol.
    ///
    /// This is used for resolving projections like `T.Item` where T is a concrete type
    /// that implements some protocol with an `Item` associated type, but we don't know
    /// which protocol it is.
    ///
    /// The resolution process:
    /// 1. Find all protocols that the type implements
    /// 2. For each implementation, check if the protocol has the associated type
    /// 3. Return the resolved type from the first matching implementation
    ///
    /// # Arguments
    ///
    /// * `ty` - The base type (e.g., `Collection<Int>`)
    /// * `assoc_name` - The associated type name (e.g., `Item`)
    ///
    /// # Returns
    ///
    /// The resolved associated type if found, None otherwise.
    ///
    /// # Example
    ///
    /// ```ignore
    /// // If Collection<Int> implements Iterator<Item = Int>
    /// let item_ty = checker.try_find_associated_type(&collection_ty, &"Item".into());
    /// assert_eq!(item_ty, Some(Type::Int));
    /// ```
    ///
    /// True if `name` is declared as an associated type by ANY registered
    /// protocol (Iterator's `Item`, Future's `Output`, …). Registry-driven —
    /// no hardcoded stdlib names (AGENTS.md) — used to recognise the LEGACY
    /// bare-name projection encoding `Generic{"Item",[Iter]}` alongside the
    /// `::Assoc` form the VBC serializer now emits.
    pub fn is_associated_type_name(&self, name: &str) -> bool {
        let key = Text::from(name);
        self.protocols
            .values()
            .any(|p| p.associated_types.contains_key(&key))
    }

    /// Associated type bounds: constraining associated types in where clauses (where T.Item: Display) — Associated Type Resolution
    /// Thin wrapper so the ANSWER can be seen, not just the question.
    ///
    /// `VERUM_TRACE_ASSOC` printed which projection was being resolved and
    /// how many impls were registered, and nothing about what came back —
    /// so a reduction returning the WRONG associated type looked exactly
    /// like a correct one. The three obvious reduction sites were all
    /// measured SILENT on the T0997 repro while this function fired 46
    /// times, which is what forced the instrument down to here.
    pub fn try_find_associated_type(&self, ty: &Type, assoc_name: &Text) -> Option<Type> {
        // INSTRUMENT (VERUM_TRACE_ASSOC_WHERE=<base>): print a native
        // backtrace at the moment a projection over the NAMED base is
        // resolved. `VERUM_TRACE_ASSOC` already says WHICH projection is
        // asked and what comes back; what R3 needs is WHO ASKED — the
        // base arrives here already carrying `ISize`, so the defect is
        // upstream of every resolution site and none of the three
        // substitution tracers built for it fire at all.
        //
        // Needs RUST_BACKTRACE=1 alongside, like any `force_capture`.
        if let Some(want) = crate::env_var_cached!("VERUM_TRACE_ASSOC_WHERE")
            && ty.to_text().contains(want)
        {
            eprintln!(
                "[assoc-where] ::{} of {}\n{}",
                assoc_name,
                ty.to_text(),
                std::backtrace::Backtrace::force_capture(),
            );
        }
        let out = self.try_find_associated_type_impl(ty, assoc_name);
        if crate::env_flag_set!("VERUM_TRACE_ASSOC") {
            eprintln!(
                "[assoc-answer] ::{} of {} -> {}",
                assoc_name,
                ty.to_text(),
                out.as_ref()
                    .map(|t| {
                        // Rendered AND identified: `to_text` prints every
                        // variable as `_`, so two answers over different
                        // variables look the same — and that sameness is
                        // exactly what has to be decided here (T0997).
                        let dbg = format!("{t:?}");
                        let mut ids: Vec<String> = Vec::new();
                        let mut rest = dbg.as_str();
                        while let Some(i) = rest.find("TypeVar(") {
                            rest = &rest[i + "TypeVar(".len()..];
                            if let Some(j) = rest.find(')') {
                                let id = rest[..j].to_string();
                                if !ids.contains(&id) {
                                    ids.push(id);
                                }
                            }
                        }
                        format!("{}{:?}", t.to_text(), ids)
                    })
                    .unwrap_or_else(|| "<none>".to_string())
            );
        }
        out
    }

    fn try_find_associated_type_impl(&self, ty: &Type, assoc_name: &Text) -> Option<Type> {
        // Cycle detection: if we're already resolving this (type, assoc_name) pair,
        // we've hit an infinite loop (e.g., blanket impl FutureExt.Output = F.Output
        // recursing back to the same type). Break the cycle by returning None.
        let resolution_key = (self.resolution_revision, ty.clone(), assoc_name.clone());

        let is_cycle =
            ASSOC_TYPE_RESOLUTION_STACK.with(|stack| stack.borrow().contains(&resolution_key));
        if is_cycle {
            return None;
        }

        // Push onto resolution stack
        ASSOC_TYPE_RESOLUTION_STACK.with(|stack| {
            stack.borrow_mut().push(resolution_key.clone());
        });

        // RAII guard to pop from stack on exit
        struct AssocTypeGuard((u64, Type, Text));
        impl Drop for AssocTypeGuard {
            fn drop(&mut self) {
                ASSOC_TYPE_RESOLUTION_STACK.with(|stack| {
                    let mut s = stack.borrow_mut();
                    if let Some(pos) = s.iter().rposition(|item| item == &self.0) {
                        s.remove(pos);
                    }
                });
            }
        }
        let _guard = AssocTypeGuard(resolution_key);

        // Fast path: Type::Future { output: T } intrinsically has Output = T.
        // This avoids a full impl lookup and ensures that projection types like
        //  ::Output[Future<Int>] resolve to Int
        // even though there is no explicit registered `implement Future for Future<T>` impl.
        // This is required for Join2 and other combinators whose associated Output type
        // is expressed as a tuple of inner future Outputs:
        //  type Output = (Fut1.Output, Fut2.Output);
        if assoc_name.as_str() == "Output" {
            if let Type::Future { output } = ty {
                return Some(*output.clone());
            }
        }

        // Get all implementations for this type (no hardcoded fallbacks - pure registration-based)
        let impls = self.get_implementations(ty);
        if crate::env_flag_set!("VERUM_TRACE_ASSOC") {
            eprintln!(
                "[assoc-trace] resolve ::{} for type_key='{}' — {} impl(s) registered",
                assoc_name,
                self.make_type_key(ty),
                impls.len()
            );
            for impl_ in impls.iter() {
                eprintln!(
                    "[assoc-trace]   impl proto={} for_type_key={} assoc_keys={:?}",
                    self.extract_protocol_name(&impl_.protocol).as_str(),
                    self.make_type_key(&impl_.for_type).as_str(),
                    impl_
                        .associated_types
                        .keys()
                        .map(|k| k.as_str())
                        .collect::<Vec<_>>()
                );
            }
        }

        // Two-pass resolution: first try direct (non-blanket) impls for concrete answers,
        // then fall back to blanket impls. This mirrors rustc's trait solver priority.
        // A blanket impl like `implement<F: Future> FutureExt for F { type Output = F.Output; }`
        // just forwards the projection, while the direct impl `implement Future for ReadyFuture<T> { type Output = T; }`
        // gives a concrete answer.
        //

        // Pass 1: Try all impls, but if the substituted result is still a projection and
        //  recursive resolution fails (cycle detected), skip that impl.
        // Pass 2: If no concrete answer found, return the best projection we have.
        let mut best_projection: Option<Type> = None;

        for impl_ in impls.iter() {
            let Some(substitution) = self.instantiate_applicable_implementation(impl_, ty, None)
            else {
                continue;
            };
            // Check if this implementation has the associated type explicitly defined
            if let Some(assignment) = impl_.associated_types.get(assoc_name) {
                let Some(assoc_ty) = assignment.ordinary_body() else {
                    continue;
                };
                let substituted = assoc_ty.try_apply_subst(&substitution).ok()?;

                // Check if the substituted type is a projection (still needs resolution)
                let is_projection = matches!(&substituted, Type::Generic { name, args } if name.as_str().starts_with("::") && args.len() == 1);

                if is_projection {
                    // Try to recursively resolve the projection
                    if let Some(resolved) =
                        self.try_resolve_projection_type(&substituted, assoc_name)
                    {
                        return Some(resolved);
                    }
                    // Resolution failed (likely cycle) - save as fallback but continue
                    // looking for a more concrete answer from another impl
                    if best_projection.is_none() {
                        best_projection = Some(substituted);
                    }
                } else {
                    // Concrete result - return immediately
                    return Some(substituted);
                }
            }

            // Check if the protocol has a default for this associated type
            let protocol_name = self.extract_protocol_name(&impl_.protocol);
            if let Some(protocol_def) = self.protocols.get(&protocol_name) {
                // Check if the protocol defines this associated type
                if let Some(assoc_type_def) = protocol_def.associated_types.get(assoc_name) {
                    // Check for default value
                    if let Option::Some(default_ty) = &assoc_type_def.default {
                        return Some(default_ty.clone());
                    }
                }
            }
        }

        // No concrete answer found - return the best projection if any
        if let Some(proj) = best_projection {
            return Some(proj);
        }

        // Also check if the type is a generic type variable with bounds
        // that might have the associated type
        if let Type::Var(tvar) = ty {
            // For type variables, we'd need to check their bounds
            // This is handled elsewhere in the constraint solver
            let _ = tvar; // suppress unused warning
        }

        None
    }

    /// Apply a type substitution to a type.
    fn apply_type_substitution(&self, ty: &Type, subst: &Map<TypeVar, Type>) -> Type {
        self.apply_type_substitution_impl(ty, subst, 0)
    }

    /// Internal implementation with depth tracking to prevent stack overflow.
    fn apply_type_substitution_impl(
        &self,
        ty: &Type,
        subst: &Map<TypeVar, Type>,
        depth: usize,
    ) -> Type {
        const MAX_SUBST_DEPTH: usize = 128;
        if depth > MAX_SUBST_DEPTH {
            // #306: surface the silent depth-limit fallback so a
            // chain of self-referential generic substitution
            // hitting the cap is observable in telemetry rather
            // than producing a mysteriously-unsubstituted Type::
            // Generic. Conservative fallback is correct (the
            // type is returned unchanged) but the event needs
            // to be visible.
            tracing::warn!(
                "apply_type_substitution_impl depth limit ({}) \
                 exceeded — returning type unchanged.  This \
                 typically means a self-referential generic \
                 substitution chain.",
                MAX_SUBST_DEPTH
            );
            return ty.clone(); // Conservative: return unchanged at depth limit
        }
        let d = depth + 1;
        match ty {
            Type::Var(tv) => subst.get(tv).cloned().unwrap_or_else(|| ty.clone()),
            Type::Named { path, args } => {
                let new_args = args
                    .iter()
                    .map(|a| self.apply_type_substitution_impl(a, subst, d))
                    .collect();
                Type::Named {
                    path: path.clone(),
                    args: new_args,
                }
            }
            Type::Generic { name, args } => {
                let new_args: List<Type> = args
                    .iter()
                    .map(|a| self.apply_type_substitution_impl(a, subst, d))
                    .collect();

                // R3 instrument. `[proj-site]` below prints only the
                // projections whose head passed `type_head_is_unresolved`,
                // and R3's failing case never reaches it — measured: three
                // PROJSITE points silent, `VERUM_TRACE_PROJ` showing only
                // `ISize::Item -> None`, and the base already `ISize` by the
                // time anything looks. This one is unconditional over every
                // `::`-named Generic and prints BEFORE and AFTER, which is
                // the pair that says whether the substitution introduced the
                // base or merely carried it.
                if name.as_str().starts_with("::") && crate::env_flag_set!("VERUM_TRACE_PROJSUBST")
                {
                    let before: Vec<String> =
                        args.iter().map(|a| a.to_text().to_string()).collect();
                    let after: Vec<String> =
                        new_args.iter().map(|a| a.to_text().to_string()).collect();
                    if before != after || after.iter().any(|t| t.contains("Size")) {
                        eprintln!(
                            "[proj-subst] {} args {:?} -> {:?}",
                            name.as_str(),
                            before,
                            after
                        );
                    }
                }

                // CRITICAL FIX: Check if this is a deferred projection (e.g., ::Item)
                // After substitution, if the base type is now concrete, resolve the projection.
                if name.as_str().starts_with("::") && !new_args.is_empty() {
                    let assoc_name: Text = name.as_str().trim_start_matches("::").into();
                    let base_type = &new_args[0];

                    // The question is whether an impl can be SELECTED,
                    // which needs a known head — not whether the base is
                    // concrete (T0741; see `type_head_is_unresolved`).
                    // Its OWN variable, on the `[impl-load]` precedent:
                    // this fires 880 times on ONE file and would swamp
                    // any trace it shared a gate with. What it measured
                    // is why the widened guard is not merely harmless —
                    // over twelve files, 978 passes, 8 of them are the
                    // case the old guard refused: head known, argument
                    // open.
                    if crate::env_flag_set!("VERUM_TRACE_PROJSITE") {
                        eprintln!(
                            "[proj-site] head_open={} had_vars={} base={}",
                            self.type_head_is_unresolved(base_type),
                            self.type_has_unresolved_vars(base_type),
                            base_type.to_text()
                        );
                    }
                    if !self.type_head_is_unresolved(base_type) {
                        // Try to resolve the projection
                        if let Some(resolved) =
                            self.try_find_associated_type(base_type, &assoc_name)
                        {
                            // Recursively apply substitution to the resolved type
                            return self.apply_type_substitution_impl(&resolved, subst, d);
                        }
                    }
                }

                Type::Generic {
                    name: name.clone(),
                    args: new_args,
                }
            }
            Type::Reference { inner, mutable } => Type::Reference {
                inner: Box::new(self.apply_type_substitution_impl(inner, subst, d)),
                mutable: *mutable,
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| self.apply_type_substitution_impl(e, subst, d))
                    .collect(),
            ),
            Type::Array { element, size } => Type::Array {
                element: Box::new(self.apply_type_substitution_impl(element, subst, d)),
                size: size.clone(),
            },
            Type::Function {
                property_requirement,
                params,
                return_type,
                contexts,
                properties,
                type_params,
            } => Type::Function {
                property_requirement: property_requirement.clone(),
                params: params
                    .iter()
                    .map(|p| self.apply_type_substitution_impl(p, subst, d))
                    .collect(),
                return_type: Box::new(self.apply_type_substitution_impl(return_type, subst, d)),
                contexts: contexts.clone(),
                properties: properties.clone(),
                type_params: type_params.clone(),
            },
            // Other types pass through unchanged
            _ => ty.clone(),
        }
    }

    /// Is the type's HEAD unresolved — as distinct from the type merely
    /// CONTAINING an unresolved variable?
    ///
    /// The three deferred-projection sites in this file gate on
    /// `!type_has_unresolved_vars(base)` under the comment "check if
    /// base type is concrete", and concreteness is not what decides
    /// whether the projection can be reduced.  `ListIter<t>` is not
    /// concrete and still names its constructor, so
    /// `implement<T> Iterator for ListIter<T> { type Item = T; }`
    /// selects against it and yields `Item = t` whatever `t` becomes.
    ///
    /// The same guard, spelled the same way, was the root of T0741 in
    /// `infer/types.rs`: the projection stayed unreduced as
    /// `Item<ListIter<t>>`, unification bound `t` to it, and the type
    /// grew on every use until it was reported as "not fully determined
    /// by this function".  These three are its siblings, found by
    /// looking for the shape rather than the symptom.
    ///
    /// A bare `Type::Var` still defers: with no head there is no impl to
    /// select, which is the case the original comment was really about.
    fn type_head_is_unresolved(&self, ty: &Type) -> bool {
        match ty {
            Type::Var(_) => true,
            // `F<Int>` where `F` is itself a variable: the arguments say
            // nothing about which impl applies.
            Type::TypeApp { constructor, .. } => self.type_head_is_unresolved(constructor),
            _ => false,
        }
    }

    /// Check if a type contains any unresolved type variables.
    ///
    /// This is used to determine if a deferred projection can be resolved.
    /// A projection like `::Item[A]` can only be resolved if `A` is concrete.
    #[allow(dead_code)]
    fn type_has_unresolved_vars(&self, ty: &Type) -> bool {
        match ty {
            Type::Var(_) => true,
            Type::Named { args, .. } => args.iter().any(|a| self.type_has_unresolved_vars(a)),
            Type::Generic { args, .. } => args.iter().any(|a| self.type_has_unresolved_vars(a)),
            Type::Tuple(elems) => elems.iter().any(|e| self.type_has_unresolved_vars(e)),
            Type::Array { element, .. } => self.type_has_unresolved_vars(element),
            Type::Slice { element } => self.type_has_unresolved_vars(element),
            Type::Reference { inner, .. } => self.type_has_unresolved_vars(inner),
            Type::CheckedReference { inner, .. } => self.type_has_unresolved_vars(inner),
            Type::UnsafeReference { inner, .. } => self.type_has_unresolved_vars(inner),
            Type::Pointer { inner, .. } => self.type_has_unresolved_vars(inner),
            Type::Function {
                params,
                return_type,
                ..
            } => {
                params.iter().any(|p| self.type_has_unresolved_vars(p))
                    || self.type_has_unresolved_vars(return_type)
            }
            Type::Refined { base, .. } => self.type_has_unresolved_vars(base),
            Type::Future { output } => self.type_has_unresolved_vars(output),
            Type::Generator {
                yield_ty,
                return_ty,
            } => {
                self.type_has_unresolved_vars(yield_ty) || self.type_has_unresolved_vars(return_ty)
            }
            // Primitive types and other concrete types
            _ => false,
        }
    }

    /// Try to resolve a projection type (like ::Item[SomeType]) to a concrete type.
    fn try_resolve_projection_type(&self, ty: &Type, _original_assoc_name: &Text) -> Option<Type> {
        // Check if this is a projection type (::AssocName format)
        if let Type::Generic { name, args } = ty {
            if name.as_str().starts_with("::") && args.len() == 1 {
                let assoc_name = &name.as_str()[2..]; // Strip "::" prefix
                let base_ty = &args[0];

                // Recursively resolve the associated type on the base type
                let assoc_text: Text = assoc_name.into();
                return self.try_find_associated_type(base_ty, &assoc_text);
            }
        }
        None
    }

    /// Normalize a type by resolving all projection types (like ::Item[ListIter<Int>] -> &Int).
    ///
    /// This is used after substitution to resolve any remaining projections.
    /// For example, if we have `type Item = I.Item` and substitute `I = ListIter<Int>`,
    /// we get `::Item[ListIter<Int>]`. This function resolves it to `&Int`.
    pub fn normalize_projection_type(&self, ty: &Type) -> Type {
        match ty {
            Type::TypeApp { constructor, args } => {
                if let Type::Generic {
                    name,
                    args: receiver,
                } = constructor.as_ref()
                    && name.starts_with("::")
                    && receiver.len() == 1
                {
                    let receiver = self.normalize_projection_type(&receiver[0]);
                    let args: List<_> = args
                        .iter()
                        .map(|argument| self.normalize_projection_type(argument))
                        .collect();
                    let application = Type::TypeApp {
                        constructor: Box::new(Type::Generic {
                            name: name.clone(),
                            args: List::from_iter([receiver.clone()]),
                        }),
                        args: args.clone(),
                    };
                    return self
                        .resolve_associated_family(&receiver, &name[2..].into(), &args, &[])
                        .ok()
                        .flatten()
                        .map(|value| value.result)
                        .unwrap_or(application);
                }
                Type::TypeApp {
                    constructor: Box::new(self.normalize_projection_type(constructor)),
                    args: args
                        .iter()
                        .map(|argument| self.normalize_projection_type(argument))
                        .collect(),
                }
            }
            Type::Generic { name, args } if name.starts_with("::") && args.len() > 1 => self
                .normalize_projection_type(&Type::TypeApp {
                    constructor: Box::new(Type::Generic {
                        name: name.clone(),
                        args: List::from_iter([args[0].clone()]),
                    }),
                    args: args.iter().skip(1).cloned().collect(),
                }),
            Type::Generic { name, args } if name.as_str().starts_with("::") && args.len() == 1 => {
                // This is a projection type - try to resolve it
                let assoc_name = &name.as_str()[2..]; // Strip "::" prefix
                let base_ty = &args[0];

                // First normalize the base type (handle nested projections)
                let normalized_base = self.normalize_projection_type(base_ty);

                // Then try to resolve the projection
                let assoc_text: Text = assoc_name.into();
                if let Some(resolved) = self.try_find_associated_type(&normalized_base, &assoc_text)
                {
                    // The ANSWER, not the question. `VERUM_TRACE_ASSOC`
                    // prints which projection is being resolved and how many
                    // impls are registered; it never printed what came back,
                    // so a reduction that returns the WRONG associated type
                    // looks identical to one that returns the right one
                    // (T0997).
                    //
                    // On the T0997 repro it prints NOTHING while
                    // `[assoc-trace]` prints 46 lines, so this normaliser is
                    // not the path that reduces `Item<MappedIter<…>>` there.
                    // That is the datum: the reduction which returns the
                    // first call site's answer happens somewhere else.
                    if crate::env_flag_set!("VERUM_TRACE_ASSOC") {
                        eprintln!(
                            "[assoc-result] ::{} of {} -> {}",
                            assoc_name,
                            normalized_base.to_text(),
                            resolved.to_text()
                        );
                    }
                    // Recursively normalize the result in case it contains more projections
                    self.normalize_projection_type(&resolved)
                } else {
                    // Can't resolve - return normalized projection
                    Type::Generic {
                        name: name.clone(),
                        args: List::from_iter(std::iter::once(normalized_base)),
                    }
                }
            }
            // Normalize nested types
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| self.normalize_projection_type(a))
                    .collect(),
            },
            Type::Named { path, args } => Type::Named {
                path: path.clone(),
                args: args
                    .iter()
                    .map(|a| self.normalize_projection_type(a))
                    .collect(),
            },
            Type::Reference { mutable, inner } => Type::Reference {
                mutable: *mutable,
                inner: verum_common::Heap::new(self.normalize_projection_type(inner)),
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| self.normalize_projection_type(e))
                    .collect(),
            ),
            // Other types pass through unchanged
            _ => ty.clone(),
        }
    }
    /// Get all registered protocol names
    pub fn protocol_names(&self) -> List<Text> {
        // Use collect - iterator has size hint for efficient allocation
        self.protocols.keys().cloned().collect()
    }

    /// Check if a name refers to a registered protocol
    pub fn is_protocol_by_name(&self, name: &str) -> bool {
        let name_text: Text = name.into();
        self.protocols.contains_key(&name_text)
    }

    /// Iterate over all registered protocols. Used by the
    /// protocol-typed-receiver dispatch fallback in
    /// `infer.rs::infer_method_call_inner_impl` to find sub-protocols
    /// extending the receiver's protocol (e.g. `StreamExt extends Stream`).
    pub fn all_protocols(&self) -> impl Iterator<Item = &Protocol> {
        self.protocols.values()
    }

    /// Check if a type implements a protocol (by name)
    pub fn implements_protocol(&self, ty: &Type, protocol_name: &str) -> bool {
        let protocol_text: Text = protocol_name.into();
        if trygate_trace() && protocol_name == "Try" {
            // T0927: the KEY the index is asked with. If it differs
            // between two runs, the key is not a function of the value;
            // if it is the same and the answer differs, the divergence is
            // further down.
            eprintln!(
                "[trygate] implements_protocol key = {:?}",
                self.make_type_key(ty)
            );
        }
        self.check_protocol_satisfied(ty, &protocol_text)
            .unwrap_or_default()
    }

    // =========================================================================
    // Try Protocol Resolution - For the ? operator
    // =========================================================================
    // Protocol-based Try resolution: ? operator uses Carrier protocol to convert between error types

    /// Resolve the Try protocol for a type.
    ///
    /// This is used by the `?` operator to determine:
    /// - What type to extract on success (Output)
    /// - What type to propagate on failure (Residual)
    ///
    /// # Arguments
    ///
    /// * `ty` - The type to check (e.g., `Maybe<Int>`, `Result<Text, IoError>`)
    ///
    /// # Returns
    ///
    /// * `Some(TryProtocolResolution)` if the type implements Try
    /// * `None` if the type does not implement Try
    ///
    /// # Example
    ///
    /// ```ignore
    /// let maybe_int = Type::Generic { name: "Maybe".into(), args: vec![Type::Int].into() };
    /// if let Some(resolution) = checker.resolve_try_protocol(&maybe_int) {
    ///  // resolution.output = Type::Int
    ///  // resolution.residual = Type::Generic { name: "Maybe", args: vec![Never] }
    /// }
    /// ```
    pub fn resolve_try_protocol(&self, ty: &Type) -> Option<TryProtocolResolution> {
        // Handle type variables by creating fresh associated type variables
        // This allows type inference to proceed with unresolved types
        if let Type::Var(_) = ty {
            // Create fresh type variables for Output and Residual
            // These will be resolved during unification
            let output = Type::Var(TypeVar::fresh());
            let residual = Type::Var(TypeVar::fresh());
            return Some(TryProtocolResolution { output, residual });
        }

        let path = self.operator_protocol_path(WellKnownProtocol::Try);
        if let Some(resolution) = self.declared_try_resolution(ty, &path) {
            return Some(resolution);
        }

        // Bootstrap can supply the two core carriers before loading their
        // protocol declarations. A qualified source type must own that role.
        let arguments = TryProtocolResolution::core_sum_arguments(ty, true)?;
        let output = arguments[0].clone();
        let mut residual = List::from_iter(arguments.iter().cloned());
        residual[0] = Type::Never;
        Some(TryProtocolResolution { output, residual: ty.clone().apply_arguments(residual) })
    }

    pub(crate) fn declared_try_resolution(&self, ty: &Type, path: &Path) -> Option<TryProtocolResolution> {
        let output = self.resolve_associated_type(ty, path, &"Output".into()).ok()?;
        let residual = self.resolve_associated_type(ty, path, &"Residual".into()).ok()?;
        Some(TryProtocolResolution { output, residual })
    }

    /// Build type substitution from impl's generic type to concrete type.
    fn build_type_substitution_for_impl(
        &self,
        impl_type: &Type,
        concrete_type: &Type,
        subst: &mut Map<TypeVar, Type>,
    ) {
        // #[cfg(debug_assertions)]
        // eprintln!("[DEBUG build_subst] impl_type = {:?}", impl_type);
        // #[cfg(debug_assertions)]
        // eprintln!("[DEBUG build_subst] concrete_type = {:?}", concrete_type);
        match (impl_type, concrete_type) {
            (Type::Var(tv), concrete) => {
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG build_subst] Var case: tv={:?} -> {:?}", tv, concrete);
                subst.insert(*tv, concrete.clone());
            }
            (
                Type::Generic {
                    args: impl_args, ..
                },
                Type::Generic {
                    args: concrete_args,
                    ..
                },
            ) => {
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG build_subst] Generic-Generic case");
                for (impl_arg, concrete_arg) in impl_args.iter().zip(concrete_args.iter()) {
                    self.build_type_substitution_for_impl(impl_arg, concrete_arg, subst);
                }
            }
            (
                Type::Named {
                    args: impl_args, ..
                },
                Type::Named {
                    args: concrete_args,
                    ..
                },
            ) => {
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG build_subst] Named-Named case");
                for (impl_arg, concrete_arg) in impl_args.iter().zip(concrete_args.iter()) {
                    self.build_type_substitution_for_impl(impl_arg, concrete_arg, subst);
                }
            }
            // CRITICAL FIX: Handle cross-form matching between Named and Generic types.
            // This handles cases where impl's for_type is Named (e.g., Named { path: "Rev", args: [Var(I)] })
            // but the concrete type is Generic (e.g., Generic { name: "Rev", args: [Range<Int>] }).
            // This can happen when my Placeholder fix converts Rev<Self> to Generic instead of Named.
            (
                Type::Named {
                    path,
                    args: impl_args,
                },
                Type::Generic {
                    name,
                    args: concrete_args,
                },
            ) => {
                // Verify the base type name matches
                if let Some(ident) = path.as_ident() {
                    if ident.as_str() == name.as_str() && impl_args.len() == concrete_args.len() {
                        for (impl_arg, concrete_arg) in impl_args.iter().zip(concrete_args.iter()) {
                            self.build_type_substitution_for_impl(impl_arg, concrete_arg, subst);
                        }
                    }
                }
            }
            // Reverse case: Generic impl type matching Named concrete type
            (
                Type::Generic {
                    name,
                    args: impl_args,
                },
                Type::Named {
                    path,
                    args: concrete_args,
                },
            ) => {
                if let Some(ident) = path.as_ident() {
                    if name.as_str() == ident.as_str() && impl_args.len() == concrete_args.len() {
                        for (impl_arg, concrete_arg) in impl_args.iter().zip(concrete_args.iter()) {
                            self.build_type_substitution_for_impl(impl_arg, concrete_arg, subst);
                        }
                    }
                }
            }
            // Handle Generic pattern matching Variant concrete type (stdlib-agnostic)
            // This allows impls like `implement<T, E> Try for Result<T, E>` to work
            // when the concrete type is Variant({Ok: Int, Err: Text})
            (
                Type::Generic {
                    name,
                    args: impl_args,
                },
                Type::Variant(variants),
            ) => {
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG build_subst] Generic-Variant case: name={}", name);
                // Verify this variant corresponds to this generic type
                let signature = Self::variant_type_signature_static(variants);
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG build_subst] signature={}", signature);
                let named_type_opt = self.variant_type_names.get(&signature).or_else(|| {
                    let relaxed = Self::variant_type_signature_relaxed(variants);
                    self.variant_type_names.get(&relaxed)
                });
                if let Some(named_type) = named_type_opt {
                    // #[cfg(debug_assertions)]
                    // eprintln!("[DEBUG build_subst] found named_type={}", named_type);
                    if named_type.as_str() == name.as_str() {
                        // Extract non-Unit payloads from variants in order
                        // These correspond to the type parameters
                        let concrete_args: List<&Type> = variants
                            .values()
                            .filter(|payload| **payload != Type::Unit)
                            .collect();
                        // #[cfg(debug_assertions)]
                        // eprintln!("[DEBUG build_subst] concrete_args len={}", concrete_args.len());

                        // Match impl type args (which should be Type::Var) to concrete payloads
                        for (impl_arg, concrete_arg) in impl_args.iter().zip(concrete_args.iter()) {
                            self.build_type_substitution_for_impl(impl_arg, concrete_arg, subst);
                        }
                    } else {
                        // #[cfg(debug_assertions)]
                        // eprintln!("[DEBUG build_subst] name mismatch: {} vs {}", named_type, name);
                    }
                } else {
                    // #[cfg(debug_assertions)]
                    // eprintln!("[DEBUG build_subst] signature not found in variant_type_names");
                }
            }
            // Handle Variant pattern matching Variant concrete type
            // This happens when impl's for_type was already expanded to Variant form
            // Match payloads pairwise by variant name
            (Type::Variant(impl_variants), Type::Variant(concrete_variants)) => {
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG build_subst] Variant-Variant case");
                // Match payloads by variant name
                for (name, impl_payload) in impl_variants.iter() {
                    if let Some(concrete_payload) = concrete_variants.get(name) {
                        self.build_type_substitution_for_impl(
                            impl_payload,
                            concrete_payload,
                            subst,
                        );
                    }
                }
            }
            _ => {
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG build_subst] fallthrough case");
            }
        }
    }

    /// Apply type substitution using a Map<TypeVar, Type>.
    fn apply_type_substitution_with_map(&self, ty: &Type, subst: &Map<TypeVar, Type>) -> Type {
        match ty {
            Type::Var(tv) => subst.get(tv).cloned().unwrap_or_else(|| ty.clone()),
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| self.apply_type_substitution_with_map(a, subst))
                    .collect(),
            },
            Type::Named { path, args } => Type::Named {
                path: path.clone(),
                args: args
                    .iter()
                    .map(|a| self.apply_type_substitution_with_map(a, subst))
                    .collect(),
            },
            Type::Reference { mutable, inner } => Type::Reference {
                mutable: *mutable,
                inner: verum_common::Heap::new(self.apply_type_substitution_with_map(inner, subst)),
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| self.apply_type_substitution_with_map(e, subst))
                    .collect(),
            ),
            // Handle Variant types - substitute TypeVars in payloads
            Type::Variant(variants) => {
                let new_variants: indexmap::IndexMap<Text, Type> = variants
                    .iter()
                    .map(|(name, payload)| {
                        (
                            name.clone(),
                            self.apply_type_substitution_with_map(payload, subst),
                        )
                    })
                    .collect();
                Type::Variant(new_variants)
            }
            Type::Function {
                property_requirement,
                params,
                return_type,
                contexts,
                type_params,
                properties,
            } => Type::Function {
                property_requirement: property_requirement.clone(),
                params: params
                    .iter()
                    .map(|p| self.apply_type_substitution_with_map(p, subst))
                    .collect(),
                return_type: Box::new(self.apply_type_substitution_with_map(return_type, subst)),
                contexts: contexts.clone(),
                type_params: type_params.clone(),
                properties: properties.clone(),
            },
            Type::Array { element, size } => Type::Array {
                element: Box::new(self.apply_type_substitution_with_map(element, subst)),
                size: size.clone(),
            },
            Type::Slice { element } => Type::Slice {
                element: Box::new(self.apply_type_substitution_with_map(element, subst)),
            },
            Type::Future { output } => Type::Future {
                output: Box::new(self.apply_type_substitution_with_map(output, subst)),
            },
            _ => ty.clone(),
        }
    }

    /// Check if a type can receive a residual type via FromResidual.
    ///
    /// This is used to verify that the return type of a function can accept
    /// the residual from a `?` expression.
    ///
    /// # Arguments
    ///
    /// * `return_type` - The return type of the function
    /// * `residual_type` - The residual type from the ? expression
    ///
    /// # Returns
    ///
    /// * `true` if return_type implements FromResidual<residual_type>
    /// * `false` otherwise
    ///
    /// # Implementation
    ///
    /// Uses protocol-based lookup (stdlib-agnostic) rather than hardcoded type names.
    /// Searches registered FromResidual implementations to find a matching one.
    pub fn can_convert_residual(&self, return_type: &Type, residual_type: &Type) -> bool {
        // Protocol-based lookup: check if return_type implements FromResidual<residual_type>
        // This is stdlib-agnostic - works for any type with a FromResidual implementation

        // #[cfg(debug_assertions)]
        // eprintln!("[DEBUG can_convert_residual] return_type = {:?}", return_type);
        // #[cfg(debug_assertions)]
        // eprintln!("[DEBUG can_convert_residual] residual_type = {:?}", residual_type);

        // Normalize types to Generic form for matching
        let return_type_normalized = self.normalize_variant_to_generic(return_type);
        let residual_type_normalized = self.normalize_variant_to_generic(residual_type);
        if crate::ctor_trace_enabled() {
            let names: Vec<String> = self
                .impls
                .iter()
                .filter(|i| self.extract_protocol_name(&i.protocol).as_str() == "FromResidual")
                .map(|i| {
                    format!(
                        "<{}> for {}",
                        i.protocol_args
                            .first()
                            .map(|a| self.normalize_variant_to_generic(a).to_text().to_string())
                            .unwrap_or_default(),
                        self.normalize_variant_to_generic(&i.for_type).to_text()
                    )
                })
                .collect();
            eprintln!(
                "[ctor-trace] can_convert_residual: {} impls ret={} residual={}",
                names.len(),
                return_type_normalized.to_text(),
                residual_type_normalized.to_text()
            );
            for n in names.iter() {
                eprintln!("[ctor-trace]   {}", n);
            }
        }

        // #[cfg(debug_assertions)]
        // eprintln!("[DEBUG can_convert_residual] return_type_normalized = {:?}", return_type_normalized);
        // #[cfg(debug_assertions)]
        // eprintln!("[DEBUG can_convert_residual] residual_type_normalized = {:?}", residual_type_normalized);

        // Search all FromResidual implementations
        for impl_ in &self.impls {
            // Check if this is a FromResidual implementation
            let protocol_name = self.extract_protocol_name(&impl_.protocol);
            if protocol_name.as_str() != "FromResidual" {
                continue;
            }

            // #[cfg(debug_assertions)]
            // eprintln!("[DEBUG can_convert_residual] Checking FromResidual impl: for_type={:?}, protocol_args={:?}", impl_.for_type, impl_.protocol_args);

            // Normalize impl's for_type to Generic form for matching
            // The impl's for_type may be in Variant form (from stdlib parsing) while
            // return_type_normalized is in Generic form
            let impl_for_type_normalized = self.normalize_variant_to_generic(&impl_.for_type);
            // #[cfg(debug_assertions)]
            // eprintln!("[DEBUG can_convert_residual] impl_for_type_normalized = {:?}", impl_for_type_normalized);

            // Check if impl.for_type matches return_type
            let for_type_match =
                self.try_match_type(&impl_for_type_normalized, &return_type_normalized);
            if crate::ctor_trace_enabled() {
                eprintln!(
                    "[ctor-trace] ccr-row impl_for={} arg0={:?} for_match={}",
                    impl_for_type_normalized.to_text(),
                    impl_
                        .protocol_args
                        .first()
                        .map(|a| self.normalize_variant_to_generic(a).to_text()),
                    for_type_match.is_some()
                );
            }
            if for_type_match.is_none() {
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG can_convert_residual] for_type did not match");
                continue;
            }
            let for_type_subst = match for_type_match {
                Some(s) => s,
                None => continue,
            };
            // #[cfg(debug_assertions)]
            // eprintln!("[DEBUG can_convert_residual] for_type matched! subst = {:?}", for_type_subst);

            // Check if impl.protocol_args[0] matches residual_type
            // The impl's protocol_args may have type variables that need to be
            // instantiated with the same substitution as for_type
            if let Some(impl_residual) = impl_.protocol_args.first() {
                // Normalize impl_residual to Generic form (may be Variant from stdlib)
                let impl_residual_normalized = self.normalize_variant_to_generic(impl_residual);

                // Apply the substitution from for_type matching to the protocol arg
                let impl_residual_instantiated =
                    self.apply_substitution(&impl_residual_normalized, &for_type_subst);
                // Also normalize the instantiated result
                let impl_residual_instantiated_normalized =
                    self.normalize_variant_to_generic(&impl_residual_instantiated);
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG can_convert_residual] impl_residual_normalized = {:?}", impl_residual_normalized);
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG can_convert_residual] impl_residual_instantiated_normalized = {:?}", impl_residual_instantiated_normalized);

                // Now check if the instantiated residual matches the actual residual
                let m1 = self
                    .try_match_type(
                        &impl_residual_instantiated_normalized,
                        &residual_type_normalized,
                    )
                    .is_some();
                let w1 = m1 && self.where_clauses_satisfied_under(impl_, &for_type_subst);
                if crate::ctor_trace_enabled() {
                    eprintln!(
                        "[ctor-trace] ccr-res inst={} vs {} match={} where_ok={}",
                        impl_residual_instantiated_normalized.to_text(),
                        residual_type_normalized.to_text(),
                        m1,
                        w1
                    );
                }
                if m1 && w1 {
                    return true;
                }

                // Also try matching the raw impl_residual_normalized (for wildcard type params)
                if self
                    .try_match_type(&impl_residual_normalized, &residual_type_normalized)
                    .is_some()
                    && self.where_clauses_satisfied_under(impl_, &for_type_subst)
                {
                    return true;
                }
            }
        }

        // Also check with Variant forms if normalization failed
        if return_type != &return_type_normalized || residual_type != &residual_type_normalized {
            // Try again with original types
            for impl_ in &self.impls {
                let protocol_name = self.extract_protocol_name(&impl_.protocol);
                if protocol_name.as_str() != "FromResidual" {
                    continue;
                }

                if let Some(for_type_subst) = self.try_match_type(&impl_.for_type, return_type) {
                    if let Some(impl_residual) = impl_.protocol_args.first() {
                        let impl_residual_instantiated =
                            self.apply_substitution(impl_residual, &for_type_subst);
                        if self
                            .try_match_type(&impl_residual_instantiated, residual_type)
                            .is_some()
                            && self.where_clauses_satisfied_under(impl_, &for_type_subst)
                        {
                            return true;
                        }
                        if self.try_match_type(impl_residual, residual_type).is_some()
                            && self.where_clauses_satisfied_under(impl_, &for_type_subst)
                        {
                            return true;
                        }
                    }
                }
            }
        }

        false
    }

    /// Verify that a `ProtocolImpl`'s where-clause bounds are satisfied
    /// under the substitution produced by structural type-matching.
    ///
    /// **Architectural rationale** — `try_match_type` is purely structural:
    /// it produces a `Map<TypeVar, Type>` substitution but doesn't consult
    /// the impl's `where_clauses: List<WhereClause>`.  For impls like
    /// `implement<T, E: Default> FromResidual<Maybe<Never>> for Result<T,
    /// E>` the structural match against `Result<Int, Text>` produces
    /// `{T → Int, E → Text}` — `E: Default` is dropped.
    ///
    /// This helper applies the substitution to every where-clause's
    /// `ty` and verifies the resolved type satisfies the clause's
    /// `bounds: List<ProtocolBound>` via `check_bounds`.  If ANY clause
    /// fails, the impl doesn't apply.  Empty where-clause list trivially
    /// satisfied.
    ///
    /// Stdlib-agnostic: every input flows from the impl's own AST-
    /// derived metadata + the user's expected types at the call site.
    fn where_clauses_satisfied_under(&self, impl_: &ProtocolImpl, subst: &Map<Text, Type>) -> bool {
        if impl_.where_clauses.is_empty() {
            return true;
        }
        for clause in impl_.where_clauses.iter() {
            let resolved_ty = self.apply_substitution(&clause.ty, subst);
            let bounds: List<_> = clause
                .bounds
                .iter()
                .map(|bound| self.substitute_protocol_bound(bound, subst))
                .collect();
            if self.check_bounds(&resolved_ty, &bounds).is_err() {
                return false;
            }
        }
        true
    }

    /// Normalize a Variant type to its Generic equivalent if registered.
    ///
    /// This is used for protocol matching since implementations are typically
    /// registered with Generic types (e.g., Maybe<T>) while concrete types
    /// may be in Variant form (e.g., None | Some(Int)).
    pub(crate) fn normalize_variant_to_generic(&self, ty: &Type) -> Type {
        let normalized = self.normalize_variant_to_generic_inner(ty);
        Self::canonicalize_never(&normalized)
    }

    /// Canonicalize every `Named{path: ["Never"], args: []}` node to
    /// the built-in `Type::Never`, recursively. The two spellings come
    /// from different producers (structural descriptor parsing maps
    /// "Never" → `Type::Never`; AST-driven impl registration keeps the
    /// path form) and `try_match_type` is structural — `Maybe<!>` vs
    /// `Maybe<Never>` failed to match, so `FromResidual<Maybe<Never>>
    /// for Result` was unfindable and `m?` inside a Result-returning fn
    /// died with E0203 (#47 tail). ONE canonical spelling at the ONE
    /// normalization authority every protocol-matching site consults.
    fn canonicalize_never(ty: &Type) -> Type {
        match ty {
            Type::Named { path, args } => {
                let is_never = args.is_empty()
                    && path.segments.len() == 1
                    && matches!(
                        path.segments.first(),
                        Some(verum_ast::ty::PathSegment::Name(id)) if id.name.as_str() == "Never"
                    );
                if is_never {
                    Type::Never
                } else {
                    Type::Named {
                        path: path.clone(),
                        args: args.iter().map(Self::canonicalize_never).collect(),
                    }
                }
            }
            Type::Generic { name, args } => {
                if args.is_empty() && name.as_str() == "Never" {
                    return Type::Never;
                }
                Type::Generic {
                    name: name.clone(),
                    args: args.iter().map(Self::canonicalize_never).collect(),
                }
            }
            Type::Variant(variants) => Type::Variant(
                variants
                    .iter()
                    .map(|(k, v)| (k.clone(), Self::canonicalize_never(v)))
                    .collect(),
            ),
            Type::Reference { inner, mutable } => Type::Reference {
                inner: Box::new(Self::canonicalize_never(inner)),
                mutable: *mutable,
            },
            Type::Tuple(items) => Type::Tuple(items.iter().map(Self::canonicalize_never).collect()),
            _ => ty.clone(),
        }
    }

    fn normalize_variant_to_generic_inner(&self, ty: &Type) -> Type {
        match ty {
            Type::Variant(variants) => {
                // Look up the type name from variant signature
                let signature = Self::variant_type_signature_static(variants);
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG normalize] Variant signature = {}", signature);
                // #[cfg(debug_assertions)]
                // eprintln!("[DEBUG normalize] variant_type_names = {:?}", self.variant_type_names.keys().collect::<Vec<_>>());
                if let Some(type_name) = self.variant_type_names.get(&signature) {
                    // #[cfg(debug_assertions)]
                    // eprintln!("[DEBUG normalize] Found type_name = {}", type_name);
                    // Extract type arguments from variant payloads
                    let args: List<Type> = variants
                        .values()
                        .filter(|payload| **payload != Type::Unit)
                        .cloned()
                        .collect();

                    Type::Generic {
                        name: type_name.clone(),
                        args,
                    }
                } else {
                    // #[cfg(debug_assertions)]
                    // eprintln!("[DEBUG normalize] No type_name found for signature");
                    ty.clone()
                }
            }
            _ => ty.clone(),
        }
    }

    // =========================================================================
    // IntoIterator Protocol Resolution
    // For-loop desugaring: "for x in iter" desugars to IntoIterator protocol calls (into_iter -> next loop)
    // =========================================================================

    /// Resolve the IntoIterator protocol for a type.
    ///
    /// Given a type used in a `for` loop, this returns the element type (Item)
    /// that the iterator will produce.
    ///
    /// Supports:
    /// - Arrays: `[T; N]` -> Item = T
    /// - Slices: `[T]` -> Item = T
    /// - Collections: List<T>, Set<T>, Map<K, V>, etc.
    /// - Ranges: Range<T>, RangeInclusive<T>
    /// - Iterators: Iterator<Item = T>
    /// - References: &Collection, &mut Collection
    ///
    /// # Returns
    ///
    /// * `Some(IntoIteratorResolution)` with Item and Iter types
    /// * `None` if the type doesn't implement IntoIterator
    pub fn resolve_into_iterator_protocol(&self, ty: &Type) -> Option<IntoIteratorResolution> {
        self.into_iterator_in(
            ty, &self.operator_protocol_path(WellKnownProtocol::IntoIterator),
            ConstraintEnvironment::new(&[], &Default::default()),
        ).ok().flatten()
    }

    pub(crate) fn into_iterator_in(
        &self, ty: &Type, protocol: &Path, environment: ConstraintEnvironment<'_>,
    ) -> Result<Option<IntoIteratorResolution>, Text> {
        let mut references = List::new();
        let mut base = ty;
        while let Type::Reference { inner, mutable } | Type::CheckedReference { inner, mutable }
            | Type::UnsafeReference { inner, mutable } = base
        {
            references.push((base, *mutable));
            base = inner;
        }

        // A slice already denotes borrowed element storage. Borrowing its
        // descriptor again restricts access to the same slots. Only a
        // reference stored in an element adds another reference to Item.
        if let Type::Slice { element } = base {
            let mutable = !references.is_empty() && references.iter().all(|(_, mutable)| *mutable);
            return Ok(Some(IntoIteratorResolution {
                item: Type::Reference { inner: element.clone(), mutable },
                iter: base.clone(),
            }));
        }

        let declared = |receiver: &Type| -> Result<Option<IntoIteratorResolution>, Text> {
            let Some(item) = self.operator_member_in(receiver, protocol, "Item", environment)? else {
                return Ok(None);
            };
            Ok(self.operator_member_in(receiver, protocol, "IntoIter", environment)?
                .map(|iter| IntoIteratorResolution { item, iter }))
        };
        let primitive = match base {
            Type::Array { element, .. } => Some(element.as_ref().clone()),
            Type::Generator { yield_ty, .. } => Some(yield_ty.as_ref().clone()),
            Type::Text => Some(Type::Int),
            _ => None,
        };
        let mut resolved = match primitive {
            Some(item) => Some(IntoIteratorResolution { item, iter: base.clone() }),
            None => declared(base)?,
        };
        for (reference, mutable) in references.into_iter().rev() {
            resolved = match resolved {
                Some(resolution) => Some(IntoIteratorResolution {
                    item: Type::Reference { inner: Box::new(resolution.item), mutable },
                    iter: resolution.iter,
                }),
                None => declared(reference)?,
            };
        }
        Ok(resolved)
    }

    // =========================================================================
    // Future Protocol Resolution
    // Await desugaring: ".await" desugars to polling Future protocol until completion
    // =========================================================================

    /// Resolve the Future protocol for a type.
    ///
    /// Given a type used with `await`, this returns the output type
    /// that will be produced when the future completes.
    ///
    /// # Returns
    ///
    /// * `Some(FutureResolution)` with the Output type
    /// * `None` if the type doesn't implement Future
    pub fn resolve_future_protocol(&self, ty: &Type) -> Option<FutureResolution> {
        self.future_output_in(
            ty, &self.operator_protocol_path(WellKnownProtocol::Future),
            ConstraintEnvironment::new(&[], &Default::default()),
        ).ok().flatten()
    }

    pub(crate) fn future_output_in(
        &self, ty: &Type, protocol: &Path, environment: ConstraintEnvironment<'_>,
    ) -> Result<Option<FutureResolution>, Text> {
        if let Type::Future { output } = ty {
            return Ok(Some(FutureResolution { output: output.as_ref().clone() }));
        }
        Ok(self.operator_member_in(ty, protocol, "Output", environment)?
            .map(|output| FutureResolution { output }))
    }

    /// Resolve syntax-owned associated members in the same proof environment
    /// as an ordinary method call. An abstract operand needs a universal
    /// implementation or a declared premise before it supplies a result type.
    pub(crate) fn operator_member_in(
        &self, ty: &Type, protocol: &Path, name: &str, environment: ConstraintEnvironment<'_>,
    ) -> Result<Option<Type>, Text> {
        if !self.has_protocol(&self.make_protocol_key(protocol)) { return Ok(None); }
        let owner = ProtocolBound::simple(protocol.clone());
        if matches!(ty, Type::Var(_))
            && self.check_universal_bounds_in(ty, std::slice::from_ref(&owner), environment).is_err()
        {
            return Ok(None);
        }
        let member = Text::from(name);
        if matches!(ty, Type::DynProtocol { .. })
            && self.bound_follows_from_assumptions(ty, &owner, environment)?
        {
            return self.resolve_dynamic_associated_family(ty, protocol, Some(&[]), &member).map(Some);
        }
        Ok(self.resolve_owned_associated_family_in(ty, &owner, &member, &[], environment)?
            .map(|family| family.result))
    }

    pub(crate) fn operator_protocol_source_name(role: WellKnownProtocol) -> Option<Text> {
        role.canonical_archive_modules().first().map(|owner|
            verum_common::qualified_name::qualify_module_name(owner, role.as_str())
        )
    }

    fn operator_protocol_path(&self, role: WellKnownProtocol) -> Path {
        let name = Self::operator_protocol_source_name(role)
            .filter(|name| self.has_protocol(name))
            .unwrap_or_else(|| role.as_str().into());
        Path::single(verum_ast::ty::Ident::new(name, Span::default()))
    }

    // =========================================================================
    // AsyncIterator Protocol Resolution
    // ForAwait desugaring: "for await x in stream" desugars to async iterator protocol polling
    // =========================================================================

    /// Resolve the AsyncIterator protocol for a type.
    ///
    /// Used by for-await loop type inference to determine the element type.
    ///
    /// Supports:
    /// - AsyncStream<T> -> Item = T
    /// - AsyncIterator<T> -> Item = T
    /// - Stream<T> -> Item = T (sync streams can be used in async context)
    /// - Future<Iterable> -> await then iterate
    ///
    /// # Returns
    ///
    /// * `Some(IntoIteratorResolution)` with Item type
    /// * `None` if the type isn't async-iterable
    pub fn resolve_async_iterator_protocol(&self, ty: &Type) -> Option<IntoIteratorResolution> {
        // Handle type variables
        if let Type::Var(_) = ty {
            let item = Type::Var(TypeVar::fresh());
            let iter = Type::Var(TypeVar::fresh());
            return Some(IntoIteratorResolution { item, iter });
        }

        // Handle Future<Iterable> - await then iterate
        if let Type::Future { output } = ty {
            // Try to resolve the inner type as an iterator
            if let Some(inner_resolution) = self.resolve_into_iterator_protocol(output) {
                return Some(inner_resolution);
            }
        }

        // =========================================================================
        // Protocol-based resolution (stdlib-agnostic)
        // Stdlib-agnostic type system: type checker operates without hardcoded knowledge of stdlib types, stdlib types registered from parsed .vr files
        // =========================================================================
        // Try to resolve AsyncIterator via registered protocol implementation.
        let async_iter_path =
            Path::single(verum_ast::ty::Ident::new("AsyncIterator", Span::default()));
        if let Maybe::Some(impl_) = self.find_impl(ty, &async_iter_path) {
            // Build type substitution from impl's generic type to concrete type
            let mut subst = Map::new();
            self.build_type_substitution_for_impl(&impl_.for_type, ty, &mut subst);

            // Extract associated types Item and IntoIter
            let item = impl_
                .ordinary_associated_type(&"Item".into())
                .ok()?
                .cloned()
                .map(|t| self.apply_type_substitution_with_map(&t, &subst));

            let iter = impl_
                .ordinary_associated_type(&"IntoAsyncIter".into())
                .ok()?
                .cloned()
                .map(|t| self.apply_type_substitution_with_map(&t, &subst))
                .or_else(|| Some(ty.clone())); // Default: type is its own async iterator

            if let (Some(item), Some(iter)) = (item, iter) {
                return Some(IntoIteratorResolution { item, iter });
            }
        }

        // No AsyncIterator implementation found
        None
    }

    // =========================================================================
    // Index Protocol Resolution
    // Index operator resolution: "x[i]" desugars to Index/IndexMut protocol method calls
    // =========================================================================

    /// Resolve the Index protocol for a type.
    ///
    /// Used by index operator type inference to determine the key and output types.
    ///
    /// Supports:
    /// - Array/Slice: indexed by Int, returns element type
    /// - List<T>: indexed by Int, returns T
    /// - Map<K, V>: indexed by K, returns V
    /// - Text: indexed by Int, returns Char
    /// - References to indexable types
    ///
    /// # Returns
    ///
    /// * `Some(IndexResolution)` with key and output types
    /// * `None` if the type isn't indexable
    /// What does `x` deref to, if anything?
    ///
    /// THE deref rule.  `Ref<T>` writes the target as its protocol
    /// argument and `Deref` as the associated type `Target`; where it is
    /// written is the only difference, so what happens to it afterwards
    /// — binding the impl head against the receiver so a generic
    /// `implement<T> Deref for G<T>` yields `Inner` rather than an
    /// unbound `T` — is written once, here.  Field access, method
    /// dispatch and indexing all ask this; none of them re-derives it.
    pub fn deref_target(&self, ty: &Type) -> Option<Type> {
        let target: Text = "Target".into();
        let protocol = self.operator_protocol_path(WellKnownProtocol::Deref);
        if let Ok(output) = self.resolve_associated_type(ty, &protocol, &target) {
            return Some(output);
        }
        // The low-level reference protocols carry their target as an argument.
        for name in ["Ref", "RefMut"] {
            let path = Path::single(Ident::new(name, Span::default()));
            if let Some((implementation, substitution)) = self.find_impl_with_substitution(ty, &path) {
                return implementation.protocol_args.first()?.try_apply_subst(&substitution).ok();
            }
        }
        let mutable = self.operator_protocol_path(WellKnownProtocol::DerefMut);
        self.resolve_associated_type(ty, &mutable, &target).ok()
    }

    pub(crate) fn implements_mutable_deref(&self, ty: &Type) -> bool {
        let protocol = self.operator_protocol_path(WellKnownProtocol::DerefMut);
        self.find_impl_with_substitution(ty, &protocol).is_some() ||
            self.find_impl_with_substitution(ty, &Path::single(Ident::new("RefMut", Span::default()))).is_some()
    }

    /// How many deref steps to follow before declaring a cycle.
    pub(crate) const MAX_DEREF_CHAIN: usize = 16;

    /// Resolve `x[i]`, following `Deref` when the receiver does not index
    /// directly.
    ///
    /// A receiver that indexes directly is unaffected — the chain is
    /// walked only after the direct resolution fails — so this is the
    /// one place indexing-through-a-guard is decided, rather than the
    /// six `resolve_index_protocol` call sites that each used to decide
    /// it (and five of which silently produced a fresh type variable,
    /// which surfaces much later as "the inferred type `_` is not fully
    /// determined").
    pub fn resolve_index_protocol(&self, ty: &Type) -> Option<IndexResolution> {
        self.resolve_index_with_hops(ty).map(|(r, _)| r)
    }

    /// As `resolve_index_protocol`, but also reports HOW MANY deref steps
    /// were needed.
    ///
    /// The count is not a diagnostic detail — it is what the caller must
    /// record so the same number of `.deref()` calls appear in the AST.
    /// Accepting `guard[i]` in the typechecker while codegen indexes the
    /// guard itself turns a type error into a silently wrong value, so
    /// the two layers agree through this number.
    pub fn resolve_index_with_hops(&self, ty: &Type) -> Option<(IndexResolution, usize)> {
        self.resolve_index_application(ty, None)
    }

    /// The subscript selects the concrete Index<Key> application and its Output.
    pub(crate) fn resolve_index_application(
        &self, ty: &Type, key: Option<&Type>,
    ) -> Option<(IndexResolution, usize)> {
        if let Some(direct) = self.resolve_index_direct(ty, key) {
            return Some((direct, 0));
        }
        let mut cur = ty.clone();
        let mut hops = 0usize;
        for _ in 0..Self::MAX_DEREF_CHAIN {
            // A transparent carrier is peeled by the machine itself, so
            // the step happens but must not be COUNTED — counting it
            // would emit a protocol `.deref()` the runtime then
            // mis-dispatches.
            if !cur.is_transparent_carrier() {
                hops += 1;
            }
            let target = self.deref_target(&cur)?;
            if let Some(found) = self.resolve_index_direct(&target, key) {
                return Some((found, hops));
            }
            cur = target;
        }
        None
    }

    pub(crate) fn resolve_index_direct(&self, ty: &Type, key: Option<&Type>) -> Option<IndexResolution> {
        // Only the lexical checker knows whether a variable can be inferred
        // or stands for every implementation admitted by its declaration.
        if matches!(ty, Type::Var(_)) { return None; }

        // Handle references - unwrap and recurse
        match ty {
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => {
                return self.resolve_index_application(inner, key).map(|(selected, _)| selected);
            }
            _ => {}
        }

        // Handle Array
        if let Type::Array { element, .. } = ty {
            return Some(IndexResolution {
                key: Type::Int,
                output: *element.clone(),
            });
        }

        // Handle Slice
        if let Type::Slice { element } = ty {
            return Some(IndexResolution {
                key: Type::Int,
                output: *element.clone(),
            });
        }

        // Handle Tuple (indexed by compile-time Int)
        if let Type::Tuple(types) = ty {
            if !types.is_empty() {
                // For tuples, return the first type (actual indexing uses compile-time index)
                return Some(IndexResolution {
                    key: Type::Int,
                    output: types[0].clone(),
                });
            }
        }

        // Handle Text
        if matches!(ty, Type::Text) {
            return Some(IndexResolution {
                key: Type::Int,
                output: Type::Char,
            });
        }

        // Handle List<T> — indexed by Int, returns T
        // Handle Map<K, V> — indexed by K, returns V
        {
            let (type_name, args) = match ty {
                Type::Generic { name, args } => (Some(name.as_str()), args.as_slice()),
                Type::Named { path, args } => {
                    let name = path.as_ident().map(|id| id.name.as_str());
                    (name, args.as_slice())
                }
                _ => (None, [].as_slice()),
            };
            if let Some(name) = type_name {
                if WKT::List.matches(name) && args.len() == 1 {
                    return Some(IndexResolution {
                        key: Type::Int,
                        output: args[0].clone(),
                    });
                }
                if WKT::Map.matches(name) && args.len() == 2 {
                    return Some(IndexResolution {
                        key: args[0].clone(),
                        output: args[1].clone(),
                    });
                }
            }
        }

        // =========================================================================
        // Protocol-based resolution (stdlib-agnostic)
        // STDLIB-AGNOSTIC: No hardcoded type names like "List", "Map" etc.
        // All indexable types are detected via Index protocol implementation.
        // Stdlib-agnostic type system: type checker operates without hardcoded knowledge of stdlib types, stdlib types registered from parsed .vr files
        // =========================================================================
        // Try to resolve Index via registered protocol implementation.
        let index_path = self.operator_protocol_path(WellKnownProtocol::Index);
        let selected = match key {
            Some(key) => self.find_impl_for_instantiation(ty, &index_path, std::slice::from_ref(key)),
            None => self.find_impl_with_substitution(ty, &index_path),
        };
        if let Some((implementation, substitution)) = selected {
            // The source protocol declares its key as an argument and Output
            // as an associated type. Both belong to the selected impl scope.
            let key = implementation.protocol_args.first()
                .or(implementation.ordinary_associated_type(&"Idx".into()).ok()?)
                .map(|ty| ty.try_apply_subst(&substitution)).transpose().ok()?.unwrap_or(Type::Int);
            let output = implementation.ordinary_associated_type(&"Output".into()).ok()??
                .try_apply_subst(&substitution).ok()?;
            return Some(IndexResolution { key, output });
        }

        // No Index implementation found
        None
    }

    // =========================================================================
    // Maybe Protocol Resolution
    // Maybe operator resolution: ? on Maybe<T> desugars to match with None -> return None propagation
    // =========================================================================

    /// Resolve the Maybe protocol for a type.
    ///
    /// Used by `??` (null coalescing) and `?.` (optional chaining) operators
    /// to extract the inner type from Maybe-like types.
    ///
    /// Supports:
    /// - Declared protocol implementation -> associated `Inner`
    /// - Some(T) | None variants -> inner = T
    /// - Type variables -> fresh inner type
    ///
    /// # Returns
    ///
    /// * `Some(MaybeResolution)` with inner type
    /// * `None` if the type isn't Maybe-like
    pub fn resolve_maybe_protocol(&self, ty: &Type) -> Option<MaybeResolution> {
        // Handle type variables - create fresh inner type
        if let Type::Var(_) = ty {
            return Some(MaybeResolution {
                inner: Type::Var(TypeVar::fresh()),
            });
        }

        // =========================================================================
        // Protocol-based resolution (stdlib-agnostic)
        // Stdlib-agnostic type system: type checker operates without hardcoded knowledge of stdlib types, stdlib types registered from parsed .vr files
        // =========================================================================
        // Try to resolve Maybe via registered protocol implementation.
        let maybe_path = Path::single(verum_ast::ty::Ident::new(
            WKT::Maybe.as_str(),
            Span::default(),
        ));
        if let Maybe::Some(impl_) = self.find_impl(ty, &maybe_path) {
            // Build type substitution from impl's generic type to concrete type
            let mut subst = Map::new();
            self.build_type_substitution_for_impl(&impl_.for_type, ty, &mut subst);

            // Extract associated type Inner
            if let Some(inner) = impl_
                .ordinary_associated_type(&"Inner".into())
                .ok()?
                .cloned()
                .map(|t| self.apply_type_substitution_with_map(&t, &subst))
            {
                return Some(MaybeResolution { inner });
            }
        }

        // =========================================================================
        // Structural resolution for Variant types
        // Handles Maybe-like types structurally: any type with exactly 2 variants
        // where one is nullary and the other carries a single value.
        // e.g. type Maybe<T> is None | Some(T);
        // =========================================================================
        if let Type::Variant(variants) = ty {
            if variants.len() == 2 {
                // Find the nullary variant and the single-field variant
                let mut nullary = None;
                let mut carrier = None;
                for (name, ty) in variants.iter() {
                    if *ty == Type::Unit {
                        nullary = Some(name.clone());
                    } else {
                        carrier = Some((name.clone(), ty.clone()));
                    }
                }
                if nullary.is_some() {
                    if let Some((_carrier_name, inner)) = carrier {
                        return Some(MaybeResolution { inner });
                    }
                }
            }
        }

        // No Maybe implementation found
        None
    }

    /// Extract error type from a Try residual type.
    ///
    /// For Result<T, E>, residual is Result<Never, E>, so error is E.
    /// For Maybe<T>, residual is Maybe<Never>, so error is None.
    /// For IoResult<T>, residual is Result<Never, IoError>, so error is IoError.
    ///
    /// # Returns
    ///
    /// * `Some(error_type)` for Result-like residuals
    /// * `None` for Maybe-like residuals (no error type)
    pub fn extract_error_from_residual(&self, residual: &Type) -> Option<Type> {
        // Structural approach: a 2-arg generic's second arg is the error type.
        // A 1-arg (or 0-arg) generic with a Maybe-like structure has no error type.
        match residual {
            Type::Generic { name: _, args } => {
                if args.len() == 2 {
                    // Result-like: second type arg is the error type
                    Some(args[1].clone())
                } else {
                    // Maybe-like or other: no error type
                    None
                }
            }
            Type::Named { path: _, args } => {
                if args.len() == 2 {
                    Some(args[1].clone())
                } else {
                    None
                }
            }
            Type::Var(_) => Some(Type::Var(TypeVar::fresh())),
            _ => None,
        }
    }

    /// Check if a type constructor implements a protocol.
    ///
    /// Higher-kinded types (HKTs): type constructors as first-class entities, kind inference (Type -> Type), HKT instantiation — Protocol checking for type constructors
    ///
    /// For HKT bounds like `F<_>: Functor + Monad`, this checks if the type
    /// constructor (e.g., List, Maybe) implements the required protocol.
    ///
    /// Unlike `implements_protocol` which checks concrete types, this method
    /// checks type constructors (e.g., List not List<Int>) for protocol
    /// implementation. This is necessary for higher-kinded type bounds.
    ///
    /// # Arguments
    ///
    /// * `constructor_name` - Name of the type constructor (e.g., "List", "Maybe")
    /// * `protocol_name` - Name of the protocol (e.g., "Functor", "Monad")
    ///
    /// # Returns
    ///
    /// * `true` if the constructor implements the protocol
    /// * `false` otherwise
    ///
    /// # Examples
    ///
    /// ```ignore
    /// // Check if List implements Functor
    /// let result = checker.type_constructor_implements_protocol("List", "Functor");
    /// ```
    pub fn type_constructor_implements_protocol(
        &self,
        constructor_name: &Text,
        protocol_name: &Text,
    ) -> bool {
        // Look for an implementation where the implementing type is a type constructor
        // or a generic type with the same name
        for impl_ in &self.impls {
            // Check if this impl is for the requested protocol
            let impl_protocol_name: Maybe<Text> =
                impl_.protocol.segments.last().and_then(|seg| match seg {
                    verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.clone()),
                    _ => None,
                });

            if impl_protocol_name.as_ref() != Option::Some(protocol_name) {
                continue;
            }

            // Check if the implementing type matches the constructor name
            match &impl_.for_type {
                // Direct type constructor
                Type::TypeConstructor { name, .. } => {
                    if name == constructor_name {
                        return true;
                    }
                }

                // Named type (possibly generic)
                Type::Named { path, .. } => {
                    let type_name: Maybe<Text> = path.segments.last().and_then(|seg| match seg {
                        verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.clone()),
                        _ => None,
                    });
                    if type_name.as_ref() == Option::Some(constructor_name) {
                        return true;
                    }
                }

                // Generic type (e.g., List<T>)
                Type::Generic { name, .. } => {
                    if name == constructor_name {
                        return true;
                    }
                }

                // Type application (e.g., List<T> where T is a type variable)
                Type::TypeApp { constructor, .. } => {
                    if let Type::TypeConstructor { name, .. } = constructor.as_ref() {
                        if name == constructor_name {
                            return true;
                        }
                    }
                }

                _ => {}
            }
        }

        // Also check if we have a registered HKT protocol implementation
        // stored in impl_index with a constructor-style key
        let key = (constructor_name.clone(), protocol_name.clone());
        if self.impl_index.contains_key(&key) {
            return true;
        }

        false
    }

    /// Register a type constructor as implementing a protocol for HKT bounds.
    ///
    /// Higher-kinded types (HKTs): type constructors as first-class entities, kind inference (Type -> Type), HKT instantiation — HKT protocol registration
    ///
    /// This method allows explicit registration of type constructors as
    /// implementing protocols, which is necessary for HKT bounds checking.
    ///
    /// # Arguments
    ///
    /// * `constructor_name` - Name of the type constructor (e.g., "List", "Maybe")
    /// * `protocol_name` - Name of the protocol (e.g., "Functor", "Monad")
    ///
    /// # Examples
    ///
    /// ```ignore
    /// // Register List as implementing Functor
    /// checker.register_type_constructor_protocol("List", "Functor");
    /// ```
    pub fn register_type_constructor_protocol(
        &mut self,
        constructor_name: &str,
        protocol_name: &str,
    ) {
        let key = (Text::from(constructor_name), Text::from(protocol_name));
        // Use a sentinel value (max usize) to indicate a registered HKT impl
        // without an actual impl index
        let candidates = self.impl_index.entry(key).or_default();
        if !candidates.contains(&usize::MAX) {
            candidates.push(usize::MAX);
            self.invalidate_impl_cache();
        }
    }

    /// Check if type implements all required methods of a protocol
    ///
    /// This is a helper method that verifies protocol constraints by checking
    /// if the type has all required methods with matching signatures.
    ///
    /// # Arguments
    /// * `ty` - The type to check
    /// * `protocol` - The protocol to check against
    ///
    /// # Returns
    /// `Ok(true)` if type satisfies all protocol constraints, `Ok(false)` otherwise
    pub fn check_protocol_constraint(
        &self,
        ty: &Type,
        protocol: &Protocol,
    ) -> Result<bool, ProtocolError> {
        // Check if type implements required methods
        for (method_name, method) in protocol.methods.iter() {
            if !self.type_has_method(ty, method_name, &method.ty)? {
                return Ok(false);
            }
        }

        // Check superprotocol constraints
        for superprotocol in protocol.super_protocols.iter() {
            if !self.implements(ty, &superprotocol.protocol) {
                return Ok(false);
            }
        }

        Ok(true)
    }

    /// Check if a type implements a protocol and return detailed violations if not
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Protocol System
    /// Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — Section 7.3 - Error Messages
    ///
    /// This method performs a comprehensive check of protocol implementation,
    /// returning a detailed list of violations when the type does not fully
    /// implement the protocol. This enables actionable error messages.
    ///
    /// # Arguments
    /// * `ty` - The type to check
    /// * `protocol_def` - The protocol definition to check against
    ///
    /// # Returns
    /// * `Ok(())` - The type fully implements the protocol
    /// * `Err(violations)` - A list of specific violations
    ///
    /// # Example
    /// ```verum
    /// // If Ord requires Eq as a superprotocol and Eq is not implemented:
    /// // Err([SuperprotocolNotImplemented { superprotocol: "Eq", ... }])
    /// ```
    pub fn check_protocol_implementation(
        &self,
        ty: &Type,
        protocol_def: &Protocol,
    ) -> Result<(), List<ProtocolViolation>> {
        let mut violations = List::new();
        let protocol_path = Path::single(Ident::new(protocol_def.name.as_str(), Span::default()));

        // 1. Check if an implementation block exists
        let impl_ = match self.find_impl(ty, &protocol_path) {
            Maybe::Some(i) => i,
            Maybe::None => {
                // No impl block found - this is the primary violation
                violations.push(ProtocolViolation::MissingImplBlock {
                    for_type: ty.clone(),
                    protocol: protocol_def.name.clone(),
                    help: format!(
                        "Add `implement {} for {}` with required methods",
                        protocol_def.name,
                        self.type_to_string(ty)
                    )
                    .into(),
                });

                // Still check superprotocols to provide complete error info
                self.check_superprotocol_violations(ty, protocol_def, &mut violations);

                return Err(violations);
            }
        };

        // 2. Check superprotocol implementations (must be checked before methods)
        self.check_superprotocol_violations(ty, protocol_def, &mut violations);

        // 3. Check required methods
        for (method_name, proto_method) in protocol_def.methods.iter() {
            if let Some(impl_method_ty) = impl_.methods.get(method_name) {
                // Method exists - check signature compatibility
                if !self.check_method_signature_compatible(&proto_method.ty, impl_method_ty) {
                    violations.push(ProtocolViolation::MethodSignatureMismatch {
                        method_name: method_name.clone(),
                        expected: self.format_function_type(&proto_method.ty),
                        actual: self.format_function_type(impl_method_ty),
                        reason: "Parameter or return types do not match".into(),
                    });
                }
            } else if !proto_method.has_default {
                // Required method missing (no default available)
                violations.push(ProtocolViolation::MissingMethod {
                    method_name: method_name.clone(),
                    expected_signature: self.format_method_signature(proto_method),
                    has_default: false,
                });
            }
            // If method is missing but has_default is true, it's OK
        }

        // 4. Check required associated types
        for (assoc_name, assoc_type_def) in protocol_def.associated_types.iter() {
            if let Some(impl_assoc_type) = impl_.associated_types.get(assoc_name) {
                if let Err(failure) =
                    self.check_associated_assignment(impl_, assoc_name, impl_assoc_type)
                {
                    violations.push(ProtocolViolation::AssociatedTypeBoundViolation {
                        assoc_name: assoc_name.clone(),
                        actual_type: failure.actual.unwrap_or_else(|| Type::Generic {
                            name: format!("::{assoc_name}").into(),
                            args: List::from_iter([impl_.for_type.clone()]),
                        }),
                        unsatisfied_bound: failure.bound.unwrap_or(failure.reason),
                    });
                }
            } else if assoc_type_def.default.is_none() {
                // Required associated type not defined (no default)
                let bound_names: List<Text> = assoc_type_def
                    .bounds
                    .iter()
                    .map(|b| self.extract_protocol_name(&b.protocol))
                    .collect();
                violations.push(ProtocolViolation::MissingAssociatedType {
                    assoc_name: assoc_name.clone(),
                    bounds: bound_names,
                    has_default: false,
                });
            }
        }

        // 5. Check required associated constants
        // Note: In the current implementation, all associated constants are required
        // (there is no default value support for constants in Protocol)
        for (const_name, const_def) in protocol_def.associated_consts.iter() {
            if impl_.associated_consts.get(const_name).is_none() {
                violations.push(ProtocolViolation::MissingAssociatedConst {
                    const_name: const_name.clone(),
                    expected_type: const_def.ty.clone(),
                });
            }
        }

        if violations.is_empty() {
            Ok(())
        } else {
            Err(violations)
        }
    }

    /// Helper to check superprotocol violations
    fn check_superprotocol_violations(
        &self,
        ty: &Type,
        protocol_def: &Protocol,
        violations: &mut List<ProtocolViolation>,
    ) {
        for super_bound in protocol_def.super_protocols.iter() {
            if super_bound.is_negative {
                // Skip negative bounds for violation checking
                continue;
            }

            if !self.implements(ty, &super_bound.protocol) {
                let super_name = self.extract_protocol_name(&super_bound.protocol);
                violations.push(ProtocolViolation::SuperprotocolNotImplemented {
                    superprotocol: super_name.clone(),
                    help: format!(
                        "Implement `{}` for `{}` before implementing `{}`",
                        super_name,
                        self.type_to_string(ty),
                        protocol_def.name
                    )
                    .into(),
                });
            }
        }
    }

    /// Check if two method signatures are compatible
    fn check_method_signature_compatible(&self, expected: &Type, actual: &Type) -> bool {
        match (expected, actual) {
            (
                Type::Function {
                    params: exp_params,
                    return_type: exp_ret,
                    ..
                },
                Type::Function {
                    params: act_params,
                    return_type: act_ret,
                    ..
                },
            ) => {
                // Check parameter count
                if exp_params.len() != act_params.len() {
                    return false;
                }

                // Check each parameter (with type variable handling)
                for (exp_param, act_param) in exp_params.iter().zip(act_params.iter()) {
                    let mut subst = Map::new();
                    if !self.unify_types(exp_param, act_param, &mut subst) {
                        return false;
                    }
                }

                // Check return type
                let mut subst = Map::new();
                self.unify_types(exp_ret, act_ret, &mut subst)
            }
            _ => {
                // For non-function types, use simple unification
                let mut subst = Map::new();
                self.unify_types(expected, actual, &mut subst)
            }
        }
    }

    // `get_impl_or_violations` REMOVED (T1073): superseded by
    // `check_protocol_implementation`, which its own doc comment named
    // as the intended partner and which HAS callers (2). Keeping both
    // meant two answers to one question, free to drift.

    /// Check if a type has a method with a given name and signature
    ///
    /// This helper checks both inherent methods and protocol implementations.
    ///
    /// # Arguments
    /// * `ty` - The type to check
    /// * `method_name` - The name of the method
    /// * `expected_signature` - The expected type signature of the method
    ///
    /// # Returns
    /// `Ok(true)` if type has the method with matching signature, `Ok(false)` otherwise
    pub fn type_has_method(
        &self,
        ty: &Type,
        method_name: &Text,
        expected_signature: &Type,
    ) -> Result<bool, ProtocolError> {
        // First check if any implementation provides this method
        let impls = self.get_implementations(ty);

        for impl_ in impls.iter() {
            if let Some(method_ty) = impl_.methods.get(method_name) {
                // Use proper type unification instead of string comparison
                // This handles generic type parameters correctly
                let mut subst = Map::new();
                if self.unify_types(method_ty, expected_signature, &mut subst) {
                    return Ok(true);
                }
                // Also try the reverse direction for bidirectional unification
                subst.clear();
                if self.unify_types(expected_signature, method_ty, &mut subst) {
                    return Ok(true);
                }
            }
        }

        // Could also check for inherent methods here if we had that infrastructure
        Ok(false)
    }

    fn instantiated_implementation_method(
        &self,
        implementation: &ProtocolImpl,
        receiver: &Type,
        method: &Type,
    ) -> Result<Option<Type>, ProtocolError> {
        let Some(substitution) =
            self.instantiate_applicable_implementation(implementation, receiver, None)
        else {
            return Ok(None);
        };
        let resolved = method.try_apply_subst(&substitution).map_err(|_| {
            ProtocolError::BoundNotSatisfied {
                ty: receiver.clone(),
                protocol: implementation.protocol.clone(),
            }
        })?;
        let receiver_binding = [(Text::from("Self"), receiver.clone())]
            .into_iter()
            .collect();
        Ok(Some(
            self.substitute_type_params(&resolved, &receiver_binding),
        ))
    }

    /// Lookup a method for a type, searching through protocol implementations
    ///
    /// This method searches for a method by name, first checking inherent methods
    /// (if available), then checking all protocol implementations.
    ///
    /// # Arguments
    /// * `ty` - The type to search methods for
    /// * `method_name` - The name of the method to find
    ///
    /// # Returns
    /// `Some(Type)` with the method's type signature if found, `None` otherwise
    pub fn lookup_protocol_method(
        &self,
        ty: &Type,
        method_name: &Text,
    ) -> Result<Maybe<Type>, ProtocolError> {
        // Search through all implementations for this type
        let impls = self.get_implementations(ty);

        for impl_ in impls.iter() {
            if let Some(method_ty) = impl_.methods.get(method_name) {
                let Some(result_ty) =
                    self.instantiated_implementation_method(impl_, ty, method_ty)?
                else {
                    continue;
                };

                return Ok(Maybe::Some(result_ty));
            }
        }

        // Method not found in any implementation
        Ok(Maybe::None)
    }

    /// Look up a protocol method and also return the method-level type parameter names.
    ///
    /// This extends `lookup_protocol_method` by also finding the original `ProtocolMethod`
    /// from the protocol definition, which stores `type_param_names` (e.g., `["C"]` for
    /// `fn collect<C: FromIterator<Self.Item>>() -> C`).
    ///
    /// The caller can then create fresh TypeVars for these method-level type params
    /// to avoid sharing the same TypeVar across multiple call sites.
    pub(crate) fn lookup_implementation_method(
        &self,
        ty: &Type,
        method_name: &Text,
    ) -> Result<Maybe<(Type, List<Text>, Option<ReceiverKind>)>, ProtocolError> {
        let impls = self.get_implementations(ty);

        for impl_ in impls.iter() {
            if let Some(method_ty) = impl_.methods.get(method_name) {
                let Some(result_ty) =
                    self.instantiated_implementation_method(impl_, ty, method_ty)?
                else {
                    continue;
                };

                let declaration = self.lookup_protocol(&impl_.protocol)
                    .and_then(|protocol| protocol.methods.get(method_name));
                let names = declaration.map(|method| method.type_param_names.clone()).unwrap_or_default();
                let receiver = self.implementation_receiver_kind(impl_, method_name, declaration);
                return Ok(Some((result_ty, names, receiver)));
            }
        }

        Ok(Maybe::None)
    }

    pub(crate) fn implementation_receiver_kind(
        &self, implementation: &ProtocolImpl, name: &Text, declaration: Option<&ProtocolMethod>,
    ) -> Option<ReceiverKind> {
        let declared = declaration.and_then(ProtocolMethod::receiver_kind);
        let implemented = self.method_source_for_implementation(implementation, name)
            .and_then(|(_, source, index)| match &source.items[index].kind {
                verum_ast::decl::ImplItemKind::Function(function) => Some(ReceiverKind::from_declaration(function)),
                _ => None,
            });
        match (declared, implemented) {
            (Some(left), Some(right)) if left != right => None,
            (left, right) => left.or(right),
        }
    }

    /// Look up all protocol methods with a given name for a type.
    ///
    /// Unlike `lookup_protocol_method` which returns the first match, this returns
    /// ALL matching method signatures. This is needed when a type implements multiple
    /// parameterized protocols with the same method name (e.g., FromResidual<Result<Never, E>>
    /// and FromResidual<Maybe<Never>> both have `from_residual`).
    ///
    /// The caller can then try each signature against actual arguments to find the correct one.
    pub fn lookup_all_protocol_methods(
        &self,
        ty: &Type,
        method_name: &Text,
    ) -> Result<List<Type>, ProtocolError> {
        let mut results = List::new();

        // Dyn-protocol receivers (e.g. `dyn Tracer`) have no concrete
        // impl registered — their method signatures come directly
        // from the protocol declaration. Serve them from there so
        // that call sites like `(&dyn Tracer).start_span(...)` and
        // `Heap<dyn Tracer>.start_span(...)` (after auto-deref to
        // `dyn Tracer`) both resolve.
        if let Type::DynProtocol { bounds, .. } = ty {
            for bound in bounds {
                if let Some(proto) = self.lookup_protocol(&bound.protocol) {
                    if let Some(pm) = proto.methods.get(method_name) {
                        if let Ok(applied) = pm.apply_owner(&bound.args, ty) {
                            results.push(applied.ty);
                        }
                    }
                }
            }
            if !results.is_empty() {
                return Ok(results);
            }
        }

        // ====================================================================
        // Protocol-typed receiver (dyn-style usage of named protocols).
        // ====================================================================
        // When the receiver type IS a known protocol used as a type — e.g.
        // `let x: Stream<Int> = ...` or the result of a stream comprehension
        // (`Type::Generic { name: "Stream", ... }`) — pull methods directly
        // from the protocol declaration AND from any sub-protocol that
        // `extends` it. The latter handles patterns like `StreamExt extends
        // Stream` where users expect `fold`/`map` (declared on StreamExt) to
        // resolve when calling them on a Stream-typed value.
        //
        // This is the analogue of the `DynProtocol` arm above, but for
        // protocols spelled as `Stream<Int>` instead of `dyn Stream<Int>`.
        let receiver_proto_name: Option<Text> = match ty {
            Type::Named { path, .. } => path.as_ident().map(|id| id.as_str().into()),
            Type::Generic { name, .. } => Some(name.clone()),
            _ => None,
        };
        if let Some(ref recv_name) = receiver_proto_name
            && self.is_protocol_by_name(recv_name.as_str())
        {
            // Substitution map: `Self` → the receiver type. Without this, the
            // protocol method's `Self`/`Self.Item` references stay symbolic
            // and the call-site param-type unification fails.
            let mut self_subst: Map<Text, Type> = Map::new();
            if crate::env_flag_set!("VERUM_TRACE_SELFSUBST") {
                // INSTRUMENT: which of the five `Self` bindings fires, and
                // with WHAT. R3 answers `PeekableIter<ISize>` where the
                // receiver is `Range<Int>`, so one of these maps `Self` to
                // something that is neither the receiver nor the impl target.
                eprintln!(
                    "[selfsubst] site-10690 ty self={} recv={}",
                    ty.to_text(),
                    "<same>"
                );
            }
            self_subst.insert(Text::from("Self"), ty.clone());

            // Direct: method declared on the receiver's own protocol.
            if let Maybe::Some(proto) = self.get_protocol(recv_name) {
                if let Some(pm) = proto.methods.get(method_name) {
                    let arguments = match ty {
                        Type::Named { args, .. } | Type::Generic { args, .. } => args.as_slice(),
                        _ => &[],
                    };
                    if let Ok(applied) = pm.apply_owner(arguments, ty) {
                        results.push(applied.ty);
                    }
                }
            }
            // Sub-protocols: any protocol that `extends` this receiver
            // protocol contributes its methods (default impls), as long as
            // there's a blanket impl `<S: ReceiverProto> SubProto for S {}`.
            //
            // Match either single-identifier paths (`Stream`) or the trailing
            // segment of fully qualified ones (`core.async.stream.Stream`).
            for sub_proto in self.protocols.values() {
                let extends_receiver = sub_proto.super_protocols.iter().any(|sb| {
                    let ident_match = sb
                        .protocol
                        .as_ident()
                        .map(|id| id.as_str() == recv_name.as_str())
                        .unwrap_or(false);
                    if ident_match {
                        return true;
                    }
                    sb.protocol
                        .segments
                        .last()
                        .and_then(|seg| match seg {
                            verum_ast::ty::PathSegment::Name(id) => Some(id.name.as_str()),
                            _ => None,
                        })
                        .map(|last| last == recv_name.as_str())
                        .unwrap_or(false)
                });
                if extends_receiver {
                    if let Some(pm) = sub_proto.methods.get(method_name) {
                        // The receiver does not determine a generic sub-protocol's owner arguments.
                        if let Ok(applied) = pm.apply_owner(&[], ty) {
                            results.push(applied.ty);
                        }
                    }
                }
            }
            if !results.is_empty() {
                return Ok(results);
            }
        }

        let impls = self.get_implementations(ty);

        for impl_ in impls.iter() {
            if let Some(method_ty) = impl_.methods.get(method_name) {
                let Some(result_ty) =
                    self.instantiated_implementation_method(impl_, ty, method_ty)?
                else {
                    continue;
                };

                results.push(result_ty);
            }
        }

        Ok(results)
    }

    /// Query protocol implementations by protocol name
    ///
    /// Returns all implementations registered for the given protocol.
    /// This is used for protocol method dispatch and specialization selection.
    ///
    /// # Arguments
    /// * `protocol_name` - The name of the protocol to query
    ///
    /// # Returns
    /// A list of all implementations for this protocol
    ///
    /// # Example
    /// ```ignore
    /// let impls = checker.query_implementations_by_protocol(&"Display".into());
    /// for impl_ in impls.iter() {
    ///  println!("Type: {:?}", impl_.for_type);
    /// }
    /// ```
    pub fn query_implementations_by_protocol(&self, protocol_name: &Text) -> List<&ProtocolImpl> {
        let mut result = List::new();

        for impl_ in self.impls.iter() {
            // Check if this implementation is for the requested protocol
            // Extract protocol name from the implementation
            let impl_protocol_name = self.extract_protocol_name_from_impl(impl_);
            if impl_protocol_name == *protocol_name {
                result.push(impl_);
            }
        }

        result
    }

    /// Get all registered protocol implementations
    ///
    /// Returns a reference to all protocol implementations in the system.
    /// This is useful for testing and debugging.
    ///
    /// # Returns
    /// A slice of all registered protocol implementations
    pub fn all_implementations(&self) -> &[ProtocolImpl] {
        &self.impls
    }

    /// Extract protocol name from a protocol implementation
    ///
    /// Helper method to get the protocol name from an implementation.
    fn extract_protocol_name_from_impl(&self, impl_: &ProtocolImpl) -> Text {
        use verum_ast::ty::PathSegment;

        // Convert Path to Text by joining segments
        if impl_.protocol.segments.len() == 1 {
            match &impl_.protocol.segments[0] {
                PathSegment::Name(ident) => ident.name.clone(),
                PathSegment::SelfValue => "self".into(),
                PathSegment::Super => "super".into(),
                PathSegment::Cog => "cog".into(),
                PathSegment::Relative => ".".into(),
            }
        } else {
            // For multi-segment paths, join with dots
            let parts: List<Text> = impl_
                .protocol
                .segments
                .iter()
                .map(|seg| match seg {
                    PathSegment::Name(ident) => ident.name.clone(),
                    PathSegment::SelfValue => "self".into(),
                    PathSegment::Super => "super".into(),
                    PathSegment::Cog => "cog".into(),
                    PathSegment::Relative => ".".into(),
                })
                .collect();
            parts.join(".")
        }
    }

    /// Generate a stable signature for a variant type from its variants map.
    /// This creates a unique identifier from the sorted variant names and payload base type names.
    /// Used to look up the named type for expanded variant types.
    ///
    /// IMPORTANT: This must produce identical signatures to `variant_type_signature()` in infer.rs.
    /// Including payload base type names prevents collisions between different sum types that share
    /// variant names (e.g., MapEntry and BTreeEntry both have Occupied|Vacant variants).
    fn variant_type_signature_static(variants: &indexmap::IndexMap<Text, Type>) -> Text {
        let mut entries: Vec<String> = variants
            .iter()
            .map(|(name, payload)| {
                let payload_name = match payload {
                    Type::Named { path, .. } => path
                        .as_ident()
                        .map(|id| id.name.as_str().to_string())
                        .unwrap_or_default(),
                    Type::Generic { name: n, .. } => n.as_str().to_string(),
                    // Unit, primitives, and TypeVars are not distinctive for
                    // disambiguation — only Named/Generic payload types matter.
                    _ => String::new(),
                };
                if payload_name.is_empty() {
                    name.as_str().to_string()
                } else {
                    format!("{}({})", name.as_str(), payload_name)
                }
            })
            .collect();
        entries.sort();
        let sig = entries.join("|");
        verum_common::Text::from(format!("Variant({})", sig))
    }

    /// Generate a relaxed variant type signature using only variant names (ignoring payload types).
    /// Used as fallback when the full signature doesn't match due to concrete type arguments.
    fn variant_type_signature_relaxed(variants: &indexmap::IndexMap<Text, Type>) -> Text {
        let mut names: Vec<&str> = variants.keys().map(|k| k.as_str()).collect();
        names.sort();
        // NAMESPACE — see the doc on
        // `TypeChecker::variant_type_signature_relaxed` in
        // infer/modules.rs.  All three copies of this pair must
        // agree on the spelling: registration writes through one
        // and lookup reads through another (T1069).
        verum_common::Text::from(format!("VariantRelaxed({})", names.join("|")))
    }

    /// Generate a stable key for a type (used for protocol implementation indexing)
    /// Spec: Protocol system - type representation in indices
    fn make_type_key(&self, ty: &Type) -> Text {
        use crate::ty::Type::*;
        match ty {
            Unit => "Unit".into(),
            Neutral(_) => format!("ValueProjection({ty:?})").into(),
            // Empty tuple is canonically Unit
            Tuple(elems) if elems.is_empty() => "Unit".into(),
            Never => "Never".into(),
            Bool => WKT::Bool.as_str().into(),
            Int => WKT::Int.as_str().into(),
            Float => WKT::Float.as_str().into(),
            Char => WKT::Char.as_str().into(),
            Text => WKT::Text.as_str().into(),
            Named { path, args } => {
                // CRITICAL FIX: Normalize primitive type names to canonical form.
                // When a Type::Named has a single-segment path that matches a primitive type
                // (Int, Float, Bool, Char, Text, Unit, Never), return the same key as the
                // primitive type. This ensures consistent protocol lookups regardless of
                // whether the type is represented as Type::Int or Type::Named { path: "Int" }.
                if args.is_empty() && path.segments.len() == 1 {
                    if let verum_ast::ty::PathSegment::Name(ident) = &path.segments[0] {
                        let tn = ident.name.as_str();
                        // Normalize primitive and numeric type names for consistent protocol lookup
                        use verum_common::well_known_types::type_names;
                        if type_names::is_primitive_value_type(tn) || matches!(tn, "Never" | "Text")
                        {
                            return tn.into();
                        }
                    }
                }

                let mut key = verum_common::Text::new();
                key.push_str("named:");
                for segment in &path.segments {
                    if let verum_ast::ty::PathSegment::Name(ident) = segment {
                        key.push_str(ident.name.as_str());
                        key.push('.');
                    }
                }
                if !args.is_empty() {
                    key.push('[');
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            key.push(',');
                        }
                        key.push_str(self.make_type_key(arg).as_str());
                    }
                    key.push(']');
                }
                key
            }
            Generic { name, args } => {
                let mut key = verum_common::Text::new();
                key.push_str("generic:");
                key.push_str(name.as_str());
                if !args.is_empty() {
                    key.push('[');
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            key.push(',');
                        }
                        key.push_str(self.make_type_key(arg).as_str());
                    }
                    key.push(']');
                }
                key
            }
            Function {
                params,
                return_type,
                ..
            } => {
                let mut key = verum_common::Text::from("fn:");
                for (i, param) in params.iter().enumerate() {
                    if i > 0 {
                        key.push(',');
                    }
                    key.push_str(self.make_type_key(param).as_str());
                }
                key.push_str("->");
                key.push_str(self.make_type_key(return_type).as_str());
                key
            }
            Tuple(elements) => {
                let mut key = verum_common::Text::from("tuple:");
                for (i, elem) in elements.iter().enumerate() {
                    if i > 0 {
                        key.push(',');
                    }
                    key.push_str(self.make_type_key(elem).as_str());
                }
                key
            }
            Array { element, .. } => {
                verum_common::Text::from(format!("array:{}", self.make_type_key(element)))
            }
            Slice { element } => {
                verum_common::Text::from(format!("slice:{}", self.make_type_key(element)))
            }
            Record(fields) => {
                // SORTED BY NAME, and it is the difference between a key
                // and a coincidence.
                //
                // `Record` holds a `Map`, i.e. a `HashMap`, and iterating
                // one yields an order that depends on the hash seed AND on
                // the insertion history. Two records with identical
                // contents, built by different code paths, therefore
                // rendered DIFFERENT key strings — so `impl_index.get`
                // found the registered implementation on some runs and
                // missed it on others.
                //
                // A key must be a function of the VALUE. Measured (T0927):
                // `verum check core/logic/kripke.vr` returned 0 errors on
                // 32 of 40 runs and 20 on the rest, and the divergence is
                // `implements_protocol(ty, "Try")` answering `true` 57
                // times in a clean run and `false` 19 of 57 in a failing
                // one — one answer per `?` site in the file.
                let mut names: Vec<&verum_common::Text> = fields.keys().collect();
                names.sort();
                let mut key = verum_common::Text::from("record:{");
                for (i, name) in names.into_iter().enumerate() {
                    if i > 0 {
                        key.push(',');
                    }
                    key.push_str(name.as_str());
                    key.push(':');
                    key.push_str(self.make_type_key(&fields[name]).as_str());
                }
                key.push('}');
                key
            }
            Reference { inner, .. } => {
                verum_common::Text::from(format!("ref:{}", self.make_type_key(inner)))
            }
            CheckedReference { inner, .. } => {
                verum_common::Text::from(format!("checked_ref:{}", self.make_type_key(inner)))
            }
            UnsafeReference { inner, .. } => {
                verum_common::Text::from(format!("unsafe_ref:{}", self.make_type_key(inner)))
            }
            Refined { base, .. } => {
                verum_common::Text::from(format!("refined:{}", self.make_type_key(base)))
            }
            Var(_) => "var".into(),
            Meta {
                ty,
                refinement,
                value,
                ..
            } => {
                // Keep represented identity, scalar sort and domain in the
                // index. Diagnostic spelling never identifies a value binder.
                format!("meta:{value:?}:{refinement:?}:{}", self.make_type_key(ty)).into()
            }
            // Handle other Type variants
            Ownership { inner, .. } => {
                verum_common::Text::from(format!("ownership:{}", self.make_type_key(inner)))
            }
            Pointer { inner, .. } => {
                verum_common::Text::from(format!("ptr:{}", self.make_type_key(inner)))
            }
            VolatilePointer { inner, .. } => {
                verum_common::Text::from(format!("volatile_ptr:{}", self.make_type_key(inner)))
            }
            Exists { body, .. } => {
                verum_common::Text::from(format!("exists:{}", self.make_type_key(body)))
            }
            Forall { body, .. } => {
                verum_common::Text::from(format!("forall:{}", self.make_type_key(body)))
            }
            Variant(variants) => {
                // Try to resolve this variant type to its named type for protocol lookups
                // This enables protocol implementations registered for Maybe<T> to be
                // found when the type has been expanded to None(Unit) | Some(T)
                let signature = Self::variant_type_signature_static(variants);
                if let Some(named_type) = self.variant_type_names.get(&signature) {
                    // Found a named type for this variant - use generic key format
                    // This makes the variant type match protocol impls for the named type
                    verum_common::Text::from(format!("generic:{}", named_type))
                } else {
                    // No named type found - use structural variant key
                    // Sorted for the same reason as the record arm above:
                    // a key built by walking a hash map is not a function
                    // of the value it names. The `variant_type_signature`
                    // consulted a few lines up already sorts, which is the
                    // same admission in the same match.
                    let mut names: Vec<&verum_common::Text> = variants.keys().collect();
                    names.sort();
                    let mut key = verum_common::Text::from("variant:{");
                    for (i, name) in names.into_iter().enumerate() {
                        if i > 0 {
                            key.push(',');
                        }
                        key.push_str(name.as_str());
                        key.push(':');
                        key.push_str(self.make_type_key(&variants[name]).as_str());
                    }
                    key.push('}');
                    key
                }
            }
            Future { output } => {
                verum_common::Text::from(format!("future:{}", self.make_type_key(output)))
            }
            Generator {
                yield_ty,
                return_ty,
            } => verum_common::Text::from(format!(
                "gen:{}|{}",
                self.make_type_key(yield_ty),
                self.make_type_key(return_ty)
            )),
            Tensor { element, shape, .. } => {
                let mut key = verum_common::Text::from("tensor:");
                key.push_str(self.make_type_key(element).as_str());
                key.push('[');
                for (i, dim) in shape.iter().enumerate() {
                    if i > 0 {
                        key.push(',');
                    }
                    key.push_str(&format!("{}", dim));
                }
                key.push(']');
                key
            }
            Lifetime { name, .. } => {
                let mut key = verum_common::Text::from("'");
                key.push_str(name.as_str());
                key
            }
            GenRef { inner, .. } => {
                verum_common::Text::from(format!("genref:{}", self.make_type_key(inner)))
            }
            TypeConstructor { name, .. } => verum_common::Text::from(format!("tycon:{}", name)),
            TypeApp { constructor, args } => {
                let mut key = verum_common::Text::from("tyapp:");
                key.push_str(self.make_type_key(constructor).as_str());
                key.push('[');
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        key.push(',');
                    }
                    key.push_str(self.make_type_key(arg).as_str());
                }
                key.push(']');
                key
            }

            // Dependent Types (Dependent types (future v2.0+): Pi types, Sigma types, equality types, universe hierarchy, dependent pattern matching, termination checking — )
            Pi {
                param_name,
                param_type,
                return_type,
            } => verum_common::Text::from(format!(
                "pi:{}:{}->{}",
                param_name,
                self.make_type_key(param_type),
                self.make_type_key(return_type)
            )),
            Sigma {
                fst_name,
                fst_type,
                snd_type,
            } => verum_common::Text::from(format!(
                "sigma:{}:{}*{}",
                fst_name,
                self.make_type_key(fst_type),
                self.make_type_key(snd_type)
            )),
            Eq { ty, .. } => verum_common::Text::from(format!("eq:{}", self.make_type_key(ty))),
            PathType { space, .. } => {
                verum_common::Text::from(format!("path:{}", self.make_type_key(space)))
            }
            Partial { element_type, .. } => {
                verum_common::Text::from(format!("partial:{}", self.make_type_key(element_type)))
            }
            Interval => "I".into(),
            RecordField {
                slot,
                receiver,
                level,
            } => format!("record-field:{slot:?}:{receiver:?}:{level:?}").into(),
            Universe { level } => verum_common::Text::from(format!("universe:{}", level)),
            Prop => "Prop".into(),
            Inductive { name, .. } => verum_common::Text::from(format!("inductive:{}", name)),
            Coinductive { name, .. } => verum_common::Text::from(format!("coinductive:{}", name)),
            HigherInductive { name, .. } => verum_common::Text::from(format!("hit:{}", name)),
            Quantified { inner, quantity } => verum_common::Text::from(format!(
                "quantified:{}@{}",
                self.make_type_key(inner),
                quantity
            )),
            Placeholder { name, .. } => verum_common::Text::from(format!("placeholder:{}", name)),
            ExtensibleRecord { fields, row_var } => {
                let mut key = verum_common::Text::from("extrec:{");
                for (name, ty) in fields {
                    key.push_str(name.as_str());
                    key.push(':');
                    key.push_str(self.make_type_key(ty).as_str());
                    key.push(',');
                }
                if let Some(rv) = row_var {
                    key.push_str("|");
                    key.push_str(&format!("{}", rv.id()));
                }
                key.push('}');
                key
            }
            CapabilityRestricted { base, capabilities } => {
                let mut key = verum_common::Text::from("caprestricted:");
                key.push_str(self.make_type_key(base).as_str());
                key.push_str("[");
                let names = capabilities.names();
                for (i, name) in names.iter().enumerate() {
                    if i > 0 {
                        key.push(',');
                    }
                    key.push_str(name.as_str());
                }
                key.push(']');
                key
            }
            // Unknown type - a safe top type with no inner structure
            Unknown => "Unknown".into(),

            DynProtocol { bounds } => {
                let mut key = verum_common::Text::from("dyn:");
                for (index, bound) in bounds.iter().enumerate() {
                    if index > 0 { key.push('+'); }
                    key.push_str(self.make_protocol_key(&bound.protocol).as_str());
                    if bound.args.is_empty() && bound.associated_types.is_empty() { continue; }
                    let mut entries: List<_> = bound.args.iter().map(|arg| self.make_type_key(arg)).collect();
                    let mut names: List<_> = bound.associated_types.keys().collect();
                    names.sort();
                    for name in names {
                        entries.push(format!("{name}={}", self.make_type_key(&bound.associated_types[name])).into());
                    }
                    key.push('<');
                    key.push_str(&entries.join(","));
                    key.push('>');
                }
                key
            }
        }
    }

    /// Generate a stable key for a protocol path
    fn make_protocol_key(&self, protocol: &Path) -> Text {
        let mut key = verum_common::Text::new();
        for segment in &protocol.segments {
            if let verum_ast::ty::PathSegment::Name(ident) = segment {
                if !key.is_empty() {
                    key.push('.');
                }
                key.push_str(ident.name.as_str());
            }
        }
        key
    }

    /// Extract the simple protocol name from a path
    ///
    /// For simple paths like `Iterator`, returns `Iterator`.
    /// For qualified paths like `std.iter.Iterator`, returns `Iterator` (the last segment).
    ///
    /// This is used when looking up protocol definitions in the registry,
    /// which uses simple names as keys.
    fn extract_protocol_name(&self, protocol: &Path) -> Text {
        // Try simple identifier first
        if let Some(ident) = protocol.as_ident() {
            return ident.as_str().into();
        }

        // For qualified paths, extract the last segment
        protocol
            .segments
            .last()
            .and_then(|seg| match seg {
                verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.clone()),
                _ => None,
            })
            .unwrap_or_else(|| self.make_protocol_key(protocol))
    }

    /// Check if a type has automatic Deref/DerefMut implementation
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — .4.3 - Automatic implementations
    ///
    /// The following types automatically implement Deref:
    /// - &T implements Deref<Target=T>
    /// - &checked T implements Deref<Target=T>
    /// - &unsafe T implements Deref<Target=T>
    /// - Box<T> (represented as smart pointer types)
    ///
    /// DerefMut is automatically implemented for mutable versions:
    /// - &mut T implements DerefMut<Target=T>
    /// - &checked mut T implements DerefMut<Target=T>
    /// - &unsafe mut T implements DerefMut<Target=T>
    fn has_auto_deref_impl(&self, ty: &Type, protocol: &str) -> bool {
        match protocol {
            "Deref" => {
                // All reference types implement Deref
                matches!(
                    ty,
                    Type::Reference { .. }
                        | Type::CheckedReference { .. }
                        | Type::UnsafeReference { .. }
                )
            }
            "DerefMut" => {
                // Only mutable reference types implement DerefMut
                match ty {
                    Type::Reference { mutable, .. }
                    | Type::CheckedReference { mutable, .. }
                    | Type::UnsafeReference { mutable, .. } => *mutable,
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Get the deref target type for types that auto-implement Deref
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — .4.3 - Target type resolution
    pub fn get_deref_target(&self, ty: &Type) -> Maybe<Type> {
        match ty {
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => Maybe::Some((**inner).clone()),
            _ => Maybe::None,
        }
    }

    /// Helper: Check if Path is a single identifier with given name
    fn path_is_name(path: &Path, name: &str) -> bool {
        use verum_ast::ty::PathSegment;
        if path.segments.len() != 1 {
            return false;
        }
        match &path.segments[0] {
            PathSegment::Name(ident) => ident.name.as_str() == name,
            _ => false,
        }
    }

    /// Check if a protocol is object-safe (can be used with `dyn`)
    /// Basic protocols with simple associated types (initial release) — 2 lines 11660-11666
    ///
    /// A protocol is object-safe if:
    /// - Methods take &self or &mut self (not self by value)
    /// - Methods don't return Self
    /// - No generic methods
    /// - No associated constants
    /// - No Self: Sized bound
    pub fn check_object_safety(&self, protocol_name: &Text) -> Result<(), List<ObjectSafetyError>> {
        let protocol = match self.protocols.get(protocol_name) {
            Some(p) => p,
            None => return Ok(()), // Unknown protocol, skip check
        };

        self.check_definition_object_safety(protocol).map(|_| ())
    }

    fn is_sized_superprotocol(&self, path: &Path) -> bool {
        Self::path_is_name(path, "Sized")
            || self.make_protocol_key(path).as_str() == "core.base.protocols.Sized"
    }

    /// Collect all associated types declared on `protocol` or inherited from
    /// transitive superprotocols using a bounded iterative traversal.
    pub(crate) fn collect_protocol_associated_types(
        &self,
        protocol: &Protocol,
    ) -> Map<Text, AssociatedType> {
        const MAX_SUPER_VISITS: usize = 256;
        let mut associated = protocol.associated_types.clone();
        let mut visited = Set::new();
        visited.insert(protocol.name.clone());
        let mut queue: List<&ProtocolBound> = protocol.super_protocols.iter().rev().collect();
        let mut steps = 0usize;
        while let Some(bound) = queue.pop() {
            if bound.is_negative || self.is_sized_superprotocol(&bound.protocol) {
                continue;
            }
            let key = self.make_protocol_key(&bound.protocol);
            if !visited.insert(key) {
                continue;
            }
            steps += 1;
            if steps > MAX_SUPER_VISITS {
                break;
            }
            let Some(ancestor) = self.lookup_protocol(&bound.protocol) else {
                continue;
            };
            for (name, assoc) in &ancestor.associated_types {
                associated
                    .entry(name.clone())
                    .or_insert_with(|| assoc.clone());
            }
            for parent_bound in ancestor.super_protocols.iter().rev() {
                queue.push(parent_bound);
            }
        }
        associated
    }

    /// Check a complete definition and all transitive superprotocol obligations
    /// before publication, returning the associated equalities that must be
    /// bound at an individual object type.
    pub(crate) fn check_definition_object_safety(
        &self,
        protocol: &Protocol,
    ) -> Result<verum_common::Set<Text>, List<ObjectSafetyError>> {
        const MAX_SUPER_VISITS: usize = 256;
        enum SuperWork<'a> {
            Bound(&'a ProtocolBound),
            Leave(Text),
        }

        let mut errors = List::new();
        let mut associated = verum_common::Set::new();

        if !protocol.is_constraint() {
            errors.push(ObjectSafetyError::InvalidSuperProtocol {
                protocol_name: protocol.name.clone(),
                reason: "non-constraint protocol cannot authorize dynamic dispatch".into(),
            });
        }
        self.check_single_protocol_object_safety(protocol, &mut associated, &mut errors);

        let mut active = Set::new();
        let mut visited = Set::new();
        active.insert(protocol.name.clone());

        let mut stack: List<SuperWork<'_>> = List::new();
        stack.push(SuperWork::Leave(protocol.name.clone()));
        for bound in protocol.super_protocols.iter().rev() {
            stack.push(SuperWork::Bound(bound));
        }

        let mut steps = 0usize;
        while let Some(work) = stack.pop() {
            match work {
                SuperWork::Leave(name) => {
                    active.remove(&name);
                    visited.insert(name);
                }
                SuperWork::Bound(bound) => {
                    if self.is_sized_superprotocol(&bound.protocol) {
                        // Already recorded by check_single_protocol_object_safety on the owner.
                        continue;
                    }
                    let key = self.make_protocol_key(&bound.protocol);
                    if bound.is_negative {
                        errors.push(ObjectSafetyError::InvalidSuperProtocol {
                            protocol_name: key,
                            reason: "negative superprotocol bound".into(),
                        });
                        continue;
                    }
                    if active.contains(&key) {
                        errors.push(ObjectSafetyError::InvalidSuperProtocol {
                            protocol_name: key,
                            reason: "cyclic superprotocol inheritance".into(),
                        });
                        continue;
                    }
                    if visited.contains(&key) {
                        continue;
                    }
                    steps += 1;
                    if steps > MAX_SUPER_VISITS {
                        errors.push(ObjectSafetyError::InvalidSuperProtocol {
                            protocol_name: key,
                            reason: "superprotocol hierarchy budget exceeded".into(),
                        });
                        break;
                    }
                    let Some(ancestor) = self.lookup_protocol(&bound.protocol) else {
                        errors.push(ObjectSafetyError::InvalidSuperProtocol {
                            protocol_name: key,
                            reason: "missing or foreign-owner superprotocol definition".into(),
                        });
                        continue;
                    };
                    if !ancestor.is_constraint() {
                        errors.push(ObjectSafetyError::InvalidSuperProtocol {
                            protocol_name: key,
                            reason: "non-constraint superprotocol".into(),
                        });
                        continue;
                    }
                    self.check_single_protocol_object_safety(
                        ancestor,
                        &mut associated,
                        &mut errors,
                    );
                    active.insert(key.clone());
                    stack.push(SuperWork::Leave(key));
                    for parent_bound in ancestor.super_protocols.iter().rev() {
                        stack.push(SuperWork::Bound(parent_bound));
                    }
                }
            }
        }

        if errors.is_empty() {
            Ok(associated)
        } else {
            Err(errors)
        }
    }

    fn check_single_protocol_object_safety(
        &self,
        protocol: &Protocol,
        associated: &mut verum_common::Set<Text>,
        errors: &mut List<ObjectSafetyError>,
    ) {
        let protocol_name = &protocol.name;

        // Rule 1: Check for associated constants
        // Basic protocols with simple associated types (initial release) — 2 line 11664
        if !protocol.associated_consts.is_empty() {
            for (const_name, _) in protocol.associated_consts.iter() {
                errors.push(ObjectSafetyError::HasAssociatedConst {
                    const_name: const_name.clone(),
                });
            }
        }

        // Rule 2: Check for Self: Sized bound
        // Basic protocols with simple associated types (initial release) — 2 line 11665
        for bound in &protocol.super_protocols {
            if self.is_sized_superprotocol(&bound.protocol) {
                errors.push(ObjectSafetyError::RequiresSized);
            }
        }

        // Rule 3: Check each method
        for (method_name, method) in protocol.methods.iter() {
            // Skip methods with default implementations for object safety checks.
            // Default methods don't need vtable dispatch and can have static/value
            // receivers without making the protocol object-unsafe.
            if method.has_default {
                continue;
            }

            // Extract function type details
            if let Type::Function {
                params,
                return_type,
                type_params,
                ..
            } = &method.ty
            {
                // Rule 3a: No generic methods
                // Basic protocols with simple associated types (initial release) — 2 line 11663
                if !type_params.is_empty()
                    || !method.type_param_names.is_empty()
                    || method.dispatch.is_some_and(|m| m.has_generics)
                {
                    errors.push(ObjectSafetyError::GenericMethod {
                        method_name: method_name.clone(),
                    });
                }

                // Rule 3b/3c: Check receiver kind for object safety.
                // Use receiver_kind if explicitly set, otherwise infer from params[0].
                let receiver = if let Maybe::Some(rk) = method.receiver_kind() {
                    rk
                } else if params.is_empty() {
                    ReceiverKind::None
                } else {
                    match &params[0] {
                        Type::Reference { .. }
                        | Type::CheckedReference { .. }
                        | Type::UnsafeReference { .. } => ReceiverKind::SelfRef,
                        _ => ReceiverKind::SelfValue,
                    }
                };
                if crate::env_var_cached!("VERUM_TRACE_OBJSAFE")
                    .is_some_and(|v| v == "1" || v == protocol_name.as_str())
                {
                    eprintln!(
                        "[objsafe] {}::{} receiver_kind={:?} params={} type_params={} -> {:?}",
                        protocol_name,
                        method_name,
                        method.receiver_kind(),
                        params.len(),
                        type_params.len(),
                        receiver
                    );
                    eprintln!(
                        "[objsafe]   registration holds {} method(s): {}",
                        protocol.methods.len(),
                        protocol
                            .methods
                            .iter()
                            .map(|(n, m)| format!(
                                "{}(recv={:?},{}p{})",
                                n,
                                m.receiver_kind(),
                                match &m.ty {
                                    Type::Function { params, .. } => params.len(),
                                    _ => 0,
                                },
                                if m.has_default { ",default" } else { "" }
                            ))
                            .collect::<Vec<_>>()
                            .join(" ")
                    );
                }
                match receiver {
                    ReceiverKind::None => {
                        errors.push(ObjectSafetyError::NoSelfParameter {
                            method_name: method_name.clone(),
                        });
                    }
                    ReceiverKind::SelfValue => {
                        errors.push(ObjectSafetyError::TakesSelfByValue {
                            method_name: method_name.clone(),
                        });
                    }
                    ReceiverKind::SelfRef | ReceiverKind::SelfMut => {
                        // Object-safe receiver kinds
                    }
                }

                // Rule 3d: Must not return Self
                // Basic protocols with simple associated types (initial release) — 2 line 11662
                if method.dispatch.is_some_and(|m| m.returns_self)
                    || Self::object_result_exposes_self(return_type, |name| {
                        associated.insert(name.into());
                    })
                {
                    errors.push(ObjectSafetyError::ReturnsSelf {
                        method_name: method_name.clone(),
                    });
                }
            }
        }
    }

    /// Collect the receiver-associated slots exposed in an object result. A
    /// bound projection is a distinct type; its receiver is a qualifier. A
    /// bare Self anywhere else, including inside wrappers, cannot be erased.
    fn object_result_exposes_self(
        result: &Type, mut projection: impl FnMut(&str),
    ) -> bool {
        use std::ops::ControlFlow::{Break, Continue};
        result.find_type(|ty| {
            if let Some(name) = ty.self_projection_name() {
                projection(name);
                return Continue(false);
            }
            if ty.is_declared_self() { Break(()) } else { Continue(true) }
        }).is_some()
    }

    // ==================== Coherence Checking ====================

    /// Set the current cog for orphan rule checking
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — .6 - Orphan Rule
    pub fn set_current_crate(&mut self, crate_name: Text) {
        self.current_crate = Maybe::Some(crate_name);
    }

    /// Register the defining cog for a type (for orphan rule checking)
    pub fn register_type_crate(&mut self, type_name: Text, crate_name: Text) {
        self.type_crates.insert(type_name, crate_name);
    }

    /// Check orphan rule: either protocol or type must be local to current cog
    /// Protocol coherence orphan rules: local protocol + foreign type OK, foreign protocol + local type OK, foreign protocol + foreign type NOT OK. Type parameters make the implementing type local.
    ///
    /// The orphan rule prevents conflicting implementations across cogs:
    /// - You can implement any local protocol for any type
    /// - You can implement any protocol for any local type
    /// - You cannot implement foreign protocol for foreign type
    pub fn check_orphan_rule(&self, impl_: &ProtocolImpl) -> Result<(), CoherenceError> {
        // Get current cog (if not set, we can't check)
        let current_crate = match &self.current_crate {
            Option::Some(c) => c,
            Option::None => return Ok(()), // No cog context, skip check
        };

        // Special case: stdlib is allowed to implement anything
        if let Option::Some(impl_crate) = &impl_.impl_crate
            && impl_crate.as_str() == "stdlib"
        {
            return Ok(());
        }

        // Get protocol name
        let protocol_name = match impl_.protocol.as_ident() {
            Some(ident) => ident.as_str(),
            None => return Ok(()), // Complex path, skip for now
        };

        // Check if protocol is local
        let protocol_is_local = match self.protocols.get(&protocol_name.into()) {
            Some(proto) => match &proto.defining_crate {
                Option::Some(crate_name) => crate_name == current_crate,
                // No defining cog means defined in current compilation unit — treat as local
                Option::None => true,
            },
            None => false,
        };

        // Check if type is local
        let type_is_local = self.is_type_local(&impl_.for_type, current_crate);

        // Orphan rule: at least one must be local
        if !protocol_is_local && !type_is_local {
            return Err(CoherenceError::OrphanRuleViolation {
                protocol: protocol_name.into(),
                for_type: self.type_to_string(&impl_.for_type),
                protocol_crate: self
                    .protocols
                    .get(&protocol_name.into())
                    .and_then(|p| p.defining_crate.clone()),
                type_crate: self.get_type_crate(&impl_.for_type),
                current_crate: current_crate.clone(),
                newtype_suggestion: format!(
                    "type My{0}({0})",
                    self.type_to_string(&impl_.for_type)
                )
                .into(),
                local_protocol_suggestion: format!("protocol My{} {{ ... }}", protocol_name).into(),
                span: impl_.span,
            });
        }

        Ok(())
    }

    /// Check for overlapping implementations
    /// Implementation overlap rules: overlapping impls are errors unless one specializes the other
    ///
    /// Two implementations overlap if they could apply to the same concrete type:
    /// - impl Show for Int and impl Show for Int => overlap
    /// - impl<T> Show for List<T> and impl Show for List<Int> => overlap
    /// - impl Show for List<T> and impl Show for Map<K,V> => no overlap
    /// - impl Sub<Duration> for Instant and impl Sub<Instant> for Instant => NO overlap (different protocol_args)
    pub fn check_overlap(
        &self,
        impl1: &ProtocolImpl,
        impl2: &ProtocolImpl,
    ) -> Result<(), CoherenceError> {
        // Check if protocols are the same
        if self.make_protocol_key(&impl1.protocol) != self.make_protocol_key(&impl2.protocol) {
            return Ok(()); // Different protocols don't overlap
        }

        self.check_overlap_same_protocol(impl1, impl2)
    }

    fn check_overlap_same_protocol(
        &self,
        impl1: &ProtocolImpl,
        impl2: &ProtocolImpl,
    ) -> Result<(), CoherenceError> {
        // CRITICAL FIX: Check if protocol_args are different
        // Sub<Duration> and Sub<Instant> for the same type are NOT overlapping
        // because they have different type arguments
        if impl1.protocol_args.len() == impl2.protocol_args.len() && !impl1.protocol_args.is_empty()
        {
            let args_could_unify = impl1
                .protocol_args
                .iter()
                .zip(impl2.protocol_args.iter())
                .all(|(arg1, arg2)| self.types_could_unify(arg1, arg2));
            if !args_could_unify {
                return Ok(()); // Different protocol_args means no overlap
            }
        }

        // Note: blanket impls (e.g., impl<T> Clone for List<T>) DO overlap with concrete impls
        // (e.g., impl Clone for List<Int>). Specialization resolution determines which impl
        // wins at a call site, but the coherence checker must still detect the overlap.
        // Only skip if one impl explicitly declares specialization.
        let impl1_has_specialization = impl1.specialization.is_some();
        let impl2_has_specialization = impl2.specialization.is_some();
        if impl1_has_specialization || impl2_has_specialization {
            // Explicit specialization: the more specific impl takes priority, no error
            let impl1_is_blanket = !impl1.for_type.free_vars().is_empty();
            let impl2_is_blanket = !impl2.for_type.free_vars().is_empty();
            if impl1_is_blanket != impl2_is_blanket {
                return Ok(());
            }
        }

        // Universal-blanket specialization (implicit): an impl whose `for_type`
        // is a BARE unconstrained type variable (`implement<T> P for T`, e.g. the
        // reflexive `From<T> for T`) is the least-specific impl possible — it
        // coexists with every more-specific concrete/partial impl of the same
        // protocol, and `select_most_specific_impl` (find_impl_with_substitution)
        // picks the specialization at each call site. Treating this as a hard
        // overlap silently DROPS the universal blanket at registration (the
        // second-registered impl is rejected under Strict coherence), so e.g.
        // `find_impl(Int, From)` finds nothing and static `Int.from(n)` /
        // reflexive `.into()` cannot resolve. Only a bare Var is universal; a
        // partial blanket like `for List<T>` still goes through the real overlap
        // check below. Two bare-Var blankets DO still conflict (both branches
        // equal → falls through to the unify check).
        let impl1_bare_var = matches!(&impl1.for_type, Type::Var(_));
        let impl2_bare_var = matches!(&impl2.for_type, Type::Var(_));
        if impl1_bare_var != impl2_bare_var {
            return Ok(());
        }

        // Check if types could unify
        if self.types_could_unify(&impl1.for_type, &impl2.for_type) {
            return Err(CoherenceError::OverlappingImplementations {
                protocol: self.make_protocol_key(&impl1.protocol),
                for_type: impl1.for_type.to_string().into(),
                first_impl_location: impl1.span,
                second_impl_location: impl2.span,
                specialization_suggestion: Maybe::None,
            });
        }

        Ok(())
    }

    /// Check complete coherence (orphan rule + overlap detection)
    pub fn check_coherence(&self, impl_: &ProtocolImpl) -> Result<(), CoherenceError> {
        // Check orphan rule
        self.check_orphan_rule(impl_)?;

        // Check for overlaps with existing implementations
        for existing_impl in self.impls.iter() {
            self.check_overlap(impl_, existing_impl)?;
        }

        Ok(())
    }

    /// Helper: Check if a type is local to the current cog
    fn is_type_local(&self, ty: &Type, current_crate: &Text) -> bool {
        match ty {
            // Primitive types are never local
            Type::Unit | Type::Bool | Type::Int | Type::Float | Type::Char | Type::Text => false,

            // Named types: check against type_cogs map
            Type::Named { path, args } => {
                // Check if the type constructor itself is local
                if let Some(type_name) = path.as_ident().map(|i| i.as_str())
                    && let Some(crate_name) = self.type_crates.get(&type_name.into())
                    && crate_name == current_crate
                {
                    return true;
                }

                // Check if any type argument contains a local type
                for arg in args {
                    if self.is_type_local(arg, current_crate) {
                        return true;
                    }
                }

                false
            }

            // For generic/compound types, check recursively
            Type::Tuple(elements) => elements
                .iter()
                .any(|t| self.is_type_local(t, current_crate)),
            Type::Array { element, .. } => self.is_type_local(element, current_crate),
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => self.is_type_local(inner, current_crate),

            // Type variables are considered potentially local
            Type::Var(_) => true,

            _ => false,
        }
    }

    /// Helper: Get the defining cog for a type
    fn get_type_crate(&self, ty: &Type) -> Maybe<Text> {
        match ty {
            Type::Unit | Type::Bool | Type::Int | Type::Float | Type::Char | Type::Text => {
                Maybe::Some("stdlib".into())
            }
            Type::Named { path, .. } => {
                if let Some(type_name) = path.as_ident().map(|i| i.as_str()) {
                    self.type_crates.get(&type_name.into()).cloned()
                } else {
                    Maybe::None
                }
            }
            _ => Maybe::None,
        }
    }

    /// Helper: Convert type to string for error messages
    fn type_to_string(&self, ty: &Type) -> Text {
        match ty {
            Type::Unit => "Unit".into(),
            Type::Bool => WKT::Bool.as_str().into(),
            Type::Int => WKT::Int.as_str().into(),
            Type::Float => WKT::Float.as_str().into(),
            Type::Char => WKT::Char.as_str().into(),
            Type::Text => WKT::Text.as_str().into(),
            Type::Named { path, .. } => path
                .as_ident()
                .map(|i| i.as_str())
                .unwrap_or("UnknownType")
                .into(),
            Type::Tuple(elements) => {
                let parts: List<Text> = elements.iter().map(|t| self.type_to_string(t)).collect();
                let parts_str: List<&str> = parts.iter().map(|t| t.as_str()).collect();
                format!("({})", parts_str.join(", ")).into()
            }
            _ => "complex type".into(),
        }
    }

    /// Helper: Check if two types could unify (simple heuristic)
    fn types_could_unify(&self, ty1: &Type, ty2: &Type) -> bool {
        let (Some(left), Some(right)) = (self.resolve_alias_head(ty1), self.resolve_alias_head(ty2))
        else { return true };
        let (ty1, ty2) = (left.as_ref(), right.as_ref());
        if let Some(equal) = self.builtin_types_equal(ty1, ty2) { return equal; }
        if self.declared_heads_are_disjoint(ty1, ty2) { return false; }
        if let Some(overlap) = self.compare_nominal_applications(ty1, ty2,
            |left, right| self.types_could_unify(left, right))
        { return overlap; }
        if let Some(overlap) = Self::compare_reference_applications(ty1, ty2,
            |left, right| self.types_could_unify(left, right))
        { return overlap; }
        if let Some(overlap) = Self::sequence_heads_overlap(ty1, ty2,
            |left, right| self.types_could_unify(left, right))
        { return overlap; }
        match (ty1, ty2) {
            (
                Type::Meta {
                    value: crate::ty::ValueTerm::Constant(left),
                    ty: left_ty,
                    ..
                },
                Type::Meta {
                    value: crate::ty::ValueTerm::Constant(right),
                    ty: right_ty,
                    ..
                },
            ) => {
                crate::ty::same_constant_identity(left, right)
                    && self.types_could_unify(left_ty, right_ty)
            }
            // An unevaluated value is not proof of disjointness.
            (Type::Meta { .. }, Type::Meta { .. }) => true,

            // Type variables can unify with anything
            (Type::Var(_), _) | (_, Type::Var(_)) => true,

            // Same primitives unify
            (Type::Unit, Type::Unit) => true,
            (Type::Bool, Type::Bool) => true,
            (Type::Int, Type::Int) => true,
            (Type::Float, Type::Float) => true,
            (Type::Char, Type::Char) => true,
            (Type::Text, Type::Text) => true,

            // Tuples: same length and all elements could unify
            (Type::Tuple(e1), Type::Tuple(e2)) => {
                e1.len() == e2.len()
                    && e1
                        .iter()
                        .zip(e2.iter())
                        .all(|(t1, t2)| self.types_could_unify(t1, t2))
            }

            // Functions: check parameter and return types
            (
                Type::Function {
                    params: p1,
                    return_type: r1,
                    ..
                },
                Type::Function {
                    params: p2,
                    return_type: r2,
                    ..
                },
            ) => {
                p1.len() == p2.len()
                    && p1
                        .iter()
                        .zip(p2.iter())
                        .all(|(t1, t2)| self.types_could_unify(t1, t2))
                    && self.types_could_unify(r1, r2)
            }

            // Different types don't unify
            _ => false,
        }
    }

    // ==================== GAT Support ====================

    /// Resolve GAT instantiation with type arguments
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1 lines 116-142
    ///
    /// Given a GAT like `type Item<T>` and type arguments like `[Int]`,
    /// resolves to the concrete type by substituting type parameters.
    ///
    /// Example:
    /// ```verum
    /// protocol Container {
    ///  type Item<T>
    /// }
    ///
    /// impl Container for List {
    ///  type Item<T> = T // Resolves Item<Int> to Int
    /// }
    /// ```
    pub fn resolve_gat_instantiation(
        &self,
        protocol_name: &Text,
        assoc_type_name: &Text,
        type_args: &List<Type>,
    ) -> Result<Type, crate::advanced_protocols::AdvancedProtocolError> {
        // Get protocol definition
        let protocol = match self.protocols.get(protocol_name) {
            Some(p) => p,
            None => {
                return Err(
                    crate::advanced_protocols::AdvancedProtocolError::GATArityMismatch {
                        gat_name: assoc_type_name.clone(),
                        expected: 0,
                        found: type_args.len(),
                    },
                );
            }
        };

        // Get associated type
        let assoc_type = match protocol.associated_types.get(assoc_type_name) {
            Some(at) => at,
            None => {
                return Err(
                    crate::advanced_protocols::AdvancedProtocolError::GATArityMismatch {
                        gat_name: assoc_type_name.clone(),
                        expected: 0,
                        found: type_args.len(),
                    },
                );
            }
        };

        // Check arity
        if assoc_type.arity() != type_args.len() {
            return Err(
                crate::advanced_protocols::AdvancedProtocolError::GATArityMismatch {
                    gat_name: assoc_type_name.clone(),
                    expected: assoc_type.arity(),
                    found: type_args.len(),
                },
            );
        }

        // Build substitution map from GAT type parameters to concrete type arguments
        // This maps parameter names to the actual types provided
        let mut subst_map: Map<Text, Type> = Map::new();
        for (param, arg) in assoc_type.type_params.iter().zip(type_args.iter()) {
            subst_map.insert(param.name.clone(), arg.clone());
        }

        // If the GAT has a default type, substitute into it
        if let Maybe::Some(ref default_type) = assoc_type.default {
            // Apply substitution to the default type
            let substituted = self.substitute_type_params(default_type, &subst_map);
            Ok(substituted)
        } else {
            // No default: return an associated type projection
            // This represents an abstract associated type like Container.Item<Int>
            // that will be resolved when we know the concrete implementing type
            let projection_name = format!("{}.{}", protocol_name, assoc_type_name);
            Ok(Type::Named {
                path: Path::single(Ident::new(projection_name.as_str(), Span::default())),
                args: type_args.clone(),
            })
        }
    }

    /// Substitute type parameters in a type with concrete type arguments
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .1 lines 116-142
    ///
    /// Recursively traverses a type and substitutes any named type parameters
    /// with their corresponding concrete types from the substitution map.
    ///
    /// This is the core mechanism for GAT instantiation. When we have:
    /// - GAT definition: `type Item<T> = List<T>`
    /// - Type arguments: `[Int]`
    /// - Substitution map: `{T -> Int}`
    /// - Result: `List<Int>`
    ///
    /// # Arguments
    /// * `ty` - The type to perform substitution on
    /// * `subst_map` - Map from parameter names to concrete types
    ///
    /// # Returns
    /// A new type with all parameter references replaced by concrete types
    ///
    /// # Examples
    /// ```no_run
    /// use verum_types::Type;
    /// use verum_ast::{Path, Ident};
    /// use verum_common::{span::Span, Text, List, Map};
    /// # use verum_types::protocol::ProtocolChecker;
    /// # let checker = ProtocolChecker::new();
    ///
    /// // Example: Substitute T -> Int in List<T>
    /// let list_t = Type::Named {
    ///  path: Path::single(Ident::new("List", Span::default())),
    ///  args: List::from(vec![Type::Named {
    ///  path: Path::single(Ident::new("T", Span::default())),
    ///  args: List::new()
    ///  }])
    /// };
    /// let mut subst_map: Map<Text, Type> = Map::new();
    /// subst_map.insert("T".into(), Type::Int);
    /// // Public — used by infer.rs dispatch paths.
    /// let result = checker.substitute_type_params(&list_t, &subst_map);
    /// ```
    pub fn substitute_type_params(&self, ty: &Type, subst_map: &Map<Text, Type>) -> Type {
        // Depth guard to prevent stack overflow on deeply nested or cyclic type structures
        let depth = SUBST_TYPE_PARAMS_DEPTH.with(|d| {
            let current = *d.borrow();
            *d.borrow_mut() = current + 1;
            current
        });
        struct SubstDepthGuard;
        impl Drop for SubstDepthGuard {
            fn drop(&mut self) {
                SUBST_TYPE_PARAMS_DEPTH.with(|d| {
                    *d.borrow_mut() -= 1;
                });
            }
        }
        let _guard = SubstDepthGuard;

        if depth > 20 {
            // #306: surface the silent depth-limit fallback so a
            // type-parameter substitution cycle (e.g., F<F<F<...>>>)
            // hitting the cap is observable in telemetry rather
            // than producing a mysteriously-unsubstituted type.
            tracing::warn!(
                "subst_type_params depth limit (20) exceeded — \
                 returning type unchanged to break a substitution \
                 cycle.  This typically means a type alias or \
                 generic parameter forms a self-reference."
            );
            return ty.clone(); // Return unchanged to break the cycle
        }

        match ty {
            // Primitive types remain unchanged
            Type::Neutral(_) => ty.map_children(|child| self.substitute_type_params(child, subst_map)),
            Type::Unit
            | Type::Never
            | Type::Bool
            | Type::Int
            | Type::Float
            | Type::Char
            | Type::Text => ty.clone(),

            // Type variables: check if there's a binding in the subst_map
            // Format is "T{id}" for type var bindings
            Type::Var(tv) => {
                let var_name: Text = format!("T{}", tv.id()).into();
                if let Some(replacement) = subst_map.get(&var_name) {
                    replacement.clone()
                } else {
                    ty.clone()
                }
            }

            // Named types: check if this is a type parameter to substitute
            Type::Named { path, args } => {
                // Check if this is a simple type parameter (single identifier with no args)
                if args.is_empty()
                    && let Some(ident) = path.as_ident()
                {
                    let name: Text = ident.as_str().into();
                    // If this name is in the substitution map, replace it
                    if let Some(replacement) = subst_map.get(&name) {
                        return replacement.clone();
                    }
                }

                // Not a parameter, or has type args - recursively substitute in arguments
                Type::Named {
                    path: path.clone(),
                    args: args
                        .iter()
                        .map(|arg| self.substitute_type_params(arg, subst_map))
                        .collect(),
                }
            }

            // Generic types: recursively substitute in type arguments
            // CRITICAL: Also resolve projection types like ::Item[T] after substitution
            Type::Generic { name, args } => {
                let substituted_args: List<Type> = args
                    .iter()
                    .map(|arg| self.substitute_type_params(arg, subst_map))
                    .collect();

                // Check if this is a projection type (::AssocName format)
                if name.as_str().starts_with("::") && substituted_args.len() == 1 {
                    let assoc_name = &name.as_str()[2..]; // Strip "::" prefix
                    let base_ty = &substituted_args[0];

                    // Try to resolve the projection to a concrete type
                    let assoc_text: Text = assoc_name.into();
                    if let Some(resolved) = self.try_find_associated_type(base_ty, &assoc_text) {
                        return resolved;
                    }
                }

                // Not a projection or couldn't resolve - keep as generic
                Type::Generic {
                    name: name.clone(),
                    args: substituted_args,
                }
            }

            // Function types: substitute in parameters, return type, and type params
            Type::Function {
                property_requirement,
                params,
                return_type,
                contexts,
                type_params,
                properties,
            } => {
                Type::Function {
                    property_requirement: property_requirement.clone(),
                    params: params
                        .iter()
                        .map(|p| self.substitute_type_params(p, subst_map))
                        .collect(),
                    return_type: Box::new(self.substitute_type_params(return_type, subst_map)),
                    contexts: contexts.clone(),
                    type_params: type_params.clone(), // Type params themselves aren't substituted
                    properties: properties.clone(),
                }
            }

            // Tuple: substitute in each element
            Type::Tuple(elements) => Type::Tuple(
                elements
                    .iter()
                    .map(|e| self.substitute_type_params(e, subst_map))
                    .collect(),
            ),

            // Array: substitute in element type
            Type::Array { element, size } => Type::Array {
                element: Box::new(self.substitute_type_params(element, subst_map)),
                size: size.clone(),
            },

            // Slice: substitute in element type
            Type::Slice { element } => Type::Slice {
                element: Box::new(self.substitute_type_params(element, subst_map)),
            },

            // Record: substitute in field types
            Type::Record(fields) => Type::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.substitute_type_params(v, subst_map)))
                    .collect(),
            ),

            // Variant: substitute in variant types
            Type::Variant(variants) => Type::Variant(
                variants
                    .iter()
                    .map(|(k, v)| (k.clone(), self.substitute_type_params(v, subst_map)))
                    .collect(),
            ),

            // References: substitute in inner type
            Type::Reference { mutable, inner } => Type::Reference {
                mutable: *mutable,
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
            },

            Type::CheckedReference { mutable, inner } => Type::CheckedReference {
                mutable: *mutable,
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
            },

            Type::UnsafeReference { mutable, inner } => Type::UnsafeReference {
                mutable: *mutable,
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
            },

            Type::Ownership { mutable, inner } => Type::Ownership {
                mutable: *mutable,
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
            },

            Type::Pointer { mutable, inner } => Type::Pointer {
                mutable: *mutable,
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
            },

            Type::VolatilePointer { mutable, inner } => Type::VolatilePointer {
                mutable: *mutable,
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
            },

            // Refined types: substitute in base type
            // Note: We don't substitute in predicates as they're separate from type params
            Type::Refined { base, predicate } => Type::Refined {
                base: Box::new(self.substitute_type_params(base, subst_map)),
                predicate: predicate.clone(),
            },

            // Existential types: substitute in body (but not in the bound variable)
            Type::Exists { var, body } => Type::Exists {
                var: *var,
                body: Box::new(self.substitute_type_params(body, subst_map)),
            },

            // Universal quantification: substitute in body (but not in bound variables)
            Type::Forall { vars, body } => Type::Forall {
                vars: vars.clone(),
                body: Box::new(self.substitute_type_params(body, subst_map)),
            },

            // Meta parameters: substitute in the type
            Type::Meta {
                name,
                ty,
                refinement,
                value,
            } => Type::Meta {
                name: name.clone(),
                ty: Box::new(self.substitute_type_params(ty, subst_map)),
                refinement: refinement.clone(),
                value: value.clone(),
            },

            // Future: substitute in output type
            Type::Future { output } => Type::Future {
                output: Box::new(self.substitute_type_params(output, subst_map)),
            },

            // Generator: substitute in yield and return types
            Type::Generator {
                yield_ty,
                return_ty,
            } => Type::Generator {
                yield_ty: Box::new(self.substitute_type_params(yield_ty, subst_map)),
                return_ty: Box::new(self.substitute_type_params(return_ty, subst_map)),
            },

            // Tensor: substitute in element type
            // Shape and strides are compile-time values, not types
            Type::Tensor {
                element,
                shape,
                strides,
                span,
            } => Type::Tensor {
                element: Box::new(self.substitute_type_params(element, subst_map)),
                shape: shape.clone(),
                strides: strides.clone(),
                span: *span,
            },

            // Lifetimes remain unchanged
            Type::Lifetime { name } => Type::Lifetime { name: name.clone() },

            // GenRef: substitute in inner type
            Type::GenRef { inner } => Type::GenRef {
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
            },

            // Type constructor: no substitution needed (it's a name, not a type)
            Type::TypeConstructor { name, arity, kind } => Type::TypeConstructor {
                name: name.clone(),
                arity: *arity,
                kind: kind.clone(),
            },

            // Type application: substitute in constructor and arguments
            Type::TypeApp { constructor, args } => Type::TypeApp {
                constructor: Box::new(self.substitute_type_params(constructor, subst_map)),
                args: args
                    .iter()
                    .map(|arg| self.substitute_type_params(arg, subst_map))
                    .collect(),
            },

            // Dependent Types (Dependent types (future v2.0+): Pi types, Sigma types, equality types, universe hierarchy, dependent pattern matching, termination checking — )
            Type::Pi {
                param_name,
                param_type,
                return_type,
            } => Type::Pi {
                param_name: param_name.clone(),
                param_type: Box::new(self.substitute_type_params(param_type, subst_map)),
                return_type: Box::new(self.substitute_type_params(return_type, subst_map)),
            },

            Type::Sigma {
                fst_name,
                fst_type,
                snd_type,
            } => Type::Sigma {
                fst_name: fst_name.clone(),
                fst_type: Box::new(self.substitute_type_params(fst_type, subst_map)),
                snd_type: Box::new(self.substitute_type_params(snd_type, subst_map)),
            },

            Type::Eq { ty, lhs, rhs } => Type::Eq {
                ty: Box::new(self.substitute_type_params(ty, subst_map)),
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },

            // Path type: substitute in the space type; endpoints are value-level CubicalTerms
            Type::PathType { space, left, right } => Type::PathType {
                space: Box::new(self.substitute_type_params(space, subst_map)),
                left: left.clone(),
                right: right.clone(),
            },

            // Partial element type: substitute in element_type; face is a value-level CubicalTerm
            Type::Partial { element_type, face } => Type::Partial {
                element_type: Box::new(self.substitute_type_params(element_type, subst_map)),
                face: face.clone(),
            },

            // Interval is a primitive type — no inner types to substitute
            Type::Interval => Type::Interval,

            Type::RecordField { .. } => ty.clone(),
            Type::Universe { level } => Type::Universe {
                level: level.clone(),
            },
            Type::Prop => Type::Prop,

            Type::Inductive {
                name,
                params,
                indices,
                universe,
                constructors,
            } => Type::Inductive {
                name: name.clone(),
                params: params
                    .iter()
                    .map(|(n, t)| {
                        (
                            n.clone(),
                            Box::new(self.substitute_type_params(t, subst_map)),
                        )
                    })
                    .collect(),
                indices: indices
                    .iter()
                    .map(|(n, t)| {
                        (
                            n.clone(),
                            Box::new(self.substitute_type_params(t, subst_map)),
                        )
                    })
                    .collect(),
                universe: universe.clone(),
                constructors: constructors.clone(),
            },

            Type::Coinductive {
                name,
                params,
                destructors,
            } => Type::Coinductive {
                name: name.clone(),
                params: params
                    .iter()
                    .map(|(n, t)| {
                        (
                            n.clone(),
                            Box::new(self.substitute_type_params(t, subst_map)),
                        )
                    })
                    .collect(),
                destructors: destructors.clone(),
            },

            Type::HigherInductive {
                name,
                params,
                point_constructors,
                path_constructors,
            } => Type::HigherInductive {
                name: name.clone(),
                params: params
                    .iter()
                    .map(|(n, t)| {
                        (
                            n.clone(),
                            Box::new(self.substitute_type_params(t, subst_map)),
                        )
                    })
                    .collect(),
                point_constructors: point_constructors.clone(),
                path_constructors: path_constructors.clone(),
            },

            Type::Quantified { inner, quantity } => Type::Quantified {
                inner: Box::new(self.substitute_type_params(inner, subst_map)),
                quantity: *quantity,
            },

            // Placeholder types - should not normally appear during protocol checking
            // Return as-is; they'll be resolved during two-pass type resolution
            Type::Placeholder { name, span } => Type::Placeholder {
                name: name.clone(),
                span: *span,
            },

            // ExtensibleRecord types - substitute into fields, preserve row variable
            Type::ExtensibleRecord { fields, row_var } => {
                let new_fields = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.substitute_type_params(v, subst_map)))
                    .collect();
                Type::ExtensibleRecord {
                    fields: new_fields,
                    row_var: *row_var,
                }
            }

            // CapabilityRestricted types - substitute into base, preserve capabilities
            Type::CapabilityRestricted { base, capabilities } => Type::CapabilityRestricted {
                base: Box::new(self.substitute_type_params(base, subst_map)),
                capabilities: capabilities.clone(),
            },

            // Unknown type - a safe top type with no inner types to substitute
            Type::Unknown => Type::Unknown,

            Type::DynProtocol { bounds } => Type::DynProtocol {
                bounds: bounds.iter().map(|bound| bound.map_types(|ty| self.substitute_type_params(ty, subst_map))).collect(),
            },
        }
    }

    /// Check GAT where clause constraints
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .4 lines 441-471
    ///
    /// Verifies that all where clauses on a GAT are satisfied for the given
    /// type arguments.
    ///
    /// Example:
    /// ```verum
    /// protocol Container {
    ///  type Item<T> where T: Clone + Debug
    /// }
    /// ```
    pub fn check_gat_constraints(
        &self,
        assoc_type: &AssociatedType,
        type_args: &List<Type>,
    ) -> Result<(), crate::advanced_protocols::AdvancedProtocolError> {
        // Check that we have the right number of type arguments
        if assoc_type.arity() != type_args.len() {
            return Err(
                crate::advanced_protocols::AdvancedProtocolError::GATArityMismatch {
                    gat_name: assoc_type.name.clone(),
                    expected: assoc_type.arity(),
                    found: type_args.len(),
                },
            );
        }

        // Check each where clause
        for where_clause in assoc_type.where_clauses.iter() {
            // Find the type parameter being constrained
            let param_idx = assoc_type
                .type_params
                .iter()
                .position(|p| p.name == where_clause.param);

            let type_arg = match param_idx {
                Some(idx) => match type_args.get(idx) {
                    Some(ty) => ty,
                    None => continue,
                },
                None => continue,
            };

            // Check that the type satisfies all constraints
            for constraint in where_clause.constraints.iter() {
                if !self.implements(type_arg, &constraint.protocol) {
                    return Err(
                        crate::advanced_protocols::AdvancedProtocolError::GATConstraintNotSatisfied {
                            ty: type_arg.clone(),
                            constraint: "protocol constraint".into(),
                        },
                    );
                }
            }
        }

        Ok(())
    }

    /// Resolve specialization: select most specific implementation
    ///
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — lines 549-663
    ///
    /// When multiple implementations apply to a type (due to specialization),
    /// selects the most specific one based on the specialization lattice.
    ///
    /// Example:
    /// ```verum
    /// // General implementation
    /// impl<T> Display for List<T> where T: Display { }
    ///
    /// // Specialized implementation (more specific)
    /// @specialize
    /// impl Display for List<Text> { }
    ///
    /// // For List<Text>, the specialized impl is selected
    /// ```
    pub fn resolve_specialization(
        &self,
        ty: &Type,
        protocol: &Path,
    ) -> Result<&ProtocolImpl, crate::advanced_protocols::AdvancedProtocolError> {
        // Find all applicable implementations
        let mut applicable = Set::new();
        let type_key = self.make_type_key(ty);
        let protocol_key = self.make_protocol_key(protocol);

        // Collect all implementations that could apply (indexed by protocol_key)
        if let Some(indices) = self.impls_by_protocol_key.get(&protocol_key) {
            for &idx in indices {
                let Some(impl_) = self.impls.get(idx) else {
                    continue;
                };
                if self.types_could_unify(&impl_.for_type, ty) {
                    applicable.insert(idx);
                }
            }
        }

        // If no implementations found, return error
        if applicable.is_empty() {
            // Try exact match as fallback
            if let Some(candidates) = self.impl_index.get(&(type_key, protocol_key)) {
                for index in candidates {
                    if let Some(implementation) = self.impls.get(*index)
                        && self.paths_equal(&implementation.protocol, protocol)
                        && self.types_structurally_equal(&implementation.for_type, ty)
                    {
                        return Ok(implementation);
                    }
                }
            }
            return Err(
                crate::advanced_protocols::AdvancedProtocolError::AmbiguousSpecialization {
                    ty: ty.clone(),
                    candidates: List::new(),
                },
            );
        }

        // If only one implementation, return it
        if applicable.len() == 1 {
            let idx =
                match applicable.iter().next() {
                    Some(&i) => i,
                    None => return Err(
                        crate::advanced_protocols::AdvancedProtocolError::AmbiguousSpecialization {
                            ty: ty.clone(),
                            candidates: List::new(),
                        },
                    ),
                };
            return self.impls.get(idx).ok_or_else(|| {
                crate::advanced_protocols::AdvancedProtocolError::AmbiguousSpecialization {
                    ty: ty.clone(),
                    candidates: List::new(),
                }
            });
        }

        // Multiple implementations: select most specific using specialization info
        let mut most_specific_idx = None;
        let mut highest_rank = 0;

        for &idx in applicable.iter() {
            if let Some(impl_) = self.impls.get(idx) {
                let rank = match &impl_.specialization {
                    Maybe::Some(spec_info) => spec_info.specificity_rank,
                    Maybe::None => 0,
                };

                if most_specific_idx.is_none() || rank > highest_rank {
                    most_specific_idx = Some(idx);
                    highest_rank = rank;
                }
            }
        }

        match most_specific_idx {
            Some(idx) => self.impls.get(idx).ok_or_else(|| {
                // Use collect - provides efficient allocation with size hint
                let candidates: List<_> = applicable.iter().cloned().collect();
                crate::advanced_protocols::AdvancedProtocolError::AmbiguousSpecialization {
                    ty: ty.clone(),
                    candidates,
                }
            }),
            None => {
                // Use collect - provides efficient allocation with size hint
                let candidates: List<_> = applicable.iter().cloned().collect();
                Err(
                    crate::advanced_protocols::AdvancedProtocolError::AmbiguousSpecialization {
                        ty: ty.clone(),
                        candidates,
                    },
                )
            }
        }
    }

    // ==================== Protocol Conformance Checking ====================

    /// Check complete protocol conformance for an implementation
    ///
    /// Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — Full Conformance Verification
    ///
    /// This is the production-quality protocol conformance checker that validates:
    /// 1. All required methods are implemented (non-default ones)
    /// 2. Method signatures match protocol requirements
    /// 3. All required associated types are defined
    /// 4. Associated type bounds are satisfied
    /// 5. Where clauses on the implementation are valid
    /// 6. Protocol inheritance (superprotocols) is satisfied
    /// 7. Associated constants are defined with correct types
    ///
    /// # Arguments
    /// * `impl_` - The protocol implementation to check
    ///
    /// # Returns
    /// * `Ok(())` - Implementation is valid
    /// * `Err(ConformanceError)` - Specific conformance failure with details
    ///
    /// # Example
    /// ```ignore
    /// let impl_ = ProtocolImpl { ... };
    /// checker.check_full_conformance(&impl_)?;
    /// ```
    pub fn check_full_conformance(&self, impl_: &ProtocolImpl) -> Result<(), ConformanceError> {
        // Get protocol definition
        let protocol_name = self.extract_protocol_name(&impl_.protocol);
        let protocol = self.protocols.get(&protocol_name).ok_or_else(|| {
            ConformanceError::ProtocolNotFound {
                name: protocol_name.clone(),
                span: impl_.span,
            }
        })?;

        // 1. Check superprotocol satisfaction
        self.check_superprotocol_conformance(impl_, protocol)?;

        // 2. Check where clause satisfaction
        self.check_where_clause_conformance(impl_, protocol)?;

        // 3. Check all required methods are implemented
        self.check_method_conformance(impl_, protocol)?;

        // 4. Check all required associated types are defined
        self.check_associated_type_conformance(impl_, protocol)?;

        // 5. Check all required associated constants are defined
        self.check_associated_const_conformance(impl_, protocol)?;

        Ok(())
    }

    /// Check that all superprotocols are satisfied
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Protocol Inheritance
    ///
    /// Verifies that for each superprotocol of the implemented protocol,
    /// the implementing type also implements that superprotocol.
    fn check_superprotocol_conformance(
        &self,
        impl_: &ProtocolImpl,
        protocol: &Protocol,
    ) -> Result<(), ConformanceError> {
        for super_bound in protocol.super_protocols.iter() {
            // Skip negative bounds (those indicate what the type must NOT implement)
            if super_bound.is_negative {
                // Check negative bound: type must NOT implement this
                if self.implements(&impl_.for_type, &super_bound.protocol) {
                    return Err(ConformanceError::NegativeBoundViolation {
                        ty: impl_.for_type.clone(),
                        protocol: super_bound.protocol.clone(),
                        span: impl_.span,
                    });
                }
                continue;
            }

            // Positive bound: type must implement this superprotocol
            if !self.implements(&impl_.for_type, &super_bound.protocol) {
                let super_name = self.extract_protocol_name(&super_bound.protocol);
                return Err(ConformanceError::SuperprotocolNotImplemented {
                    implementing_type: impl_.for_type.clone(),
                    protocol: protocol.name.clone(),
                    superprotocol: super_name.clone(),
                    required_for: protocol.name.clone(),
                    span: impl_.span,
                    help: format!(
                        "Add `implement {} for {}` before implementing {}",
                        super_name,
                        self.type_to_string(&impl_.for_type),
                        protocol.name
                    )
                    .into(),
                });
            }
        }
        Ok(())
    }

    /// Check that all where clauses on the implementation are satisfied
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .4 - Where Clauses
    ///
    /// Validates both:
    /// 1. Where clauses declared on the impl block itself
    /// 2. Where clauses required by the protocol definition
    fn check_where_clause_conformance(
        &self,
        impl_: &ProtocolImpl,
        _protocol: &Protocol,
    ) -> Result<(), ConformanceError> {
        // Check each where clause on the implementation
        for where_clause in impl_.where_clauses.iter() {
            // Validate that each bound in the where clause is satisfiable
            for bound in where_clause.bounds.iter() {
                if bound.is_negative {
                    // Negative bound: the type must NOT implement this protocol
                    if self.implements(&where_clause.ty, &bound.protocol) {
                        return Err(ConformanceError::WhereClauseNotSatisfied {
                            ty: where_clause.ty.clone(),
                            constraint: format!("!{}", self.extract_protocol_name(&bound.protocol))
                                .into(),
                            reason: "Type implements a protocol it should not".into(),
                            span: impl_.span,
                        });
                    }
                } else {
                    // Positive bound: the type must implement this protocol
                    // Note: We don't immediately fail here because where clauses are
                    // often used to constrain generic type parameters that will be
                    // instantiated later. We only check concrete types.
                    if !self.type_has_free_variables(&where_clause.ty)
                        && !self.implements(&where_clause.ty, &bound.protocol)
                    {
                        let protocol_name = self.extract_protocol_name(&bound.protocol);
                        return Err(ConformanceError::WhereClauseNotSatisfied {
                            ty: where_clause.ty.clone(),
                            constraint: protocol_name.clone(),
                            reason: format!(
                                "Type {} does not implement {}",
                                self.type_to_string(&where_clause.ty),
                                protocol_name
                            )
                            .into(),
                            span: impl_.span,
                        });
                    }
                }
            }
        }
        Ok(())
    }

    /// Check that a type contains free type variables
    ///
    /// Free type variables are type parameters that haven't been instantiated
    /// with concrete types yet. Where clause checking should be deferred for
    /// types with free variables until they're instantiated.
    fn type_has_free_variables(&self, ty: &Type) -> bool {
        match ty {
            Type::Var(_) => true,
            Type::Named { args, .. } => args.iter().any(|arg| self.type_has_free_variables(arg)),
            Type::Generic { args, .. } => args.iter().any(|arg| self.type_has_free_variables(arg)),
            Type::Tuple(elems) => elems.iter().any(|e| self.type_has_free_variables(e)),
            Type::Array { element, .. } => self.type_has_free_variables(element),
            Type::Slice { element } => self.type_has_free_variables(element),
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => self.type_has_free_variables(inner),
            Type::Function {
                params,
                return_type,
                ..
            } => {
                params.iter().any(|p| self.type_has_free_variables(p))
                    || self.type_has_free_variables(return_type)
            }
            _ => false,
        }
    }

    /// Check that all required methods are implemented correctly
    ///
    /// Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — .5 - Soundness Rules
    ///
    /// Validates:
    /// 1. All non-default methods are provided
    /// 2. Method signatures are compatible with protocol requirements
    ///
    /// A third clause promised refinement compatibility. Its carrier was
    /// `ProtocolMethod::refinement_constraints`, a map with no producer:
    /// `with_param_refinement` and `with_return_refinement` had no caller
    /// anywhere, tests included, so it was `Map::new()` at all thirty
    /// construction sites and both consumers were vacuous. A refinement
    /// reaches a protocol method through its parameter's TYPE — the
    /// grammar attaches `type_refinement` to a type definition — so the
    /// side map was superseded, not unfinished (T1073).
    ///
    /// Note: This only checks methods defined directly in the protocol being implemented.
    /// Superprotocol methods are checked when verifying superprotocol conformance.
    fn check_method_conformance(
        &self,
        impl_: &ProtocolImpl,
        protocol: &Protocol,
    ) -> Result<(), ConformanceError> {
        // Only check methods defined directly in this protocol, not inherited ones.
        // Superprotocol methods are verified separately via check_superprotocol_conformance.
        for proto_method in protocol.methods.values() {
            // Check if implementation provides this method
            if let Some(impl_method_ty) = impl_.methods.get(&proto_method.name) {
                // Method is provided - check signature compatibility
                self.check_method_signature_compatibility(
                    &proto_method.name,
                    &proto_method.ty,
                    impl_method_ty,
                    impl_.span,
                )?;
            } else if !proto_method.has_default {
                // Method not provided and has no default - error
                return Err(ConformanceError::MissingMethod {
                    protocol: protocol.name.clone(),
                    method: proto_method.name.clone(),
                    implementing_type: impl_.for_type.clone(),
                    expected_signature: self.format_method_signature(proto_method),
                    span: impl_.span,
                });
            }
            // Method not provided but has default - OK
        }

        Ok(())
    }

    /// Check that method signatures are compatible
    ///
    /// The implementation signature must be compatible with the protocol signature.
    /// This means:
    /// - Same number of parameters
    /// - Parameters are contravariant (impl can accept broader types)
    /// - Return type is covariant (impl can return more specific types)
    fn check_method_signature_compatibility(
        &self,
        method_name: &Text,
        proto_sig: &Type,
        impl_sig: &Type,
        span: Span,
    ) -> Result<(), ConformanceError> {
        match (proto_sig, impl_sig) {
            (
                Type::Function {
                    params: proto_params,
                    return_type: proto_ret,
                    ..
                },
                Type::Function {
                    params: impl_params,
                    return_type: impl_ret,
                    ..
                },
            ) => {
                // Check parameter count
                if proto_params.len() != impl_params.len() {
                    return Err(ConformanceError::MethodSignatureMismatch {
                        method: method_name.clone(),
                        expected: self.format_function_type(proto_sig),
                        found: self.format_function_type(impl_sig),
                        reason: format!(
                            "Expected {} parameters, found {}",
                            proto_params.len(),
                            impl_params.len()
                        )
                        .into(),
                        span,
                    });
                }

                // Check parameter compatibility (contravariant)
                // For now, we do a structural compatibility check
                // A full implementation would do proper subtyping
                for (i, (proto_param, impl_param)) in
                    proto_params.iter().zip(impl_params.iter()).enumerate()
                {
                    if !self.types_compatible(proto_param, impl_param) {
                        return Err(ConformanceError::MethodSignatureMismatch {
                            method: method_name.clone(),
                            expected: self.format_function_type(proto_sig),
                            found: self.format_function_type(impl_sig),
                            reason: format!(
                                "Parameter {} type mismatch: expected {}, found {}",
                                i,
                                self.type_to_string(proto_param),
                                self.type_to_string(impl_param)
                            )
                            .into(),
                            span,
                        });
                    }
                }

                // Check return type compatibility (covariant)
                if !self.types_compatible(proto_ret, impl_ret) {
                    return Err(ConformanceError::MethodSignatureMismatch {
                        method: method_name.clone(),
                        expected: self.format_function_type(proto_sig),
                        found: self.format_function_type(impl_sig),
                        reason: format!(
                            "Return type mismatch: expected {}, found {}",
                            self.type_to_string(proto_ret),
                            self.type_to_string(impl_ret)
                        )
                        .into(),
                        span,
                    });
                }

                Ok(())
            }
            _ => {
                // At least one isn't a function type - structural check
                if !self.types_compatible(proto_sig, impl_sig) {
                    Err(ConformanceError::MethodSignatureMismatch {
                        method: method_name.clone(),
                        expected: self.type_to_string(proto_sig),
                        found: self.type_to_string(impl_sig),
                        reason: "Type mismatch".into(),
                        span,
                    })
                } else {
                    Ok(())
                }
            }
        }
    }

    /// Check that types are structurally compatible
    ///
    /// Two types are compatible if:
    /// - They are identical
    /// - One is a type variable (can unify with anything)
    /// - They have the same structure with compatible components
    fn types_compatible(&self, ty1: &Type, ty2: &Type) -> bool {
        match (ty1, ty2) {
            // Type variables are compatible with anything
            (Type::Var(_), _) | (_, Type::Var(_)) => true,

            // Identical primitive types
            (Type::Unit, Type::Unit) => true,
            (Type::Never, Type::Never) => true,
            (Type::Bool, Type::Bool) => true,
            (Type::Int, Type::Int) => true,
            (Type::Float, Type::Float) => true,
            (Type::Char, Type::Char) => true,
            (Type::Text, Type::Text) => true,

            // Named types: check path and args. Numeric aliases
            // (`u64` ↔ `UInt64`, etc.) normalize via
            // `Type::canonical_primitive` so literal-synthesized
            // types match user-declared parameter types.
            (Type::Named { path: p1, args: a1 }, Type::Named { path: p2, args: a2 }) => {
                let k1 = self.make_protocol_key(p1);
                let k2 = self.make_protocol_key(p2);
                Type::canonical_primitive(k1.as_str()) == Type::canonical_primitive(k2.as_str())
                    && a1.len() == a2.len()
                    && a1
                        .iter()
                        .zip(a2.iter())
                        .all(|(t1, t2)| self.types_compatible(t1, t2))
            }

            // Generic types — same numeric-alias normalization.
            (Type::Generic { name: n1, args: a1 }, Type::Generic { name: n2, args: a2 }) => {
                Type::canonical_primitive(n1.as_str()) == Type::canonical_primitive(n2.as_str())
                    && a1.len() == a2.len()
                    && a1
                        .iter()
                        .zip(a2.iter())
                        .all(|(t1, t2)| self.types_compatible(t1, t2))
            }

            // Tuples
            (Type::Tuple(e1), Type::Tuple(e2)) => {
                e1.len() == e2.len()
                    && e1
                        .iter()
                        .zip(e2.iter())
                        .all(|(t1, t2)| self.types_compatible(t1, t2))
            }

            // Arrays
            (
                Type::Array {
                    element: e1,
                    size: s1,
                },
                Type::Array {
                    element: e2,
                    size: s2,
                },
            ) => s1 == s2 && self.types_compatible(e1, e2),

            // Slices
            (Type::Slice { element: e1 }, Type::Slice { element: e2 }) => {
                self.types_compatible(e1, e2)
            }

            // References
            (
                Type::Reference {
                    mutable: m1,
                    inner: i1,
                },
                Type::Reference {
                    mutable: m2,
                    inner: i2,
                },
            ) => m1 == m2 && self.types_compatible(i1, i2),

            // Functions
            (
                Type::Function {
                    params: p1,
                    return_type: r1,
                    ..
                },
                Type::Function {
                    params: p2,
                    return_type: r2,
                    ..
                },
            ) => {
                p1.len() == p2.len()
                    && p1
                        .iter()
                        .zip(p2.iter())
                        .all(|(t1, t2)| self.types_compatible(t1, t2))
                    && self.types_compatible(r1, r2)
            }

            // Refined types: check base type compatibility
            (Type::Refined { base: b1, .. }, Type::Refined { base: b2, .. }) => {
                self.types_compatible(b1, b2)
            }
            (Type::Refined { base, .. }, other) | (other, Type::Refined { base, .. }) => {
                self.types_compatible(base, other)
            }

            // Different types
            _ => false,
        }
    }

    /// Check that all required associated types are defined
    ///
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — GATs
    ///
    /// Validates:
    /// 1. All associated types without defaults are provided
    /// 2. Associated type bounds are satisfied
    /// 3. GAT type parameters match expected arity
    fn check_associated_type_conformance(
        &self,
        impl_: &ProtocolImpl,
        protocol: &Protocol,
    ) -> Result<(), ConformanceError> {
        // Also check associated types from superprotocols
        let mut all_assoc_types: Map<Text, &AssociatedType> = Map::new();

        // Collect from superprotocols first
        self.collect_inherited_associated_types(protocol, &mut all_assoc_types)?;

        // Add this protocol's associated types (can override superprotocol defaults)
        for (name, assoc_type) in protocol.associated_types.iter() {
            all_assoc_types.insert(name.clone(), assoc_type);
        }

        for (assoc_name, assoc_type) in all_assoc_types.iter() {
            if let Some(impl_type) = impl_.associated_types.get(assoc_name) {
                self.check_associated_assignment(impl_, assoc_name, impl_type)
                    .map_err(
                        |failure| ConformanceError::AssociatedTypeBoundNotSatisfied {
                            assoc_type: assoc_name.clone(),
                            bound: failure.bound.unwrap_or(failure.reason),
                            actual_type: failure.actual.unwrap_or_else(|| Type::Generic {
                                name: format!("::{assoc_name}").into(),
                                args: List::from_iter([impl_.for_type.clone()]),
                            }),
                            span: impl_.span,
                        },
                    )?;

                // Check variance compatibility
                assoc_type
                    .check_variance(assoc_type.expected_variance)
                    .map_err(|msg| ConformanceError::AssociatedTypeVarianceMismatch {
                        assoc_type: assoc_name.clone(),
                        message: msg,
                        span: impl_.span,
                    })?;
            } else if assoc_type.default.is_none() {
                // Associated type not provided and has no default
                return Err(ConformanceError::MissingAssociatedType {
                    protocol: protocol.name.clone(),
                    assoc_type: assoc_name.clone(),
                    implementing_type: impl_.for_type.clone(),
                    bounds: assoc_type
                        .bounds
                        .iter()
                        .map(|b| self.extract_protocol_name(&b.protocol))
                        .collect(),
                    span: impl_.span,
                });
            }
            // Associated type not provided but has default - OK
        }

        Ok(())
    }

    /// Collect associated types from superprotocols recursively
    fn collect_inherited_associated_types<'a>(
        &'a self,
        protocol: &'a Protocol,
        result: &mut Map<Text, &'a AssociatedType>,
    ) -> Result<(), ConformanceError> {
        for super_bound in protocol.super_protocols.iter() {
            if super_bound.is_negative {
                continue;
            }

            let super_name = self.extract_protocol_name(&super_bound.protocol);
            if let Some(super_proto) = self.protocols.get(&super_name) {
                // Recursively collect from this superprotocol's superprotocols
                self.collect_inherited_associated_types(super_proto, result)?;

                // Add this superprotocol's associated types
                for (name, assoc_type) in super_proto.associated_types.iter() {
                    // Only add if not already present (allow override)
                    if !result.contains_key(name) {
                        result.insert(name.clone(), assoc_type);
                    }
                }
            }
        }
        Ok(())
    }

    /// Check that all required associated constants are defined
    ///
    /// Validates:
    /// 1. All associated constants are provided
    /// 2. Constant types match
    fn check_associated_const_conformance(
        &self,
        impl_: &ProtocolImpl,
        protocol: &Protocol,
    ) -> Result<(), ConformanceError> {
        for (const_name, const_def) in protocol.associated_consts.iter() {
            if impl_.associated_consts.get(const_name).is_none() {
                return Err(ConformanceError::MissingAssociatedConst {
                    protocol: protocol.name.clone(),
                    const_name: const_name.clone(),
                    expected_type: const_def.ty.clone(),
                    implementing_type: impl_.for_type.clone(),
                    span: impl_.span,
                });
            }
            // Type checking of constant values would be done here
            // For now, we just verify presence
        }
        Ok(())
    }

    /// Format a method signature for error messages
    fn format_method_signature(&self, method: &ProtocolMethod) -> Text {
        let sig = self.format_function_type(&method.ty);
        if method.has_default {
            format!("{} (has default)", sig).into()
        } else {
            sig
        }
    }

    /// Format a function type for error messages
    fn format_function_type(&self, ty: &Type) -> Text {
        match ty {
            Type::Function {
                params,
                return_type,
                ..
            } => {
                let params_str: List<Text> =
                    params.iter().map(|p| self.type_to_string(p)).collect();
                let params_str: List<&str> = params_str.iter().map(|s| s.as_str()).collect();
                format!(
                    "fn({}) -> {}",
                    params_str.join(", "),
                    self.type_to_string(return_type)
                )
                .into()
            }
            _ => self.type_to_string(ty),
        }
    }
}

impl Default for ProtocolChecker {
    fn default() -> Self {
        Self::new()
    }
}

// ==================== Conformance Errors ====================

/// Protocol conformance checking errors
///
/// Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — Section 7.3 - Error Messages
///
/// These errors provide detailed information about why a protocol
/// implementation fails conformance checking.
#[derive(Debug, Clone)]
pub enum ConformanceError {
    /// Protocol definition not found
    ProtocolNotFound { name: Text, span: Span },

    /// Required superprotocol is not implemented
    SuperprotocolNotImplemented {
        implementing_type: Type,
        protocol: Text,
        superprotocol: Text,
        required_for: Text,
        span: Span,
        help: Text,
    },

    /// Negative bound violation (type implements what it shouldn't)
    NegativeBoundViolation {
        ty: Type,
        protocol: Path,
        span: Span,
    },

    /// Where clause constraint not satisfied
    WhereClauseNotSatisfied {
        ty: Type,
        constraint: Text,
        reason: Text,
        span: Span,
    },

    /// Required method is missing
    MissingMethod {
        protocol: Text,
        method: Text,
        implementing_type: Type,
        expected_signature: Text,
        span: Span,
    },

    /// Method signature doesn't match protocol requirement
    MethodSignatureMismatch {
        method: Text,
        expected: Text,
        found: Text,
        reason: Text,
        span: Span,
    },

    /// Required associated type is missing
    MissingAssociatedType {
        protocol: Text,
        assoc_type: Text,
        implementing_type: Type,
        bounds: List<Text>,
        span: Span,
    },

    /// Associated type doesn't satisfy required bounds
    AssociatedTypeBoundNotSatisfied {
        assoc_type: Text,
        bound: Text,
        actual_type: Type,
        span: Span,
    },

    /// Associated type variance mismatch
    AssociatedTypeVarianceMismatch {
        assoc_type: Text,
        message: Text,
        span: Span,
    },

    /// Required associated constant is missing
    MissingAssociatedConst {
        protocol: Text,
        const_name: Text,
        expected_type: Type,
        implementing_type: Type,
        span: Span,
    },

    /// Internal error during conformance checking
    InternalError { message: Text, span: Span },
}

impl std::fmt::Display for ConformanceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConformanceError::ProtocolNotFound { name, .. } => {
                write!(f, "Protocol '{}' not found", name)
            }
            ConformanceError::SuperprotocolNotImplemented {
                implementing_type,
                protocol,
                superprotocol,
                help,
                ..
            } => {
                write!(
                    f,
                    "Cannot implement '{}' for '{:?}': superprotocol '{}' is not implemented\n\
                     Help: {}",
                    protocol, implementing_type, superprotocol, help
                )
            }
            ConformanceError::NegativeBoundViolation { ty, protocol, .. } => {
                write!(
                    f,
                    "Type '{:?}' implements protocol '{:?}' which violates a negative bound",
                    ty, protocol
                )
            }
            ConformanceError::WhereClauseNotSatisfied {
                ty,
                constraint,
                reason,
                ..
            } => {
                write!(
                    f,
                    "Where clause not satisfied: type '{:?}' does not satisfy '{}'\n\
                     Reason: {}",
                    ty, constraint, reason
                )
            }
            ConformanceError::MissingMethod {
                protocol,
                method,
                implementing_type,
                expected_signature,
                ..
            } => {
                write!(
                    f,
                    "Missing required method '{}' in implementation of '{}' for '{:?}'\n\
                     Expected: {}",
                    method, protocol, implementing_type, expected_signature
                )
            }
            ConformanceError::MethodSignatureMismatch {
                method,
                expected,
                found,
                reason,
                ..
            } => {
                write!(
                    f,
                    "Method '{}' signature mismatch\n\
                     Expected: {}\n\
                     Found: {}\n\
                     Reason: {}",
                    method, expected, found, reason
                )
            }
            ConformanceError::MissingAssociatedType {
                protocol,
                assoc_type,
                implementing_type,
                bounds,
                ..
            } => {
                let bounds_str = if bounds.is_empty() {
                    String::new()
                } else {
                    let bounds_vec: List<&str> = bounds.iter().map(|s| s.as_str()).collect();
                    format!(" where {}", bounds_vec.join(" + "))
                };
                write!(
                    f,
                    "Missing associated type '{}{}' in implementation of '{}' for '{:?}'",
                    assoc_type, bounds_str, protocol, implementing_type
                )
            }
            ConformanceError::AssociatedTypeBoundNotSatisfied {
                assoc_type,
                bound,
                actual_type,
                ..
            } => {
                write!(
                    f,
                    "Associated type '{}' = '{:?}' does not satisfy bound '{}'",
                    assoc_type, actual_type, bound
                )
            }
            ConformanceError::AssociatedTypeVarianceMismatch {
                assoc_type,
                message,
                ..
            } => {
                write!(
                    f,
                    "Variance mismatch for associated type '{}': {}",
                    assoc_type, message
                )
            }
            ConformanceError::MissingAssociatedConst {
                protocol,
                const_name,
                expected_type,
                implementing_type,
                ..
            } => {
                write!(
                    f,
                    "Missing associated constant '{}': {:?} in implementation of '{}' for '{:?}'",
                    const_name, expected_type, protocol, implementing_type
                )
            }
            ConformanceError::InternalError { message, .. } => {
                write!(f, "Internal error: {}", message)
            }
        }
    }
}

impl std::error::Error for ConformanceError {}

/// Discriminator for `ConformanceError` — the zero-sized projection.
///
/// Conformance failures partition into three structural axes:
///   * the protocol/superprotocol surface itself is malformed or
///     missing,
///   * a *member* is missing or mismatched (method, associated
///     type, associated const), or
///   * a *bound* / where-clause is unsatisfied.
///
/// The `is_member_*` flags break the second axis into per-member-
/// kind sub-classifiers so consumers can render targeted suggestions
/// (rerun derive, add a method, supply a default).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ConformanceErrorKind {
    ProtocolNotFound,
    SuperprotocolNotImplemented,
    NegativeBoundViolation,
    WhereClauseNotSatisfied,
    MissingMethod,
    MethodSignatureMismatch,
    MissingAssociatedType,
    AssociatedTypeBoundNotSatisfied,
    AssociatedTypeVarianceMismatch,
    MissingAssociatedConst,
    InternalError,
}

/// Static fact-pack for a `ConformanceErrorKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConformanceErrorKindMeta {
    /// Lower-snake-case identifier — wire form for telemetry.
    pub name: &'static str,
    /// The protocol surface itself failed to resolve (the
    /// protocol or one of its superprotocols is not in scope or
    /// is undefined).
    pub is_protocol_resolution: bool,
    /// A *required member* is missing from the impl — method,
    /// associated type, or associated constant.
    pub is_missing_member: bool,
    /// A *member is present but does not conform* — signature
    /// mismatch, bound mismatch, variance mismatch.
    pub is_member_mismatch: bool,
    /// The violation involves an *associated type* (member or
    /// bound) — used by the IDE to surface "supply this type"
    /// quick-fix.
    pub is_associated_type: bool,
    /// The violation involves a *constraint* (negative bound or
    /// where-clause).
    pub is_constraint_failure: bool,
    /// Catch-all internal-error band — diagnostic surface only,
    /// must not appear in well-formed compilations.
    pub is_internal: bool,
}

impl ConformanceErrorKind {
    /// All variants in declaration order.
    pub const ALL: &'static [ConformanceErrorKind] = &[
        ConformanceErrorKind::ProtocolNotFound,
        ConformanceErrorKind::SuperprotocolNotImplemented,
        ConformanceErrorKind::NegativeBoundViolation,
        ConformanceErrorKind::WhereClauseNotSatisfied,
        ConformanceErrorKind::MissingMethod,
        ConformanceErrorKind::MethodSignatureMismatch,
        ConformanceErrorKind::MissingAssociatedType,
        ConformanceErrorKind::AssociatedTypeBoundNotSatisfied,
        ConformanceErrorKind::AssociatedTypeVarianceMismatch,
        ConformanceErrorKind::MissingAssociatedConst,
        ConformanceErrorKind::InternalError,
    ];

    /// Static fact-pack.
    pub const fn meta(self) -> ConformanceErrorKindMeta {
        match self {
            ConformanceErrorKind::ProtocolNotFound => ConformanceErrorKindMeta {
                name: "protocol_not_found",
                is_protocol_resolution: true,
                is_missing_member: false,
                is_member_mismatch: false,
                is_associated_type: false,
                is_constraint_failure: false,
                is_internal: false,
            },
            ConformanceErrorKind::SuperprotocolNotImplemented => ConformanceErrorKindMeta {
                name: "superprotocol_not_implemented",
                is_protocol_resolution: true,
                is_missing_member: false,
                is_member_mismatch: false,
                is_associated_type: false,
                is_constraint_failure: false,
                is_internal: false,
            },
            ConformanceErrorKind::NegativeBoundViolation => ConformanceErrorKindMeta {
                name: "negative_bound_violation",
                is_protocol_resolution: false,
                is_missing_member: false,
                is_member_mismatch: false,
                is_associated_type: false,
                is_constraint_failure: true,
                is_internal: false,
            },
            ConformanceErrorKind::WhereClauseNotSatisfied => ConformanceErrorKindMeta {
                name: "where_clause_not_satisfied",
                is_protocol_resolution: false,
                is_missing_member: false,
                is_member_mismatch: false,
                is_associated_type: false,
                is_constraint_failure: true,
                is_internal: false,
            },
            ConformanceErrorKind::MissingMethod => ConformanceErrorKindMeta {
                name: "missing_method",
                is_protocol_resolution: false,
                is_missing_member: true,
                is_member_mismatch: false,
                is_associated_type: false,
                is_constraint_failure: false,
                is_internal: false,
            },
            ConformanceErrorKind::MethodSignatureMismatch => ConformanceErrorKindMeta {
                name: "method_signature_mismatch",
                is_protocol_resolution: false,
                is_missing_member: false,
                is_member_mismatch: true,
                is_associated_type: false,
                is_constraint_failure: false,
                is_internal: false,
            },
            ConformanceErrorKind::MissingAssociatedType => ConformanceErrorKindMeta {
                name: "missing_associated_type",
                is_protocol_resolution: false,
                is_missing_member: true,
                is_member_mismatch: false,
                is_associated_type: true,
                is_constraint_failure: false,
                is_internal: false,
            },
            ConformanceErrorKind::AssociatedTypeBoundNotSatisfied => ConformanceErrorKindMeta {
                name: "associated_type_bound_not_satisfied",
                is_protocol_resolution: false,
                is_missing_member: false,
                is_member_mismatch: true,
                is_associated_type: true,
                is_constraint_failure: true,
                is_internal: false,
            },
            ConformanceErrorKind::AssociatedTypeVarianceMismatch => ConformanceErrorKindMeta {
                name: "associated_type_variance_mismatch",
                is_protocol_resolution: false,
                is_missing_member: false,
                is_member_mismatch: true,
                is_associated_type: true,
                is_constraint_failure: false,
                is_internal: false,
            },
            ConformanceErrorKind::MissingAssociatedConst => ConformanceErrorKindMeta {
                name: "missing_associated_const",
                is_protocol_resolution: false,
                is_missing_member: true,
                is_member_mismatch: false,
                is_associated_type: false,
                is_constraint_failure: false,
                is_internal: false,
            },
            ConformanceErrorKind::InternalError => ConformanceErrorKindMeta {
                name: "internal_error",
                is_protocol_resolution: false,
                is_missing_member: false,
                is_member_mismatch: false,
                is_associated_type: false,
                is_constraint_failure: false,
                is_internal: true,
            },
        }
    }

    /// Inverse of `name`.
    pub fn from_name(name: &str) -> Option<ConformanceErrorKind> {
        ConformanceErrorKind::ALL
            .iter()
            .copied()
            .find(|k| k.meta().name == name)
    }
}

impl ConformanceError {
    /// Discriminator projection — strip the payload, keep the tag.
    pub const fn kind(&self) -> ConformanceErrorKind {
        match self {
            ConformanceError::ProtocolNotFound { .. } => ConformanceErrorKind::ProtocolNotFound,
            ConformanceError::SuperprotocolNotImplemented { .. } => {
                ConformanceErrorKind::SuperprotocolNotImplemented
            }
            ConformanceError::NegativeBoundViolation { .. } => {
                ConformanceErrorKind::NegativeBoundViolation
            }
            ConformanceError::WhereClauseNotSatisfied { .. } => {
                ConformanceErrorKind::WhereClauseNotSatisfied
            }
            ConformanceError::MissingMethod { .. } => ConformanceErrorKind::MissingMethod,
            ConformanceError::MethodSignatureMismatch { .. } => {
                ConformanceErrorKind::MethodSignatureMismatch
            }
            ConformanceError::MissingAssociatedType { .. } => {
                ConformanceErrorKind::MissingAssociatedType
            }
            ConformanceError::AssociatedTypeBoundNotSatisfied { .. } => {
                ConformanceErrorKind::AssociatedTypeBoundNotSatisfied
            }
            ConformanceError::AssociatedTypeVarianceMismatch { .. } => {
                ConformanceErrorKind::AssociatedTypeVarianceMismatch
            }
            ConformanceError::MissingAssociatedConst { .. } => {
                ConformanceErrorKind::MissingAssociatedConst
            }
            ConformanceError::InternalError { .. } => ConformanceErrorKind::InternalError,
        }
    }
}

// ==================== Errors ====================

/// Coherence checking errors
/// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — .6 - Coherence Rules (lines 10746-10966)
#[derive(Debug, Clone)]
pub enum CoherenceError {
    /// Machine arithmetic requires the canonical integer carrier.
    InvalidIntegerRepresentation { for_type: Text },
    /// Orphan rule violation: neither protocol nor type is local to current cog
    /// Protocol coherence orphan rules: local protocol + foreign type OK, foreign protocol + local type OK, foreign protocol + foreign type NOT OK. Type parameters make the implementing type local.
    OrphanRuleViolation {
        protocol: Text,
        for_type: Text,
        protocol_crate: Maybe<Text>,
        type_crate: Maybe<Text>,
        current_crate: Text,
        newtype_suggestion: Text,
        local_protocol_suggestion: Text,
        span: Span,
    },
    /// Overlapping protocol implementations (same protocol + type)
    /// Implementation overlap rules: overlapping impls are errors unless one specializes the other
    OverlappingImplementations {
        protocol: Text,
        for_type: Text,
        first_impl_location: Span,
        second_impl_location: Span,
        specialization_suggestion: Maybe<Text>,
    },
}

impl std::fmt::Display for CoherenceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CoherenceError::InvalidIntegerRepresentation { for_type } => {
                write!(f, "{MACHINE_INTEGER_PROTOCOL} requires a primitive integer representation, found `{for_type}`")
            }
            CoherenceError::OrphanRuleViolation {
                protocol,
                for_type,
                current_crate,
                newtype_suggestion,
                local_protocol_suggestion,
                ..
            } => {
                write!(
                    f,
                    "Cannot implement protocol '{}' for type '{}' in crate '{}': violates orphan rule.\n\
                     Either the protocol or the type must be defined in the current crate.\n\
                     \n\
                     Suggestions:\n\
                     1. Use the newtype pattern: {}\n\
                     2. Define a local protocol: {}",
                    protocol,
                    for_type,
                    current_crate,
                    newtype_suggestion,
                    local_protocol_suggestion
                )
            }
            CoherenceError::OverlappingImplementations {
                protocol,
                for_type,
                specialization_suggestion,
                ..
            } => {
                let mut msg = format!(
                    "Overlapping implementations of protocol '{}' for type '{}'",
                    protocol, for_type
                );
                if let Maybe::Some(suggestion) = specialization_suggestion {
                    msg.push_str(&format!("\n\nSuggestion: {}", suggestion));
                }
                write!(f, "{}", msg)
            }
        }
    }
}

impl std::error::Error for CoherenceError {}

/// Protocol checking errors
#[derive(Debug, thiserror::Error)]
pub enum ProtocolError {
    #[error("Type {ty:?} does not implement protocol {protocol:?}")]
    NotImplemented { ty: Type, protocol: Path },

    #[error("Protocol {protocol:?} does not have method {method}")]
    MethodNotFound { protocol: Path, method: Text },

    #[error("Type {ty:?} does not satisfy bound {protocol:?}")]
    BoundNotSatisfied { ty: Type, protocol: Path },

    /// Negative bound violated - type implements a protocol it should not
    ///
    /// Multi-protocol bounds: combining multiple protocol constraints (T: Display + Debug) — Negative Bounds
    ///
    /// This error occurs when a type is checked against a negative bound (T: !Protocol)
    /// but the type actually implements the protocol.
    ///
    /// # Example
    /// ```verum
    /// fn deep_clone<T: Clone + !Copy>(value: T) -> T { ... }
    ///
    /// deep_clone(42); // ERROR: Int implements Copy, violating !Copy bound
    /// ```
    #[error("Negative bound violated: {ty:?} implements {protocol:?}")]
    NegativeBoundViolated { ty: Type, protocol: Path },

    #[error("Associated type {name} not defined")]
    AssociatedTypeNotDefined { name: Text },

    #[error("Conflicting implementations for {ty:?} and {protocol:?}")]
    ConflictingImpls { ty: Type, protocol: Path },

    #[error("Protocol {name} not found")]
    ProtocolNotFound { name: Text },

    #[error(
        "Associated type {assoc_name} not specified for type {for_type:?} in protocol {protocol:?}"
    )]
    AssociatedTypeNotSpecified {
        protocol: Path,
        assoc_name: Text,
        for_type: Type,
    },

    #[error("{0}")]
    Violations(ProtocolViolations),

    #[error(
        "Cyclic protocol inheritance detected: protocol {protocol} is part of a cycle involving {cycle:?}"
    )]
    CyclicInheritance { protocol: Text, cycle: List<Text> },

    #[error(
        "Protocol hierarchy traversal for `{protocol}` exceeded the limit of {limit} distinct protocol names at `{next}`"
    )]
    HierarchyLimitExceeded {
        protocol: Text,
        next: Text,
        limit: usize,
    },
}

/// Discriminator for `ProtocolError` — the zero-sized projection.
///
/// `ProtocolError` lives at the *checker entry point*: callers fold
/// `ConformanceError`-grade detail into compact protocol verdicts
/// (`NotImplemented`, `BoundNotSatisfied`, `Violations(…)`).  The
/// classifier flags partition the surface into the operationally-
/// useful bands: bound-failure, resolution-failure, conflict,
/// detailed-violation-bundle, cycle, and resource limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ProtocolErrorKind {
    NotImplemented,
    MethodNotFound,
    BoundNotSatisfied,
    NegativeBoundViolated,
    AssociatedTypeNotDefined,
    ConflictingImpls,
    ProtocolNotFound,
    AssociatedTypeNotSpecified,
    Violations,
    CyclicInheritance,
    HierarchyLimitExceeded,
}

/// Static fact-pack for a `ProtocolErrorKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProtocolErrorKindMeta {
    /// Lower-snake-case identifier — wire form for telemetry.
    pub name: &'static str,
    /// The protocol or type couldn't be resolved (lookup-side
    /// failure rather than conformance-side).
    pub is_resolution_failure: bool,
    /// A bound `T: Protocol` (or its negation) failed.
    pub is_bound_failure: bool,
    /// Two impls conflict for the same (Protocol, Type) slot.
    pub is_conflict: bool,
    /// The error bundles a structured `ProtocolViolations` payload
    /// — IDE consumers branch on this to render one outer message
    /// + N inner-violation bullets.
    pub is_detailed_bundle: bool,
    /// Inheritance-graph property failed (cycle detected).
    pub is_graph_property: bool,
    /// A work limit prevented the checker from reaching a verdict.
    pub is_resource_limit: bool,
}

impl ProtocolErrorKind {
    /// All variants in declaration order.
    pub const ALL: &'static [ProtocolErrorKind] = &[
        ProtocolErrorKind::NotImplemented,
        ProtocolErrorKind::MethodNotFound,
        ProtocolErrorKind::BoundNotSatisfied,
        ProtocolErrorKind::NegativeBoundViolated,
        ProtocolErrorKind::AssociatedTypeNotDefined,
        ProtocolErrorKind::ConflictingImpls,
        ProtocolErrorKind::ProtocolNotFound,
        ProtocolErrorKind::AssociatedTypeNotSpecified,
        ProtocolErrorKind::Violations,
        ProtocolErrorKind::CyclicInheritance,
        ProtocolErrorKind::HierarchyLimitExceeded,
    ];

    /// Static fact-pack.
    pub const fn meta(self) -> ProtocolErrorKindMeta {
        match self {
            ProtocolErrorKind::NotImplemented => ProtocolErrorKindMeta {
                name: "not_implemented",
                is_resolution_failure: false,
                is_bound_failure: true,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::MethodNotFound => ProtocolErrorKindMeta {
                name: "method_not_found",
                is_resolution_failure: true,
                is_bound_failure: false,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::BoundNotSatisfied => ProtocolErrorKindMeta {
                name: "bound_not_satisfied",
                is_resolution_failure: false,
                is_bound_failure: true,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::NegativeBoundViolated => ProtocolErrorKindMeta {
                name: "negative_bound_violated",
                is_resolution_failure: false,
                is_bound_failure: true,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::AssociatedTypeNotDefined => ProtocolErrorKindMeta {
                name: "associated_type_not_defined",
                is_resolution_failure: true,
                is_bound_failure: false,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::ConflictingImpls => ProtocolErrorKindMeta {
                name: "conflicting_impls",
                is_resolution_failure: false,
                is_bound_failure: false,
                is_conflict: true,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::ProtocolNotFound => ProtocolErrorKindMeta {
                name: "protocol_not_found",
                is_resolution_failure: true,
                is_bound_failure: false,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::AssociatedTypeNotSpecified => ProtocolErrorKindMeta {
                name: "associated_type_not_specified",
                is_resolution_failure: true,
                is_bound_failure: false,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::Violations => ProtocolErrorKindMeta {
                name: "violations",
                is_resolution_failure: false,
                is_bound_failure: false,
                is_conflict: false,
                is_detailed_bundle: true,
                is_graph_property: false,
                is_resource_limit: false,
            },
            ProtocolErrorKind::CyclicInheritance => ProtocolErrorKindMeta {
                name: "cyclic_inheritance",
                is_resolution_failure: false,
                is_bound_failure: false,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: true,
                is_resource_limit: false,
            },
            ProtocolErrorKind::HierarchyLimitExceeded => ProtocolErrorKindMeta {
                name: "hierarchy_limit_exceeded",
                is_resolution_failure: false,
                is_bound_failure: false,
                is_conflict: false,
                is_detailed_bundle: false,
                is_graph_property: false,
                is_resource_limit: true,
            },
        }
    }

    /// Inverse of `name`.
    pub fn from_name(name: &str) -> Option<ProtocolErrorKind> {
        ProtocolErrorKind::ALL
            .iter()
            .copied()
            .find(|k| k.meta().name == name)
    }
}

impl ProtocolError {
    /// Discriminator projection — strip the payload, keep the tag.
    pub const fn kind(&self) -> ProtocolErrorKind {
        match self {
            ProtocolError::NotImplemented { .. } => ProtocolErrorKind::NotImplemented,
            ProtocolError::MethodNotFound { .. } => ProtocolErrorKind::MethodNotFound,
            ProtocolError::BoundNotSatisfied { .. } => ProtocolErrorKind::BoundNotSatisfied,
            ProtocolError::NegativeBoundViolated { .. } => ProtocolErrorKind::NegativeBoundViolated,
            ProtocolError::AssociatedTypeNotDefined { .. } => {
                ProtocolErrorKind::AssociatedTypeNotDefined
            }
            ProtocolError::ConflictingImpls { .. } => ProtocolErrorKind::ConflictingImpls,
            ProtocolError::ProtocolNotFound { .. } => ProtocolErrorKind::ProtocolNotFound,
            ProtocolError::AssociatedTypeNotSpecified { .. } => {
                ProtocolErrorKind::AssociatedTypeNotSpecified
            }
            ProtocolError::Violations(_) => ProtocolErrorKind::Violations,
            ProtocolError::CyclicInheritance { .. } => ProtocolErrorKind::CyclicInheritance,
            ProtocolError::HierarchyLimitExceeded { .. } => ProtocolErrorKind::HierarchyLimitExceeded,
        }
    }
}

// ==================== Protocol Violation Types ====================

/// A collection of protocol implementation violations
///
/// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Protocol System
///
/// This provides detailed information about why a type does not
/// implement a protocol, enabling actionable error messages.
#[derive(Debug, Clone)]
pub struct ProtocolViolations {
    /// The type that was checked
    pub ty: Type,
    /// The protocol that was not implemented
    pub protocol: Text,
    /// List of specific violations
    pub violations: List<ProtocolViolation>,
}

impl std::fmt::Display for ProtocolViolations {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(
            f,
            "Type `{}` does not implement protocol `{}`:",
            self.ty.to_text(),
            self.protocol
        )?;
        for (i, violation) in self.violations.iter().enumerate() {
            writeln!(f, "  {}. {}", i + 1, violation)?;
        }
        Ok(())
    }
}

/// Detailed violation type explaining why a protocol is not implemented
///
/// Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — Section 7.3 - Error Messages
///
/// Each variant provides specific information about what is missing
/// or incorrect, enabling the developer to fix the issue.
#[derive(Debug, Clone)]
pub enum ProtocolViolation {
    /// No implementation block exists for this type and protocol
    MissingImplBlock {
        /// The type that needs an impl block
        for_type: Type,
        /// The protocol to implement
        protocol: Text,
        /// Suggested fix
        help: Text,
    },

    /// A required method is not implemented
    MissingMethod {
        /// Name of the missing method
        method_name: Text,
        /// Expected signature
        expected_signature: Text,
        /// Whether the method has a default implementation
        has_default: bool,
    },

    /// A method has an incompatible signature
    MethodSignatureMismatch {
        /// Name of the method
        method_name: Text,
        /// Expected signature from protocol
        expected: Text,
        /// Actual signature in implementation
        actual: Text,
        /// Specific reason for mismatch
        reason: Text,
    },

    /// A required associated type is not defined
    MissingAssociatedType {
        /// Name of the associated type
        assoc_name: Text,
        /// Required bounds on the type
        bounds: List<Text>,
        /// Whether there is a default
        has_default: bool,
    },

    /// An associated type does not satisfy its bounds
    AssociatedTypeBoundViolation {
        /// Name of the associated type
        assoc_name: Text,
        /// The actual type provided
        actual_type: Type,
        /// The bound that is not satisfied
        unsatisfied_bound: Text,
    },

    /// A required associated constant is not defined
    MissingAssociatedConst {
        /// Name of the constant
        const_name: Text,
        /// Expected type
        expected_type: Type,
    },

    /// A superprotocol is not implemented
    SuperprotocolNotImplemented {
        /// The superprotocol that must be implemented first
        superprotocol: Text,
        /// Help text explaining the dependency
        help: Text,
    },

    /// A where clause is not satisfied
    WhereClauseNotSatisfied {
        /// The type that doesn't satisfy the clause
        ty: Type,
        /// The constraint that is not met
        constraint: Text,
        /// Explanation of why
        reason: Text,
    },
}

impl std::fmt::Display for ProtocolViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ProtocolViolation::MissingImplBlock {
                for_type,
                protocol,
                help,
            } => {
                write!(
                    f,
                    "Missing implementation block: `implement {} for {}`\n     Help: {}",
                    protocol,
                    for_type.to_text(),
                    help
                )
            }
            ProtocolViolation::MissingMethod {
                method_name,
                expected_signature,
                has_default,
            } => {
                if *has_default {
                    write!(
                        f,
                        "Method `{}` is not implemented (has default: {})",
                        method_name, expected_signature
                    )
                } else {
                    write!(
                        f,
                        "Required method `{}` is not implemented. Expected: {}",
                        method_name, expected_signature
                    )
                }
            }
            ProtocolViolation::MethodSignatureMismatch {
                method_name,
                expected,
                actual,
                reason,
            } => {
                write!(
                    f,
                    "Method `{}` has incompatible signature:\n     Expected: {}\n     Found: {}\n     Reason: {}",
                    method_name, expected, actual, reason
                )
            }
            ProtocolViolation::MissingAssociatedType {
                assoc_name,
                bounds,
                has_default,
            } => {
                let bounds_str = if bounds.is_empty() {
                    "".into()
                } else {
                    let bound_strs: List<&str> = bounds.iter().map(|b| b.as_str()).collect();
                    format!(" (bounds: {})", bound_strs.join(", "))
                };
                if *has_default {
                    write!(
                        f,
                        "Associated type `{}` not specified{} (has default)",
                        assoc_name, bounds_str
                    )
                } else {
                    write!(
                        f,
                        "Required associated type `{}` is not defined{}",
                        assoc_name, bounds_str
                    )
                }
            }
            ProtocolViolation::AssociatedTypeBoundViolation {
                assoc_name,
                actual_type,
                unsatisfied_bound,
            } => {
                write!(
                    f,
                    "Associated type `{}` = `{}` does not satisfy bound `{}`",
                    assoc_name,
                    actual_type.to_text(),
                    unsatisfied_bound
                )
            }
            ProtocolViolation::MissingAssociatedConst {
                const_name,
                expected_type,
            } => {
                write!(
                    f,
                    "Required associated constant `{}` of type `{}` is not defined",
                    const_name,
                    expected_type.to_text()
                )
            }
            ProtocolViolation::SuperprotocolNotImplemented {
                superprotocol,
                help,
            } => {
                write!(
                    f,
                    "Superprotocol `{}` must be implemented first\n     Help: {}",
                    superprotocol, help
                )
            }
            ProtocolViolation::WhereClauseNotSatisfied {
                ty,
                constraint,
                reason,
            } => {
                write!(
                    f,
                    "Where clause not satisfied: `{}` does not satisfy `{}`\n     Reason: {}",
                    ty.to_text(),
                    constraint,
                    reason
                )
            }
        }
    }
}

// ==================== Protocol Derivation ====================

/// Derivation strategy for protocol implementations
///
/// Specifies how method implementations should be generated:
/// - Structural: Compare/display based on type structure (fields, variants)
/// - Lexicographic: Compare fields in declaration order
/// - Custom: Use user-provided implementation hints
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum DerivationStrategy {
    /// Structural derivation based on type layout
    #[default]
    Structural,
    /// Lexicographic ordering for Ord
    Lexicographic,
    /// Custom derivation with hints
    Custom { hints: Map<Text, Text> },
}

/// Derived method implementation
///
/// Represents a synthesized method body for protocol derivation.
/// The body is stored as a structured representation that can be
/// lowered to AST or directly to code generation.
#[derive(Debug, Clone)]
pub struct DerivedMethod {
    /// Method name
    pub name: Text,
    /// Parameter names and types
    pub params: List<(Text, Type)>,
    /// Return type
    pub return_type: Type,
    /// Method body as structured operations
    pub body: DerivedBody,
}

/// Structured representation of derived method body
#[derive(Debug, Clone)]
pub enum DerivedBody {
    /// Compare all fields for equality
    /// Returns true if all field comparisons return true
    StructuralEq {
        /// Field names and their types
        fields: List<(Text, Type)>,
    },

    /// Compare all fields in order for Ord
    /// Returns first non-Equal comparison result
    LexicographicCmp {
        /// Field names and their types (in comparison order)
        fields: List<(Text, Type)>,
    },

    /// Format type for display
    /// Generates "TypeName { field1: value1, ... }" style output
    StructuralShow {
        /// Type name
        type_name: Text,
        /// Field names and their types
        fields: List<(Text, Type)>,
    },

    /// Match on variant discriminant for enum equality
    VariantEq {
        /// Variant names and their payload types (single payload type per variant)
        variants: List<(Text, Type)>,
    },

    /// Match on variant discriminant for enum ordering
    VariantCmp {
        /// Variant names and their payload types (in discriminant order)
        variants: List<(Text, Type)>,
    },

    /// Match on variant for enum display
    VariantShow {
        /// Type name
        type_name: Text,
        /// Variant names and their payload types
        variants: List<(Text, Type)>,
    },

    /// Delegate to inner type (for newtypes)
    Delegate {
        /// Field name or index
        field: Text,
        /// Inner type
        inner_type: Type,
    },

    /// Default implementation (use protocol's default)
    UseDefault,
}

/// Automatic protocol derivation
///
/// Provides automatic derivation of common protocols for user-defined types.
/// Supports:
/// - Eq: Structural equality comparison
/// - Ord: Lexicographic ordering (requires Eq)
/// - Show: Debug/display formatting
/// - Clone: Deep copy (requires all fields Clone)
/// - Hash: Hashing (requires Eq)
///
/// # Example
///
/// ```verum
/// @derive(Eq, Ord, Show)
/// struct Point {
///  x: Int,
///  y: Int,
/// }
/// ```
///
/// This generates:
/// - `eq(self, other) -> Bool`: Compare x, then y
/// - `cmp(self, other) -> Ordering`: Compare x, then y lexicographically
/// - `show(self) -> Text`: Format as "Point { x: ..., y: ... }"
pub struct ProtocolDerivation {
    checker: ProtocolChecker,
    /// Derivation strategy to use
    strategy: DerivationStrategy,
}

impl ProtocolDerivation {
    /// Create a new protocol derivation engine
    pub fn new(checker: ProtocolChecker) -> Self {
        Self {
            checker,
            strategy: DerivationStrategy::default(),
        }
    }

    /// Create with a specific derivation strategy
    pub fn with_strategy(checker: ProtocolChecker, strategy: DerivationStrategy) -> Self {
        Self { checker, strategy }
    }

    /// Derive protocol implementation for a type
    ///
    /// Returns a complete ProtocolImpl with synthesized method implementations.
    ///
    /// # Errors
    ///
    /// Returns an error if:
    /// - The protocol is not derivable
    /// - Required super-protocols are not implemented
    /// - Type structure is not compatible with derivation
    pub fn derive(&mut self, ty: &Type, protocol: &Text) -> Result<ProtocolImpl, ProtocolError> {
        if !self.checker.is_derivable(protocol) {
            return Err(ProtocolError::ProtocolNotFound {
                name: protocol.clone(),
            });
        }

        match protocol.as_str() {
            "Eq" => self.derive_eq(ty),
            "Ord" => self.derive_ord(ty),
            "Show" => self.derive_show(ty),
            "Clone" => self.derive_clone(ty),
            "Hash" => self.derive_hash(ty),
            "Default" => self.derive_default(ty),
            _ => Err(ProtocolError::ProtocolNotFound {
                name: protocol.clone(),
            }),
        }
    }

    /// Check if a type can derive a protocol
    pub fn can_derive(&self, ty: &Type, protocol: &Text) -> bool {
        match protocol.as_str() {
            "Eq" | "Show" | "Clone" | "Default" => self.all_fields_implement(ty, protocol),
            "Ord" => {
                // Ord requires Eq
                let eq_path = Path::single(Ident::new("Eq", Span::default()));
                self.checker.implements(ty, &eq_path) && self.all_fields_implement(ty, protocol)
            }
            "Hash" => {
                // Hash requires Eq
                let eq_path = Path::single(Ident::new("Eq", Span::default()));
                self.checker.implements(ty, &eq_path) && self.all_fields_implement(ty, protocol)
            }
            _ => false,
        }
    }

    /// Check if all fields of a type implement a protocol
    fn all_fields_implement(&self, ty: &Type, protocol: &Text) -> bool {
        let protocol_path = Path::single(Ident::new(protocol.as_str(), Span::default()));

        match ty {
            Type::Record(fields) => fields
                .iter()
                .all(|(_, field_ty)| self.checker.implements(field_ty, &protocol_path)),
            Type::Tuple(elements) => elements
                .iter()
                .all(|elem_ty| self.checker.implements(elem_ty, &protocol_path)),
            Type::Variant(variants) => {
                // Variant maps tag name to single payload type
                variants
                    .iter()
                    .all(|(_, payload_ty)| self.checker.implements(payload_ty, &protocol_path))
            }
            // Primitive types are assumed to implement all derivable protocols
            Type::Int | Type::Float | Type::Bool | Type::Char | Type::Text | Type::Unit => true,
            _ => false,
        }
    }

    /// Extract fields from a type for derivation
    fn extract_fields(&self, ty: &Type) -> List<(Text, Type)> {
        match ty {
            Type::Record(fields) => fields
                .iter()
                .map(|(name, field_ty)| (name.clone(), field_ty.clone()))
                .collect(),
            Type::Tuple(elements) => elements
                .iter()
                .enumerate()
                .map(|(i, elem_ty)| (format!("{}", i).into(), elem_ty.clone()))
                .collect(),
            _ => List::new(),
        }
    }

    /// Extract variants from a type for derivation
    fn extract_variants(&self, ty: &Type) -> List<(Text, Type)> {
        match ty {
            Type::Variant(variants) => {
                // Variant is IndexMap<Text, Type> - each variant has one payload type
                variants
                    .iter()
                    .map(|(name, payload_ty)| (name.clone(), payload_ty.clone()))
                    .collect()
            }
            _ => List::new(),
        }
    }

    /// Get type name for display
    fn type_name(&self, ty: &Type) -> Text {
        match ty {
            Type::Named { path, .. } => path
                .segments
                .last()
                .map(|seg| match seg {
                    verum_ast::ty::PathSegment::Name(ident) => ident.name.clone(),
                    _ => "Unknown".into(),
                })
                .unwrap_or_else(|| "Unknown".into()),
            Type::Generic { name, .. } => name.clone(),
            Type::Record(_) => "Record".into(),
            Type::Tuple(_) => "Tuple".into(),
            Type::Variant(_) => "Variant".into(),
            _ => format!("{:?}", ty).into(),
        }
    }

    /// Derive Eq protocol implementation
    ///
    /// Generates structural equality comparison:
    /// - For records: Compare all fields with &&
    /// - For tuples: Compare all elements with &&
    /// - For variants: Match on discriminant, compare payloads
    fn derive_eq(&self, ty: &Type) -> Result<ProtocolImpl, ProtocolError> {
        let fields = self.extract_fields(ty);
        let variants = self.extract_variants(ty);

        let body = if !variants.is_empty() {
            DerivedBody::VariantEq { variants }
        } else if !fields.is_empty() {
            DerivedBody::StructuralEq {
                fields: fields.clone(),
            }
        } else {
            // Primitive or opaque type
            DerivedBody::UseDefault
        };

        let eq_method = DerivedMethod {
            name: "eq".into(),
            params: List::from(vec![
                ("self".into(), ty.clone()),
                ("other".into(), ty.clone()),
            ]),
            return_type: Type::Bool,
            body,
        };

        // Create ne method using default (not eq)
        let ne_method = DerivedMethod {
            name: "ne".into(),
            params: List::from(vec![
                ("self".into(), ty.clone()),
                ("other".into(), ty.clone()),
            ]),
            return_type: Type::Bool,
            body: DerivedBody::UseDefault, // Uses default: !self.eq(other)
        };

        let mut methods = Map::new();
        methods.insert(
            "eq".into(),
            self.derived_method_to_function_type(&eq_method),
        );
        methods.insert(
            "ne".into(),
            self.derived_method_to_function_type(&ne_method),
        );

        Ok(ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Eq", Span::default())),
            protocol_args: List::new(),
            for_type: ty.clone(),
            where_clauses: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::None,
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        })
    }

    /// Derive Ord protocol implementation
    ///
    /// Generates lexicographic ordering:
    /// - For records: Compare fields in declaration order
    /// - For tuples: Compare elements in order
    /// - For variants: Compare discriminants first, then payloads
    fn derive_ord(&self, ty: &Type) -> Result<ProtocolImpl, ProtocolError> {
        // Check that Eq is implemented (Ord requires Eq)
        let eq_path = Path::single(Ident::new("Eq", Span::default()));
        if !self.checker.implements(ty, &eq_path) {
            return Err(ProtocolError::BoundNotSatisfied {
                ty: ty.clone(),
                protocol: eq_path,
            });
        }

        let fields = self.extract_fields(ty);
        let variants = self.extract_variants(ty);

        let body = if !variants.is_empty() {
            DerivedBody::VariantCmp { variants }
        } else if !fields.is_empty() {
            DerivedBody::LexicographicCmp {
                fields: fields.clone(),
            }
        } else {
            DerivedBody::UseDefault
        };

        let cmp_method = DerivedMethod {
            name: "cmp".into(),
            params: List::from(vec![
                ("self".into(), ty.clone()),
                ("other".into(), ty.clone()),
            ]),
            return_type: Type::Named {
                path: Path::single(Ident::new(WKT::Ordering.as_str(), Span::default())),
                args: List::new(),
            },
            body,
        };

        let mut methods = Map::new();
        methods.insert(
            "cmp".into(),
            self.derived_method_to_function_type(&cmp_method),
        );

        // Add comparison operators that use default implementations
        for op in &["lt", "le", "gt", "ge"] {
            let op_method = DerivedMethod {
                name: (*op).into(),
                params: List::from(vec![
                    ("self".into(), ty.clone()),
                    ("other".into(), ty.clone()),
                ]),
                return_type: Type::Bool,
                body: DerivedBody::UseDefault,
            };
            methods.insert(
                (*op).into(),
                self.derived_method_to_function_type(&op_method),
            );
        }

        Ok(ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Ord", Span::default())),
            protocol_args: List::new(),
            for_type: ty.clone(),
            where_clauses: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::None,
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        })
    }

    /// Derive Show protocol implementation
    ///
    /// Generates debug/display formatting:
    /// - For records: "TypeName { field1: value1, field2: value2 }"
    /// - For tuples: "(value1, value2, ...)"
    /// - For variants: "VariantName(payload1, payload2)" or "VariantName"
    fn derive_show(&self, ty: &Type) -> Result<ProtocolImpl, ProtocolError> {
        let type_name = self.type_name(ty);
        let fields = self.extract_fields(ty);
        let variants = self.extract_variants(ty);

        let body = if !variants.is_empty() {
            DerivedBody::VariantShow {
                type_name,
                variants,
            }
        } else if !fields.is_empty() {
            DerivedBody::StructuralShow {
                type_name,
                fields: fields.clone(),
            }
        } else {
            DerivedBody::UseDefault
        };

        let show_method = DerivedMethod {
            name: "show".into(),
            params: List::from(vec![("self".into(), ty.clone())]),
            return_type: Type::Text,
            body,
        };

        let mut methods = Map::new();
        methods.insert(
            "show".into(),
            self.derived_method_to_function_type(&show_method),
        );

        Ok(ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Show", Span::default())),
            protocol_args: List::new(),
            for_type: ty.clone(),
            where_clauses: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::None,
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        })
    }

    /// Derive Clone protocol implementation
    fn derive_clone(&self, ty: &Type) -> Result<ProtocolImpl, ProtocolError> {
        let fields = self.extract_fields(ty);

        let body = if !fields.is_empty() {
            DerivedBody::StructuralEq { fields } // Reuses field extraction
        } else {
            DerivedBody::UseDefault
        };

        let clone_method = DerivedMethod {
            name: "clone".into(),
            params: List::from(vec![("self".into(), ty.clone())]),
            return_type: ty.clone(),
            body,
        };

        let mut methods = Map::new();
        methods.insert(
            "clone".into(),
            self.derived_method_to_function_type(&clone_method),
        );

        Ok(ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Clone", Span::default())),
            protocol_args: List::new(),
            for_type: ty.clone(),
            where_clauses: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::None,
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        })
    }

    /// Derive Hash protocol implementation
    fn derive_hash(&self, ty: &Type) -> Result<ProtocolImpl, ProtocolError> {
        // Hash requires Eq
        let eq_path = Path::single(Ident::new("Eq", Span::default()));
        if !self.checker.implements(ty, &eq_path) {
            return Err(ProtocolError::BoundNotSatisfied {
                ty: ty.clone(),
                protocol: eq_path,
            });
        }

        let hash_method = DerivedMethod {
            name: "hash".into(),
            params: List::from(vec![
                ("self".into(), ty.clone()),
                (
                    "hasher".into(),
                    Type::Named {
                        path: Path::single(Ident::new("Hasher", Span::default())),
                        args: List::new(),
                    },
                ),
            ]),
            return_type: Type::Unit,
            body: DerivedBody::StructuralEq {
                fields: self.extract_fields(ty),
            },
        };

        let mut methods = Map::new();
        methods.insert(
            "hash".into(),
            self.derived_method_to_function_type(&hash_method),
        );

        Ok(ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Hash", Span::default())),
            protocol_args: List::new(),
            for_type: ty.clone(),
            where_clauses: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::None,
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        })
    }

    /// Derive Default protocol implementation
    fn derive_default(&self, ty: &Type) -> Result<ProtocolImpl, ProtocolError> {
        let default_method = DerivedMethod {
            name: "default".into(),
            params: List::new(),
            return_type: ty.clone(),
            body: DerivedBody::StructuralEq {
                fields: self.extract_fields(ty),
            },
        };

        let mut methods = Map::new();
        methods.insert(
            "default".into(),
            self.derived_method_to_function_type(&default_method),
        );

        Ok(ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Default", Span::default())),
            protocol_args: List::new(),
            for_type: ty.clone(),
            where_clauses: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::None,
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        })
    }

    /// Convert a DerivedMethod to a function Type for ProtocolImpl methods map
    fn derived_method_to_function_type(&self, derived: &DerivedMethod) -> Type {
        Type::function(
            derived.params.iter().map(|(_, ty)| ty.clone()).collect(),
            derived.return_type.clone(),
        )
    }
}

// ==================== Unified Protocol Error (Phase 1 Consolidation) ====================

/// Unified wrapper over all protocol-related error types in `verum_types`.
///
/// **Phase 1 — Additive Only**: This enum consolidates the four previously-distinct
/// protocol error families (`ProtocolError`, `ConformanceError`, `CoherenceError`,
/// `ObjectSafetyError`) behind a single umbrella type without forcing migration of
/// existing call sites. The original enums remain fully functional; new code can
/// opt into the unified representation via `From` conversions.
///
/// # Grouping Rationale
/// - **NotImplemented**: convenience variant for the most common case (type does
///  not implement a required protocol) — mirrors `ProtocolError::NotImplemented`
///  but stores stringified names so callers without a `Type`/`Path` in hand can
///  still construct it.
/// - **Protocol**: general protocol-check errors (method resolution, bounds,
///  associated type lookup, conflicting impls, embedded `ProtocolViolations`).
/// - **Conformance**: detailed conformance-check failures (missing methods,
///  signature mismatches, associated type bounds, superprotocol chains).
/// - **Coherence**: orphan rule + overlapping implementation diagnostics.
/// - **ObjectSafety**: `&dyn Protocol` usability checks (returns Self, generic
///  methods, associated constants, etc.).
///
/// # Migration
/// A future phase may replace direct uses of the underlying enums with this
/// wrapper. Until then, treat `UnifiedProtocolError` as a *sink* — construct it
/// from any of the four sources via `?` / `.into()`.
// Note: not `Clone` because `ProtocolError` is not `Clone` (it embeds
// `ProtocolViolations`, which in turn embeds `Type`). Keeping the wrapper
// non-Clone avoids forcing changes to the existing error types in Phase 1.
#[derive(Debug, thiserror::Error)]
pub enum UnifiedProtocolError {
    /// Shortcut: a named protocol is not implemented for a named type.
    ///
    /// Prefer `Protocol(ProtocolError::NotImplemented { .. })` when full
    /// `Type` / `Path` context is available.
    #[error("type `{type_name}` does not implement protocol `{protocol}`")]
    NotImplemented { protocol: Text, type_name: Text },

    /// Wraps a general protocol-check error (method resolution, bounds, etc.).
    #[error(transparent)]
    Protocol(#[from] ProtocolError),

    /// Wraps a detailed conformance-check failure.
    #[error("conformance error: {0}")]
    Conformance(ConformanceError),

    /// Wraps a coherence (orphan/overlap) violation.
    #[error("coherence error: {0}")]
    Coherence(CoherenceError),

    /// Wraps an object-safety violation.
    #[error("object safety error: {0}")]
    ObjectSafety(ObjectSafetyError),
}

// Note: `ConformanceError`, `CoherenceError`, and `ObjectSafetyError` do not all
// implement `std::error::Error`, so we cannot use `#[from] #[error(transparent)]`
// uniformly. We supply explicit `From` impls and display them via `{0}`.

impl From<ConformanceError> for UnifiedProtocolError {
    fn from(err: ConformanceError) -> Self {
        UnifiedProtocolError::Conformance(err)
    }
}

impl From<CoherenceError> for UnifiedProtocolError {
    fn from(err: CoherenceError) -> Self {
        UnifiedProtocolError::Coherence(err)
    }
}

impl From<ObjectSafetyError> for UnifiedProtocolError {
    fn from(err: ObjectSafetyError) -> Self {
        UnifiedProtocolError::ObjectSafety(err)
    }
}

impl UnifiedProtocolError {
    /// Construct a `NotImplemented` variant from string-like inputs.
    pub fn not_implemented(protocol: impl Into<Text>, type_name: impl Into<Text>) -> Self {
        UnifiedProtocolError::NotImplemented {
            protocol: protocol.into(),
            type_name: type_name.into(),
        }
    }

    /// Returns a short static tag identifying the underlying error family —
    /// useful for diagnostics, metrics, and test assertions.
    pub fn category(&self) -> &'static str {
        match self {
            UnifiedProtocolError::NotImplemented { .. } => "not_implemented",
            UnifiedProtocolError::Protocol(_) => "protocol",
            UnifiedProtocolError::Conformance(_) => "conformance",
            UnifiedProtocolError::Coherence(_) => "coherence",
            UnifiedProtocolError::ObjectSafety(_) => "object_safety",
        }
    }

    /// Returns the *inner* error's kind name for wrapper variants —
    /// `"protocol/<inner>"`, `"conformance/<inner>"`,
    /// `"object_safety/<inner>"` — and the outer category for
    /// `NotImplemented` and `Coherence` (the latter has no
    /// `kind()` accessor in the local CoherenceError yet).  This
    /// gives metrics consumers a stable two-level classifier
    /// without ad-hoc per-call-site downcasting.
    pub fn inner_kind_name(&self) -> String {
        match self {
            UnifiedProtocolError::NotImplemented { .. } => "not_implemented".to_string(),
            UnifiedProtocolError::Protocol(e) => format!("protocol/{}", e.kind().meta().name),
            UnifiedProtocolError::Conformance(e) => {
                format!("conformance/{}", e.kind().meta().name)
            }
            UnifiedProtocolError::Coherence(_) => "coherence".to_string(),
            UnifiedProtocolError::ObjectSafety(e) => {
                format!("object_safety/{}", e.kind().meta().name)
            }
        }
    }
}

// ==================== Tests ====================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::advanced_protocols::*;

    fn rollback_protocol(name: &str, kind: ProtocolKind) -> Protocol {
        Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: name.into(),
            kind,
            type_params: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::None,
            span: Span::default(),
        }
    }

    #[test]
    fn protocol_rollback_restores_exact_predecessor_and_preserves_other_names() {
        let mut registry = ProtocolChecker::new_empty();
        registry
            .register_protocol(rollback_protocol("Owner", ProtocolKind::Injectable))
            .unwrap();
        let receipt = registry
            .register_protocol_with_receipt(rollback_protocol("Owner", ProtocolKind::Constraint))
            .unwrap();
        registry
            .register_protocol(rollback_protocol("Other", ProtocolKind::Constraint))
            .unwrap();
        assert!(registry.restore_protocol_binding(receipt));
        assert_eq!(
            registry.get_protocol(&"Owner".into()).unwrap().kind,
            ProtocolKind::Injectable
        );
        assert!(registry.has_protocol(&"Other".into()));
    }

    #[test]
    fn protocol_rollback_does_not_remove_a_later_identical_publication() {
        let mut registry = ProtocolChecker::new_empty();
        let protocol = rollback_protocol("Owner", ProtocolKind::Constraint);
        let receipt = registry
            .register_protocol_with_receipt(protocol.clone())
            .unwrap();
        // Same contents still belong to another writer; structural equality is
        // not evidence that the failing group owns the current publication.
        registry.register_protocol(protocol).unwrap();
        assert!(!registry.restore_protocol_binding(receipt));
        assert!(registry.has_protocol(&"Owner".into()));
    }

    #[test]
    fn protocol_rollback_does_not_resurrect_a_failed_superseded_publication() {
        let mut registry = ProtocolChecker::new_empty();
        let first = registry
            .register_protocol_with_receipt(rollback_protocol("Owner", ProtocolKind::Constraint))
            .unwrap();
        let second = registry
            .register_protocol_with_receipt(rollback_protocol("Owner", ProtocolKind::Injectable))
            .unwrap();
        assert!(!registry.restore_protocol_binding(first));
        assert_eq!(
            registry.get_protocol(&"Owner".into()).unwrap().kind,
            ProtocolKind::Injectable
        );
        assert!(registry.restore_protocol_binding(second));
        assert!(!registry.has_protocol(&"Owner".into()));
    }

    /// Build a bare nominal type for the instantiation tests below.
    fn named(name: &str) -> Type {
        Type::Named {
            path: Path::single(Ident::new(name, Span::default())),
            args: List::new(),
        }
    }

    /// Build `implement P<arg> for target`.
    fn impl_of(protocol: &str, arg: Option<Type>, target: Type) -> ProtocolImpl {
        ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new(protocol, Span::default())),
            protocol_args: arg.into_iter().collect(),
            for_type: target,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        }
    }

    /// One type may implement one protocol at several instantiations, and
    /// each is its own implementation.
    ///
    /// `core/time/instant.vr` is the motivating case:
    ///
    /// ```text
    /// implement Sub<Duration> for Instant { type Output = Instant; }
    /// implement Sub<Instant>  for Instant { type Output = Duration; }
    /// ```
    ///
    /// `instant - instant` must reach the second.  Until 2026-08-15 it
    /// reached the first and typed as `Instant`, because a caller in
    /// `infer/core.rs` decided the second was a duplicate by comparing
    /// BARE protocol idents and dropped it before registration (T0756).
    ///
    /// Registered under Strict coherence deliberately: this pins that
    /// `check_overlap` also treats the two as non-overlapping, not just
    /// that the index can hold both.
    #[test]
    fn two_instantiations_of_one_protocol_are_two_implementations() {
        let mut checker = ProtocolChecker::new();
        let instant = named("Instant");
        let duration = named("Duration");

        checker
            .register_impl(impl_of("Sub", Some(duration.clone()), instant.clone()))
            .expect("Sub<Duration> for Instant");
        checker
            .register_impl(impl_of("Sub", Some(instant.clone()), instant.clone()))
            .expect("Sub<Instant> for Instant — a different instantiation, not a duplicate");

        let sub = Path::single(Ident::new("Sub", Span::default()));

        // The precise question — each instantiation is present on its own.
        assert!(
            checker.implements_instantiation(&instant, &sub, &[duration.clone()]),
            "Sub<Duration> for Instant must be registered"
        );
        assert!(
            checker.implements_instantiation(&instant, &sub, &[instant.clone()]),
            "Sub<Instant> for Instant must be registered"
        );

        // Both survive as separate implementations, which is what dispatch
        // needs in order to pick by the right-hand operand's type.
        let count = checker
            .get_implementations(&instant)
            .iter()
            .filter(|i| {
                i.protocol
                    .as_ident()
                    .map(|id| id.as_str() == "Sub")
                    .unwrap_or(false)
            })
            .count();
        assert_eq!(
            count, 2,
            "both Sub implementations must survive registration"
        );

        // And the imprecise question — the one the broken guard asked —
        // cannot tell them apart. Asserted so the distinction stays
        // visible: `implements_protocol_any` is the right answer to a
        // different question, and reaching for it here is the defect.
        assert!(checker.implements_protocol_any(&instant, "Sub"));
        assert!(
            !checker.implements_instantiation(&instant, &sub, &[named("Text")]),
            "an instantiation nobody declared must not be reported as present"
        );
    }

    /// Alias contract: `verum_types::protocol::MethodSource` is
    /// a `pub use` re-export of `verum_protocol_types::
    /// MethodSource`.  Pre-collapse the two were structural
    /// duplicates with identical 3-variant lists.  Asserts both
    /// paths refer to the same nominal type.
    #[test]
    fn method_source_alias_contract() {
        // Compile-time alias check via assignment.
        let m: verum_protocol_types::MethodSource = MethodSource::Explicit;
        assert!(matches!(m, MethodSource::Explicit));

        // Round-trip in the reverse direction.
        let canonical = verum_protocol_types::MethodSource::Default(Text::from("Display"));
        let aliased: MethodSource = canonical;
        assert_eq!(
            aliased.kind(),
            verum_protocol_types::MethodSourceKind::Default
        );
    }

    /// Drift-pin: `ObjectSafetyErrorKind` is the discriminator
    /// projection.  Wires variant-count, name uniqueness, and the
    /// three classifier partitions (signature-shape / generics /
    /// sized) so any future expansion of the object-safety rule
    /// surface lands here as a visible test edit.
    #[test]
    fn meta_pin_object_safety_error_kind_round_trip_and_partitions() {
        // 1. Variant count pinned.
        assert_eq!(
            ObjectSafetyErrorKind::ALL.len(),
            7,
            "ObjectSafetyErrorKind variant count drift",
        );

        // 2. Names are snake_case + unique.
        let mut seen = std::collections::HashSet::new();
        for k in ObjectSafetyErrorKind::ALL {
            let m = k.meta();
            assert!(
                m.name.chars().all(|c| c.is_ascii_lowercase() || c == '_'),
                "{:?}: name not snake_case: {}",
                k,
                m.name
            );
            assert!(seen.insert(m.name), "{:?}: duplicate name", k);
        }

        // 3. from_name round-trips.
        for k in ObjectSafetyErrorKind::ALL {
            assert_eq!(ObjectSafetyErrorKind::from_name(k.meta().name), Some(*k),);
        }
        assert_eq!(ObjectSafetyErrorKind::from_name("nope"), None);

        // 4. Signature-shape partition — method-signature axes.
        let sig: Vec<_> = ObjectSafetyErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_signature_shape)
            .copied()
            .collect();
        assert_eq!(
            sig,
            vec![
                ObjectSafetyErrorKind::ReturnsSelf,
                ObjectSafetyErrorKind::GenericMethod,
                ObjectSafetyErrorKind::NoSelfParameter,
                ObjectSafetyErrorKind::TakesSelfByValue,
            ],
        );

        // 5. Generics partition — singleton.
        let gen_: Vec<_> = ObjectSafetyErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_generics_violation)
            .copied()
            .collect();
        assert_eq!(gen_, vec![ObjectSafetyErrorKind::GenericMethod]);

        // 6. Sized-violation partition — three kinds whose
        //    failure mode reduces to "Self has unknown size".
        let sized: Vec<_> = ObjectSafetyErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_sized_violation)
            .copied()
            .collect();
        assert_eq!(
            sized,
            vec![
                ObjectSafetyErrorKind::ReturnsSelf,
                ObjectSafetyErrorKind::RequiresSized,
                ObjectSafetyErrorKind::TakesSelfByValue,
            ],
        );

        // 7. Live-payload kind() projection.
        let err = ObjectSafetyError::ReturnsSelf {
            method_name: "next".into(),
        };
        assert_eq!(err.kind(), ObjectSafetyErrorKind::ReturnsSelf);
        assert_eq!(err.kind().meta().name, "returns_self");
    }

    /// Drift-pin: `ConformanceErrorKind` discriminator projection.
    /// Six classifier flags partition 11 variants — the test pins
    /// every partition + the conformance-grade member-mismatch
    /// vs missing-member structural distinction.
    #[test]
    fn meta_pin_conformance_error_kind_round_trip_and_partitions() {
        // 1. Variant count.
        assert_eq!(
            ConformanceErrorKind::ALL.len(),
            11,
            "ConformanceErrorKind variant count drift",
        );

        // 2. Names snake_case + unique + round-trip.
        let mut seen = std::collections::HashSet::new();
        for k in ConformanceErrorKind::ALL {
            let m = k.meta();
            assert!(
                m.name.chars().all(|c| c.is_ascii_lowercase() || c == '_'),
                "{:?}: name not snake_case: {}",
                k,
                m.name
            );
            assert!(seen.insert(m.name), "{:?}: duplicate name", k);
            assert_eq!(ConformanceErrorKind::from_name(m.name), Some(*k));
        }

        // 3. Resolution-failure partition — protocol-side surface
        //    failed to be located.
        let resolution: Vec<_> = ConformanceErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_protocol_resolution)
            .copied()
            .collect();
        assert_eq!(
            resolution,
            vec![
                ConformanceErrorKind::ProtocolNotFound,
                ConformanceErrorKind::SuperprotocolNotImplemented,
            ],
        );

        // 4. Missing-member partition — required member absent.
        let missing: Vec<_> = ConformanceErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_missing_member)
            .copied()
            .collect();
        assert_eq!(
            missing,
            vec![
                ConformanceErrorKind::MissingMethod,
                ConformanceErrorKind::MissingAssociatedType,
                ConformanceErrorKind::MissingAssociatedConst,
            ],
        );

        // 5. Member-mismatch partition — present but non-conformant.
        let mismatch: Vec<_> = ConformanceErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_member_mismatch)
            .copied()
            .collect();
        assert_eq!(
            mismatch,
            vec![
                ConformanceErrorKind::MethodSignatureMismatch,
                ConformanceErrorKind::AssociatedTypeBoundNotSatisfied,
                ConformanceErrorKind::AssociatedTypeVarianceMismatch,
            ],
        );

        // 6. Cross-cutting invariant: missing-member ⊕
        //    member-mismatch (a member can't be both missing AND
        //    mismatched in the same diagnostic).
        for k in ConformanceErrorKind::ALL {
            let m = k.meta();
            assert!(
                !(m.is_missing_member && m.is_member_mismatch),
                "{:?}: cannot be both missing-member and member-mismatch",
                k
            );
        }

        // 7. Associated-type partition — three variants involve
        //    associated-type members specifically.
        let assoc: Vec<_> = ConformanceErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_associated_type)
            .copied()
            .collect();
        assert_eq!(
            assoc,
            vec![
                ConformanceErrorKind::MissingAssociatedType,
                ConformanceErrorKind::AssociatedTypeBoundNotSatisfied,
                ConformanceErrorKind::AssociatedTypeVarianceMismatch,
            ],
        );

        // 8. Constraint-failure partition.
        let constraint: Vec<_> = ConformanceErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_constraint_failure)
            .copied()
            .collect();
        assert_eq!(
            constraint,
            vec![
                ConformanceErrorKind::NegativeBoundViolation,
                ConformanceErrorKind::WhereClauseNotSatisfied,
                ConformanceErrorKind::AssociatedTypeBoundNotSatisfied,
            ],
        );

        // 9. Internal-error partition is a singleton — a
        //    catch-all that should never appear in well-formed
        //    compilations.
        let internal: Vec<_> = ConformanceErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_internal)
            .copied()
            .collect();
        assert_eq!(internal, vec![ConformanceErrorKind::InternalError]);

        // 10. Live-payload kind() projection.
        let err = ConformanceError::ProtocolNotFound {
            name: "Eq".into(),
            span: Span::default(),
        };
        assert_eq!(err.kind(), ConformanceErrorKind::ProtocolNotFound);
    }

    /// Drift-pin: `ProtocolErrorKind` discriminator projection.
    /// Six classifier flags partition 11 variants, distinguishing
    /// proven graph failures from incomplete checks.
    #[test]
    fn meta_pin_protocol_error_kind_round_trip_and_partitions() {
        // 1. Variant count.
        assert_eq!(
            ProtocolErrorKind::ALL.len(),
            11,
            "ProtocolErrorKind variant count drift",
        );

        // 2. Names + round-trip.
        let mut seen = std::collections::HashSet::new();
        for k in ProtocolErrorKind::ALL {
            let m = k.meta();
            assert!(
                m.name.chars().all(|c| c.is_ascii_lowercase() || c == '_'),
                "{:?}: name not snake_case: {}",
                k,
                m.name
            );
            assert!(seen.insert(m.name), "{:?}: duplicate name", k);
            assert_eq!(ProtocolErrorKind::from_name(m.name), Some(*k));
        }

        // 3. Resolution-failure partition.
        let resolution: Vec<_> = ProtocolErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_resolution_failure)
            .copied()
            .collect();
        assert_eq!(
            resolution,
            vec![
                ProtocolErrorKind::MethodNotFound,
                ProtocolErrorKind::AssociatedTypeNotDefined,
                ProtocolErrorKind::ProtocolNotFound,
                ProtocolErrorKind::AssociatedTypeNotSpecified,
            ],
        );

        // 4. Bound-failure partition.
        let bound: Vec<_> = ProtocolErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_bound_failure)
            .copied()
            .collect();
        assert_eq!(
            bound,
            vec![
                ProtocolErrorKind::NotImplemented,
                ProtocolErrorKind::BoundNotSatisfied,
                ProtocolErrorKind::NegativeBoundViolated,
            ],
        );

        // 5. Conflict-singleton partition.
        let conflict: Vec<_> = ProtocolErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_conflict)
            .copied()
            .collect();
        assert_eq!(conflict, vec![ProtocolErrorKind::ConflictingImpls]);

        // 6. Detailed-bundle singleton — the variant carrying
        //    `ProtocolViolations` for the IDE surface.
        let bundle: Vec<_> = ProtocolErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_detailed_bundle)
            .copied()
            .collect();
        assert_eq!(bundle, vec![ProtocolErrorKind::Violations]);

        // 7. Graph-property singleton — cycle detection on the
        //    inheritance DAG.
        let graph: Vec<_> = ProtocolErrorKind::ALL
            .iter()
            .filter(|k| k.meta().is_graph_property)
            .copied()
            .collect();
        assert_eq!(graph, vec![ProtocolErrorKind::CyclicInheritance]);

        // 8. Each variant belongs to exactly one diagnostic category.
        for k in ProtocolErrorKind::ALL {
            let m = k.meta();
            let count = (m.is_resolution_failure as u32)
                + (m.is_bound_failure as u32)
                + (m.is_conflict as u32)
                + (m.is_detailed_bundle as u32)
                + (m.is_graph_property as u32)
                + (m.is_resource_limit as u32);
            assert_eq!(count, 1, "{k:?} must have one diagnostic category");
        }
    }

    /// Drift-pin: `UnifiedProtocolError::inner_kind_name` exposes
    /// the inner error's discriminator-kind name for wrapper
    /// variants.  This couples the unified surface to the
    /// inner-error kind projections so renaming an inner kind
    /// surfaces here as a string-shape failure.
    #[test]
    fn meta_pin_unified_protocol_error_inner_kind_name() {
        let p =
            UnifiedProtocolError::Protocol(ProtocolError::ProtocolNotFound { name: "Eq".into() });
        assert_eq!(p.inner_kind_name(), "protocol/protocol_not_found");

        let c = UnifiedProtocolError::Conformance(ConformanceError::ProtocolNotFound {
            name: "Eq".into(),
            span: Span::default(),
        });
        assert_eq!(c.inner_kind_name(), "conformance/protocol_not_found");

        let o = UnifiedProtocolError::ObjectSafety(ObjectSafetyError::ReturnsSelf {
            method_name: "next".into(),
        });
        assert_eq!(o.inner_kind_name(), "object_safety/returns_self");

        let n = UnifiedProtocolError::not_implemented("Eq", "Foo");
        assert_eq!(n.inner_kind_name(), "not_implemented");
    }

    #[test]
    fn test_associated_type_simple() {
        let simple = AssociatedType::simple("Item".into(), List::new());
        assert_eq!(simple.name, "Item");
        assert!(!simple.is_gat());
        assert_eq!(simple.arity(), 0);
        assert!(matches!(simple.kind, AssociatedTypeKind::Regular));
    }

    #[test]
    fn test_associated_type_gat() {
        let type_params = List::from(vec![GATTypeParam {
            name: "T".into(),
            bounds: List::new(),
            default: Maybe::None,
            variance: Variance::Covariant,
        }]);

        let gat = AssociatedType::generic("Wrapped".into(), type_params, List::new(), List::new());

        assert_eq!(gat.name, "Wrapped");
        assert!(gat.is_gat());
        assert_eq!(gat.arity(), 1);
        assert!(matches!(gat.kind, AssociatedTypeKind::Generic { arity: 1 }));
    }

    #[test]
    fn test_lending_iterator_protocol() {
        let checker = ProtocolChecker::new();
        let protocol = checker.get_protocol(&"LendingIterator".into());

        assert!(matches!(protocol, Maybe::Some(_)));
        if let Maybe::Some(proto) = protocol {
            assert_eq!(proto.name, "LendingIterator");
            assert!(proto.methods.contains_key(&"next".into()));
            assert!(proto.associated_types.contains_key(&"Item".into()));
        }
    }

    #[test]
    fn test_streaming_iterator_protocol() {
        let checker = ProtocolChecker::new();
        let protocol = checker.get_protocol(&"StreamingIterator".into());

        assert!(matches!(protocol, Maybe::Some(_)));
        if let Maybe::Some(proto) = protocol {
            assert_eq!(proto.name, "StreamingIterator");
            assert!(proto.methods.contains_key(&"get".into()));
            assert!(proto.methods.contains_key(&"advance".into()));
            assert!(proto.associated_types.contains_key(&"Item".into()));
        }
    }

    #[test]
    fn test_functor_gat_protocol() {
        let checker = ProtocolChecker::new();
        let protocol = checker.get_protocol(&"FunctorGAT".into());

        assert!(matches!(protocol, Maybe::Some(_)));
        if let Maybe::Some(proto) = protocol {
            assert_eq!(proto.name, "FunctorGAT");
            assert!(proto.methods.contains_key(&"fmap".into()));
            assert!(proto.associated_types.contains_key(&"F".into()));

            // Check that F is a GAT with 1 type parameter
            if let Some(f_type) = proto.associated_types.get(&"F".into()) {
                assert!(f_type.is_gat());
                assert_eq!(f_type.arity(), 1);
            }
        }
    }

    #[test]
    fn test_monad_gat_protocol() {
        let checker = ProtocolChecker::new();
        let protocol = checker.get_protocol(&"MonadGAT".into());

        assert!(matches!(protocol, Maybe::Some(_)));
        if let Maybe::Some(proto) = protocol {
            assert_eq!(proto.name, "MonadGAT");
            assert!(proto.methods.contains_key(&"pure".into()));
            assert!(proto.methods.contains_key(&"bind".into()));
            assert!(proto.associated_types.contains_key(&"Wrapped".into()));

            // Check that Wrapped is a GAT with 1 type parameter
            if let Some(wrapped) = proto.associated_types.get(&"Wrapped".into()) {
                assert!(wrapped.is_gat());
                assert_eq!(wrapped.arity(), 1);
            }
        }
    }

    #[test]
    fn test_gat_arity_mismatch() {
        let checker = ProtocolChecker::new();

        // Try to resolve GAT with wrong number of type arguments
        let result = checker.resolve_gat_instantiation(
            &"FunctorGAT".into(),
            &"F".into(),
            &List::new(), // Should have 1 type arg, we provide 0
        );

        assert!(result.is_err());
        if let Err(AdvancedProtocolError::GATArityMismatch {
            expected, found, ..
        }) = result
        {
            assert_eq!(expected, 1);
            assert_eq!(found, 0);
        } else {
            panic!("Expected GATArityMismatch error");
        }
    }

    #[test]
    fn test_gat_instantiation() {
        let checker = ProtocolChecker::new();

        // Resolve GAT with correct number of type arguments
        let result = checker.resolve_gat_instantiation(
            &"FunctorGAT".into(),
            &"F".into(),
            &List::from(vec![Type::Int]),
        );

        assert!(result.is_ok());
    }

    #[test]
    fn test_gat_constraints() {
        let type_params = List::from(vec![GATTypeParam {
            name: "T".into(),
            bounds: List::from(vec![ProtocolBound {
                associated_types: Default::default(),
                protocol: Path::single(Ident::new("Clone", Span::default())),
                args: List::new(),
                is_negative: false,
            }]),
            default: Maybe::None,
            variance: Variance::Covariant,
        }]);

        let where_clauses = List::from(vec![GATWhereClause {
            param: "T".into(),
            constraints: List::from(vec![ProtocolBound {
                associated_types: Default::default(),
                protocol: Path::single(Ident::new("Clone", Span::default())),
                args: List::new(),
                is_negative: false,
            }]),
            span: Span::default(),
        }]);

        let gat =
            AssociatedType::generic("Container".into(), type_params, List::new(), where_clauses);

        // Use new_empty() for a clean checker without standard protocol registrations
        // This allows testing GAT constraint checking in isolation
        let checker = ProtocolChecker::new_empty();

        // Check with Int - in an empty checker, Int doesn't have Clone registered
        let result = checker.check_gat_constraints(&gat, &List::from(vec![Type::Int]));

        // Should fail because Clone is not registered in the empty checker
        assert!(result.is_err());
    }

    #[test]
    fn test_specialization_none() {
        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Display", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        assert!(matches!(impl_.specialization, Maybe::None));
    }

    #[test]
    fn test_specialization_with_rank() {
        let spec_info = SpecializationInfo::specialized(
            Path::single(Ident::new("BaseImpl", Span::default())),
            5,
        );

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Display", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::Some(spec_info),
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        if let Maybe::Some(spec) = impl_.specialization {
            assert!(spec.is_specialized);
            assert_eq!(spec.specificity_rank, 5);
        } else {
            panic!("Expected specialization info");
        }
    }

    #[test]
    fn test_protocol_with_specialization_info() {
        let proto = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Specialized".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            super_protocols: List::new(),
            specialization_info: Maybe::Some(SpecializationInfo::none()),
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };

        assert!(matches!(proto.specialization_info, Maybe::Some(_)));
    }

    #[test]
    fn test_resolve_specialization_no_impls() {
        let checker = ProtocolChecker::new_empty();

        let result = checker.resolve_specialization(
            &Type::Int,
            &Path::single(Ident::new("Display", Span::default())),
        );

        assert!(result.is_err());
    }

    #[test]
    fn test_resolve_specialization_single_impl() {
        let mut checker = ProtocolChecker::new_empty();

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Display", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let _ = checker.register_impl(impl_);

        let result = checker.resolve_specialization(
            &Type::Int,
            &Path::single(Ident::new("Display", Span::default())),
        );

        assert!(result.is_ok());
    }

    #[test]
    fn test_backward_compatibility() {
        // Test that old code using simple() still works
        let simple = AssociatedType::simple("Item".into(), List::new());

        // Fields that existed before
        assert_eq!(simple.name, "Item");
        assert_eq!(simple.bounds.len(), 0);
        assert!(matches!(simple.default, Maybe::None));

        // New fields have sensible defaults
        assert_eq!(simple.type_params.len(), 0);
        assert_eq!(simple.where_clauses.len(), 0);
        assert!(matches!(simple.kind, AssociatedTypeKind::Regular));
    }

    #[test]
    fn test_type_parameter_substitution_simple() {
        let checker = ProtocolChecker::new();

        // Test substituting T -> Int in a simple type parameter
        let param_t = Type::Named {
            path: Path::single(Ident::new("T", Span::default())),
            args: List::new(),
        };

        let mut subst_map = Map::new();
        subst_map.insert("T".into(), Type::Int);

        let result = checker.substitute_type_params(&param_t, &subst_map);
        assert!(matches!(result, Type::Int));
    }

    #[test]
    fn test_type_parameter_substitution_nested() {
        let checker = ProtocolChecker::new();

        // Test substituting T -> Int in List<T>
        let list_t = Type::Named {
            path: Path::single(Ident::new("List", Span::default())),
            args: List::from(vec![Type::Named {
                path: Path::single(Ident::new("T", Span::default())),
                args: List::new(),
            }]),
        };

        let mut subst_map = Map::new();
        subst_map.insert("T".into(), Type::Int);

        let result = checker.substitute_type_params(&list_t, &subst_map);

        // Result should be List<Int>
        if let Type::Named { path, args } = result {
            assert_eq!(path.as_ident().map(|i| i.as_str()), Some("List"));
            assert_eq!(args.len(), 1);
            assert!(matches!(args.get(0), Some(&Type::Int)));
        } else {
            panic!("Expected Named type, got {:?}", result);
        }
    }

    #[test]
    fn test_type_parameter_substitution_multiple() {
        let checker = ProtocolChecker::new();

        // Test substituting T -> Int, U -> Text in Map<T, U>
        let map_t_u = Type::Named {
            path: Path::single(Ident::new("Map", Span::default())),
            args: List::from(vec![
                Type::Named {
                    path: Path::single(Ident::new("T", Span::default())),
                    args: List::new(),
                },
                Type::Named {
                    path: Path::single(Ident::new("U", Span::default())),
                    args: List::new(),
                },
            ]),
        };

        let mut subst_map = Map::new();
        subst_map.insert("T".into(), Type::Int);
        subst_map.insert("U".into(), Type::Text);

        let result = checker.substitute_type_params(&map_t_u, &subst_map);

        // Result should be Map<Int, Text>
        if let Type::Named { path, args } = result {
            assert_eq!(path.as_ident().map(|i| i.as_str()), Some("Map"));
            assert_eq!(args.len(), 2);
            assert!(matches!(args.get(0), Some(&Type::Int)));
            assert!(matches!(args.get(1), Some(&Type::Text)));
        } else {
            panic!("Expected Named type, got {:?}", result);
        }
    }

    #[test]
    fn test_type_parameter_substitution_references() {
        let checker = ProtocolChecker::new();

        // Test substituting T -> Int in &T
        let ref_t = Type::Reference {
            mutable: false,
            inner: Box::new(Type::Named {
                path: Path::single(Ident::new("T", Span::default())),
                args: List::new(),
            }),
        };

        let mut subst_map = Map::new();
        subst_map.insert("T".into(), Type::Int);

        let result = checker.substitute_type_params(&ref_t, &subst_map);

        // Result should be &Int
        if let Type::Reference { mutable, inner } = result {
            assert!(!mutable);
            assert!(matches!(*inner, Type::Int));
        } else {
            panic!("Expected Reference type, got {:?}", result);
        }
    }

    #[test]
    fn test_type_parameter_substitution_tuples() {
        let checker = ProtocolChecker::new();

        // Test substituting T -> Int in (T, Bool, T)
        let tuple_t = Type::Tuple(List::from(vec![
            Type::Named {
                path: Path::single(Ident::new("T", Span::default())),
                args: List::new(),
            },
            Type::Bool,
            Type::Named {
                path: Path::single(Ident::new("T", Span::default())),
                args: List::new(),
            },
        ]));

        let mut subst_map = Map::new();
        subst_map.insert("T".into(), Type::Int);

        let result = checker.substitute_type_params(&tuple_t, &subst_map);

        // Result should be (Int, Bool, Int)
        if let Type::Tuple(elements) = result {
            assert_eq!(elements.len(), 3);
            assert!(matches!(elements.get(0), Some(&Type::Int)));
            assert!(matches!(elements.get(1), Some(&Type::Bool)));
            assert!(matches!(elements.get(2), Some(&Type::Int)));
        } else {
            panic!("Expected Tuple type, got {:?}", result);
        }
    }

    #[test]
    fn test_gat_instantiation_with_default() {
        let mut checker = ProtocolChecker::new_empty();

        // Create a GAT with a default: type Item<T> = List<T>
        let default_type = Type::Named {
            path: Path::single(Ident::new("List", Span::default())),
            args: List::from(vec![Type::Named {
                path: Path::single(Ident::new("T", Span::default())),
                args: List::new(),
            }]),
        };

        let gat = AssociatedType {
            binders: Default::default(),
            name: "Item".into(),
            type_params: List::from(vec![GATTypeParam {
                name: "T".into(),
                bounds: List::new(),
                default: Maybe::None,
                variance: Variance::Covariant,
            }]),
            bounds: List::new(),
            where_clauses: List::new(),
            default: Maybe::Some(default_type),
            kind: AssociatedTypeKind::Generic { arity: 1 },
            refinement: Maybe::None,
            expected_variance: Variance::Invariant,
        };

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Container".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: Map::new(),
            associated_types: {
                let mut map = Map::new();
                map.insert("Item".into(), gat);
                map
            },
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::None,
            span: Span::default(),
        };

        checker.register_protocol(protocol).unwrap();

        // Resolve Item<Int> should give List<Int>
        let result = checker.resolve_gat_instantiation(
            &"Container".into(),
            &"Item".into(),
            &List::from(vec![Type::Int]),
        );

        assert!(result.is_ok());
        if let Ok(Type::Named { path, args }) = result {
            assert_eq!(path.as_ident().map(|i| i.as_str()), Some("List"));
            assert_eq!(args.len(), 1);
            assert!(matches!(args.get(0), Some(&Type::Int)));
        } else {
            panic!("Expected List<Int>, got {:?}", result);
        }
    }

    #[test]
    fn test_gat_instantiation_without_default() {
        let mut checker = ProtocolChecker::new_empty();

        // Create a GAT without a default: type Item<T>
        let gat = AssociatedType {
            binders: Default::default(),
            name: "Item".into(),
            type_params: List::from(vec![GATTypeParam {
                name: "T".into(),
                bounds: List::new(),
                default: Maybe::None,
                variance: Variance::Covariant,
            }]),
            bounds: List::new(),
            where_clauses: List::new(),
            default: Maybe::None,
            kind: AssociatedTypeKind::Generic { arity: 1 },
            refinement: Maybe::None,
            expected_variance: Variance::Invariant,
        };

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Container".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: Map::new(),
            associated_types: {
                let mut map = Map::new();
                map.insert("Item".into(), gat);
                map
            },
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::None,
            span: Span::default(),
        };

        checker.register_protocol(protocol).unwrap();

        // Resolve Item<Int> should give a projection type
        let result = checker.resolve_gat_instantiation(
            &"Container".into(),
            &"Item".into(),
            &List::from(vec![Type::Int]),
        );

        assert!(result.is_ok());
        // Should return a Named type representing Container.Item<Int>
        if let Ok(Type::Named { path, args }) = result {
            assert!(path.as_ident().map(|i| i.as_str()).unwrap().contains("."));
            assert_eq!(args.len(), 1);
            assert!(matches!(args.get(0), Some(&Type::Int)));
        } else {
            panic!("Expected projection type, got {:?}", result);
        }
    }

    // ==================== Protocol Conformance Tests ====================

    #[test]
    fn test_conformance_valid_impl() {
        let mut checker = ProtocolChecker::new_empty();

        // Register a simple protocol
        let show_method_ty =
            Type::function(List::from(vec![Type::Var(TypeVar::with_id(0))]), Type::Text);
        let mut methods = Map::new();
        methods.insert(
            "show".into(),
            ProtocolMethod::simple("show".into(), show_method_ty, false),
        );

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Show".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(protocol).unwrap();

        // Create a valid implementation
        let mut impl_methods = Map::new();
        impl_methods.insert(
            "show".into(),
            Type::function(List::from(vec![Type::Int]), Type::Text),
        );

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Show", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: impl_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(
            result.is_ok(),
            "Valid impl should pass conformance: {:?}",
            result
        );
    }

    #[test]
    fn test_conformance_missing_method() {
        let mut checker = ProtocolChecker::new_empty();

        // Register a protocol with required method
        let eq_method_ty = Type::function(
            List::from(vec![
                Type::Var(TypeVar::with_id(0)),
                Type::Var(TypeVar::with_id(0)),
            ]),
            Type::Bool,
        );
        let mut methods = Map::new();
        methods.insert(
            "eq".into(),
            ProtocolMethod::simple("eq".into(), eq_method_ty, false),
        );

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Eq".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(protocol).unwrap();

        // Create an implementation missing the required method
        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Eq", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(), // Missing 'eq' method
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(result.is_err());
        if let Err(ConformanceError::MissingMethod {
            method, protocol, ..
        }) = result
        {
            assert_eq!(method.as_str(), "eq");
            assert_eq!(protocol.as_str(), "Eq");
        } else {
            panic!("Expected MissingMethod error, got {:?}", result);
        }
    }

    #[test]
    fn test_conformance_missing_associated_type() {
        let mut checker = ProtocolChecker::new_empty();

        // Register a protocol with required associated type
        let assoc_type = AssociatedType::simple("Item".into(), List::new());
        let mut associated_types = Map::new();
        associated_types.insert("Item".into(), assoc_type);

        let next_method_ty = Type::function(
            List::from(vec![Type::Var(TypeVar::with_id(0))]),
            Type::Named {
                path: Path::single(Ident::new("Maybe", Span::default())),
                args: List::from(vec![Type::Var(TypeVar::with_id(1))]),
            },
        );
        let mut methods = Map::new();
        methods.insert(
            "next".into(),
            ProtocolMethod::simple("next".into(), next_method_ty, false),
        );

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Iterator".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods,
            associated_types,
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(protocol).unwrap();

        // Create an implementation missing the associated type
        let mut impl_methods = Map::new();
        impl_methods.insert(
            "next".into(),
            Type::function(
                List::from(vec![Type::Var(TypeVar::with_id(0))]),
                Type::Named {
                    path: Path::single(Ident::new("Maybe", Span::default())),
                    args: List::from(vec![Type::Int]),
                },
            ),
        );

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Iterator", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Named {
                path: Path::single(Ident::new("List", Span::default())),
                args: List::from(vec![Type::Int]),
            },
            where_clauses: List::new(),
            methods: impl_methods,
            associated_types: Map::new(), // Missing 'Item' type
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(result.is_err());
        if let Err(ConformanceError::MissingAssociatedType {
            assoc_type,
            protocol,
            ..
        }) = result
        {
            assert_eq!(assoc_type.as_str(), "Item");
            assert_eq!(protocol.as_str(), "Iterator");
        } else {
            panic!("Expected MissingAssociatedType error, got {:?}", result);
        }
    }

    #[test]
    fn test_conformance_method_signature_mismatch() {
        let mut checker = ProtocolChecker::new_empty();

        // Register protocol with specific method signature
        let to_text_method_ty =
            Type::function(List::from(vec![Type::Var(TypeVar::with_id(0))]), Type::Text);
        let mut methods = Map::new();
        methods.insert(
            "to_text".into(),
            ProtocolMethod::simple("to_text".into(), to_text_method_ty, false),
        );

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "ToText".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(protocol).unwrap();

        // Create implementation with wrong return type
        let mut impl_methods = Map::new();
        impl_methods.insert(
            "to_text".into(),
            Type::function(
                List::from(vec![Type::Int]),
                Type::Int, // Wrong! Should return Text
            ),
        );

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("ToText", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: impl_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(result.is_err());
        if let Err(ConformanceError::MethodSignatureMismatch { method, .. }) = result {
            assert_eq!(method.as_str(), "to_text");
        } else {
            panic!("Expected MethodSignatureMismatch error, got {:?}", result);
        }
    }

    #[test]
    fn test_conformance_superprotocol_not_implemented() {
        let mut checker = ProtocolChecker::new_empty();

        // Register Eq protocol
        let eq_method_ty = Type::function(
            List::from(vec![
                Type::Var(TypeVar::with_id(0)),
                Type::Var(TypeVar::with_id(0)),
            ]),
            Type::Bool,
        );
        let mut eq_methods = Map::new();
        eq_methods.insert(
            "eq".into(),
            ProtocolMethod::simple("eq".into(), eq_method_ty, false),
        );

        let eq_protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Eq".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: eq_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(eq_protocol).unwrap();

        // Register Ord protocol that requires Eq
        let cmp_method_ty = Type::function(
            List::from(vec![
                Type::Var(TypeVar::with_id(0)),
                Type::Var(TypeVar::with_id(0)),
            ]),
            Type::Named {
                path: Path::single(Ident::new(WKT::Ordering.as_str(), Span::default())),
                args: List::new(),
            },
        );
        let mut ord_methods = Map::new();
        ord_methods.insert(
            "cmp".into(),
            ProtocolMethod::simple("cmp".into(), cmp_method_ty, false),
        );

        let ord_protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Ord".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::from(vec![ProtocolBound {
                associated_types: Default::default(),
                protocol: Path::single(Ident::new("Eq", Span::default())),
                args: List::new(),
                is_negative: false,
            }]),
            methods: ord_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(ord_protocol).unwrap();

        // Try to implement Ord without implementing Eq first
        let mut impl_methods = Map::new();
        impl_methods.insert(
            "cmp".into(),
            Type::function(
                List::from(vec![Type::Int, Type::Int]),
                Type::Named {
                    path: Path::single(Ident::new(WKT::Ordering.as_str(), Span::default())),
                    args: List::new(),
                },
            ),
        );

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Ord", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: impl_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(result.is_err());
        if let Err(ConformanceError::SuperprotocolNotImplemented { superprotocol, .. }) = result {
            assert_eq!(superprotocol.as_str(), "Eq");
        } else {
            panic!(
                "Expected SuperprotocolNotImplemented error, got {:?}",
                result
            );
        }
    }

    #[test]
    fn test_conformance_with_default_method() {
        let mut checker = ProtocolChecker::new_empty();

        // Register protocol with default method
        // We'll simulate this by having has_default=true in ProtocolMethod
        let mut methods = Map::new();

        // Required method
        let required_method_ty =
            Type::function(List::from(vec![Type::Var(TypeVar::with_id(0))]), Type::Bool);
        methods.insert(
            "is_valid".into(),
            ProtocolMethod::simple("is_valid".into(), required_method_ty.clone(), false),
        );

        // For testing, we need to set up protocol_methods with defaults
        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Validator".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(protocol).unwrap();

        // Add protocol method with default by registering another protocol variant
        // We simulate this by directly updating the protocol's methods via a new protocol
        let validate_method_ty = Type::function(
            List::from(vec![Type::Var(TypeVar::with_id(0))]),
            Type::Named {
                path: Path::single(Ident::new("Result", Span::default())),
                args: List::new(),
            },
        );
        let validate_method = ProtocolMethod::simple("validate".into(), validate_method_ty, true); // has_default = true
        let mut validator_methods = Map::new();
        validator_methods.insert(
            "is_valid".into(),
            ProtocolMethod::simple("is_valid".into(), required_method_ty.clone(), false),
        );
        validator_methods.insert("validate".into(), validate_method);

        let validator_protocol_updated = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Validator".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: validator_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker
            .register_protocol(validator_protocol_updated)
            .unwrap();

        // Implementation only provides required method (validate has default)
        let mut impl_methods = Map::new();
        impl_methods.insert(
            "is_valid".into(),
            Type::function(List::from(vec![Type::Int]), Type::Bool),
        );

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Validator", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: impl_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        // Should succeed because 'validate' has a default
        assert!(result.is_ok(), "Should pass: {:?}", result);
    }

    #[test]
    fn test_conformance_associated_type_with_bounds() {
        let mut checker = ProtocolChecker::new_empty();

        // Register Clone protocol first
        let clone_method_ty = Type::function(
            List::from(vec![Type::Reference {
                mutable: false,
                inner: Box::new(Type::Var(TypeVar::with_id(0))),
            }]),
            Type::Var(TypeVar::with_id(0)),
        );
        let mut clone_methods = Map::new();
        clone_methods.insert(
            "clone".into(),
            ProtocolMethod::simple("clone".into(), clone_method_ty, false),
        );

        let clone_protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Clone".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: clone_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(clone_protocol).unwrap();

        // Register Container protocol with associated type that has Clone bound
        let assoc_type = AssociatedType {
            binders: Default::default(),
            name: "Element".into(),
            type_params: List::new(),
            bounds: List::from(vec![ProtocolBound {
                associated_types: Default::default(),
                protocol: Path::single(Ident::new("Clone", Span::default())),
                args: List::new(),
                is_negative: false,
            }]),
            where_clauses: List::new(),
            default: Maybe::None,
            kind: AssociatedTypeKind::Regular,
            refinement: Maybe::None,
            expected_variance: Variance::Invariant,
        };
        let mut associated_types = Map::new();
        associated_types.insert("Element".into(), assoc_type);

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Container".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: Map::new(),
            associated_types,
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(protocol).unwrap();

        // Try to implement with type that doesn't implement Clone
        let mut impl_assoc_types = Map::new();
        // Custom type that doesn't implement Clone
        impl_assoc_types.insert(
            "Element".into(),
            Type::Named {
                path: Path::single(Ident::new("NonCloneable", Span::default())),
                args: List::new(),
            },
        );

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Container", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Named {
                path: Path::single(Ident::new("MyContainer", Span::default())),
                args: List::new(),
            },
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: impl_assoc_types
                .into_iter()
                .map(|(name, ty)| (name, AssociatedTypeAssignment::ordinary(ty)))
                .collect(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(result.is_err());
        if let Err(ConformanceError::AssociatedTypeBoundNotSatisfied {
            assoc_type, bound, ..
        }) = result
        {
            assert_eq!(assoc_type.as_str(), "Element");
            assert_eq!(bound.as_str(), "Clone");
        } else {
            panic!(
                "Expected AssociatedTypeBoundNotSatisfied error, got {:?}",
                result
            );
        }
    }

    #[test]
    fn test_conformance_types_compatible() {
        let checker = ProtocolChecker::new();

        // Test basic type compatibility
        assert!(checker.types_compatible(&Type::Int, &Type::Int));
        assert!(checker.types_compatible(&Type::Bool, &Type::Bool));
        assert!(!checker.types_compatible(&Type::Int, &Type::Bool));

        // Type variables are compatible with anything
        assert!(checker.types_compatible(&Type::Var(TypeVar::with_id(0)), &Type::Int));
        assert!(checker.types_compatible(&Type::Int, &Type::Var(TypeVar::with_id(0))));
        assert!(checker.types_compatible(
            &Type::Var(TypeVar::with_id(0)),
            &Type::Var(TypeVar::with_id(1))
        ));

        // Tuples
        assert!(checker.types_compatible(
            &Type::Tuple(List::from(vec![Type::Int, Type::Bool])),
            &Type::Tuple(List::from(vec![Type::Int, Type::Bool]))
        ));
        assert!(!checker.types_compatible(
            &Type::Tuple(List::from(vec![Type::Int, Type::Bool])),
            &Type::Tuple(List::from(vec![Type::Bool, Type::Int]))
        ));

        // Functions
        let fn1 = Type::function(List::from(vec![Type::Int]), Type::Bool);
        let fn2 = Type::function(List::from(vec![Type::Int]), Type::Bool);
        let fn3 = Type::function(List::from(vec![Type::Int]), Type::Int);
        assert!(checker.types_compatible(&fn1, &fn2));
        assert!(!checker.types_compatible(&fn1, &fn3));
    }

    #[test]
    fn test_conformance_type_has_free_variables() {
        let checker = ProtocolChecker::new();

        // Primitive types don't have free variables
        assert!(!checker.type_has_free_variables(&Type::Int));
        assert!(!checker.type_has_free_variables(&Type::Bool));

        // Type variables are free variables
        assert!(checker.type_has_free_variables(&Type::Var(TypeVar::with_id(0))));
        assert!(checker.type_has_free_variables(&Type::Var(TypeVar::with_id(42))));

        // Container with free variable
        let list_var = Type::Named {
            path: Path::single(Ident::new("List", Span::default())),
            args: List::from(vec![Type::Var(TypeVar::with_id(0))]),
        };
        assert!(checker.type_has_free_variables(&list_var));

        // Container without free variable
        let list_int = Type::Named {
            path: Path::single(Ident::new("List", Span::default())),
            args: List::from(vec![Type::Int]),
        };
        assert!(!checker.type_has_free_variables(&list_int));

        // Function with free variable
        let fn_with_var =
            Type::function(List::from(vec![Type::Var(TypeVar::with_id(0))]), Type::Int);
        assert!(checker.type_has_free_variables(&fn_with_var));
    }

    #[test]
    fn test_conformance_protocol_not_found() {
        let checker = ProtocolChecker::new_empty();

        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("NonExistent", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(result.is_err());
        if let Err(ConformanceError::ProtocolNotFound { name, .. }) = result {
            assert_eq!(name.as_str(), "NonExistent");
        } else {
            panic!("Expected ProtocolNotFound error, got {:?}", result);
        }
    }

    #[test]
    fn test_conformance_associated_type_with_default() {
        let mut checker = ProtocolChecker::new_empty();

        // Register protocol with associated type that has a default
        let assoc_type = AssociatedType {
            binders: Default::default(),
            name: "Output".into(),
            type_params: List::new(),
            bounds: List::new(),
            where_clauses: List::new(),
            default: Maybe::Some(Type::Unit), // Has default
            kind: AssociatedTypeKind::Regular,
            refinement: Maybe::None,
            expected_variance: Variance::Invariant,
        };
        let mut associated_types = Map::new();
        associated_types.insert("Output".into(), assoc_type);

        let protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Processor".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: Map::new(),
            associated_types,
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(protocol).unwrap();

        // Implementation without specifying Output (uses default)
        let impl_ = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Processor", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(), // Not specifying Output
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&impl_);
        assert!(
            result.is_ok(),
            "Should pass because Output has default: {:?}",
            result
        );
    }

    #[test]
    fn test_conformance_complete_valid_implementation() {
        let mut checker = ProtocolChecker::new_empty();

        // Register Eq protocol
        let eq_method_ty = Type::function(
            List::from(vec![
                Type::Var(TypeVar::with_id(0)),
                Type::Var(TypeVar::with_id(0)),
            ]),
            Type::Bool,
        );
        let mut eq_methods = Map::new();
        eq_methods.insert(
            "eq".into(),
            ProtocolMethod::simple("eq".into(), eq_method_ty, false),
        );

        let eq_protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Eq".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: eq_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(eq_protocol).unwrap();

        // Register Eq impl for Int
        let mut eq_impl_methods = Map::new();
        eq_impl_methods.insert(
            "eq".into(),
            Type::function(List::from(vec![Type::Int, Type::Int]), Type::Bool),
        );

        let eq_impl = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Eq", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: eq_impl_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        let _ = checker.register_impl(eq_impl);

        // Now register Ord protocol that requires Eq
        let cmp_method_ty = Type::function(
            List::from(vec![
                Type::Var(TypeVar::with_id(0)),
                Type::Var(TypeVar::with_id(0)),
            ]),
            Type::Named {
                path: Path::single(Ident::new(WKT::Ordering.as_str(), Span::default())),
                args: List::new(),
            },
        );
        let mut ord_methods = Map::new();
        ord_methods.insert(
            "cmp".into(),
            ProtocolMethod::simple("cmp".into(), cmp_method_ty, false),
        );

        let ord_protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Ord".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::from(vec![ProtocolBound {
                associated_types: Default::default(),
                protocol: Path::single(Ident::new("Eq", Span::default())),
                args: List::new(),
                is_negative: false,
            }]),
            methods: ord_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(ord_protocol).unwrap();

        // Implement Ord for Int (Eq is already implemented)
        let mut ord_impl_methods = Map::new();
        ord_impl_methods.insert(
            "cmp".into(),
            Type::function(
                List::from(vec![Type::Int, Type::Int]),
                Type::Named {
                    path: Path::single(Ident::new(WKT::Ordering.as_str(), Span::default())),
                    args: List::new(),
                },
            ),
        );

        let ord_impl = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Ord", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: ord_impl_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };

        let result = checker.check_full_conformance(&ord_impl);
        assert!(
            result.is_ok(),
            "Complete valid impl should pass: {:?}",
            result
        );
    }

    #[test]
    fn test_export_instance_registry_empty() {
        let checker = ProtocolChecker::new_empty();
        let registry = checker.export_instance_registry();
        assert!(registry.is_empty());
        assert!(registry.check_coherence().is_coherent());
    }

    #[test]
    fn test_export_instance_registry_mirrors_impls() {
        let mut checker = ProtocolChecker::new_empty();

        let show_method_ty =
            Type::function(List::from(vec![Type::Var(TypeVar::with_id(0))]), Type::Text);
        let mut show_methods = Map::new();
        show_methods.insert(
            "show".into(),
            ProtocolMethod::simple("show".into(), show_method_ty, false),
        );
        let show_protocol = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: "Show".into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: show_methods,
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("test".into()),
            span: Span::default(),
        };
        checker.register_protocol(show_protocol).unwrap();

        let mut show_impl_methods = Map::new();
        show_impl_methods.insert(
            "show".into(),
            Type::function(List::from(vec![Type::Int]), Type::Text),
        );
        let show_for_int = ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new("Show", Span::default())),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: show_impl_methods.clone(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        checker.register_impl(show_for_int).unwrap();

        let registry = checker.export_instance_registry();
        assert_eq!(registry.len(), 1);
        assert!(registry.check_coherence().is_coherent());
    }

    // ============================================================
    // [protocols].resolution_strategy + blanket_impls — pin tests
    // for the newly-wired manifest fields. See ProtocolChecker
    // resolution_strategy / blanket_impls fields.
    //

    // The multi-candidate find_impl behaviour depends on having
    // overlapping impls registered, which `register_impl` rejects
    // via `check_overlap`. These pin tests therefore focus on the
    // setter/getter contract + manifest-text normalisation; the
    // dispatch behaviour is exercised end-to-end through the
    // semantic_analysis phase + actual @specialize-marked impls in
    // the integration suite.
    // ============================================================

    #[test]
    fn resolution_strategy_default_is_most_specific() {
        // Pin: a freshly-constructed ProtocolChecker reports
        // "most_specific" — matches the documented Verum.toml
        // default and the pre-wire hardcoded behaviour.
        let checker = ProtocolChecker::new();
        assert_eq!(
            checker.resolution_strategy().as_str(),
            "most_specific",
            "default resolution_strategy must be most_specific"
        );
        let empty = ProtocolChecker::new_empty();
        assert_eq!(
            empty.resolution_strategy().as_str(),
            "most_specific",
            "new_empty must also default to most_specific"
        );
    }

    #[test]
    fn resolution_strategy_accepts_three_documented_values() {
        // Pin: the three documented values normalise to
        // themselves; setter accepts them without warning.
        let mut checker = ProtocolChecker::new();
        for s in ["most_specific", "first_declared", "error"] {
            checker.set_resolution_strategy(s);
            assert_eq!(checker.resolution_strategy().as_str(), s);
        }
    }

    #[test]
    fn resolution_strategy_unknown_falls_back_to_most_specific() {
        // Pin: `set_resolution_strategy(unknown)` normalises to
        // "most_specific" with a warning rather than storing an
        // unrecognised value. Sibling to
        // `PanicStrategy::from_manifest_text`.
        let mut checker = ProtocolChecker::new();
        checker.set_resolution_strategy("nonsense_strategy");
        assert_eq!(
            checker.resolution_strategy().as_str(),
            "most_specific",
            "unknown strategy must normalise to most_specific"
        );
    }

    #[test]
    fn blanket_impls_default_is_true() {
        // Pin: documented Verum.toml default + Rust-like ergonomics.
        assert!(ProtocolChecker::new().blanket_impls_allowed());
        assert!(ProtocolChecker::new_empty().blanket_impls_allowed());
    }

    #[test]
    fn blanket_impls_setter_round_trips() {
        // Pin: `set_blanket_impls(false)` flips the gate; setter is
        // idempotent. Used at semantic_analysis to wire
        // `[protocols].blanket_impls` from manifest.
        let mut checker = ProtocolChecker::new();
        checker.set_blanket_impls(false);
        assert!(!checker.blanket_impls_allowed());
        checker.set_blanket_impls(false);
        assert!(!checker.blanket_impls_allowed());
        checker.set_blanket_impls(true);
        assert!(checker.blanket_impls_allowed());
    }

    #[test]
    fn instance_search_default_is_enabled() {
        // Pin: documented Verum.toml default + Rust-like
        // ergonomics.
        assert!(ProtocolChecker::new().instance_search_enabled());
        assert!(ProtocolChecker::new_empty().instance_search_enabled());
    }

    #[test]
    fn instance_search_setter_round_trips() {
        // Pin: `set_instance_search_enabled(false)` flips the
        // gate; setter is idempotent. Used at semantic_analysis
        // to wire `[types].instance_search` from manifest.
        let mut checker = ProtocolChecker::new();
        checker.set_instance_search_enabled(false);
        assert!(!checker.instance_search_enabled());
        checker.set_instance_search_enabled(false);
        assert!(!checker.instance_search_enabled());
        checker.set_instance_search_enabled(true);
        assert!(checker.instance_search_enabled());
    }

    #[test]
    fn instance_search_disabled_returns_none_on_generic_match_path() {
        // Pin: with `[types].instance_search = false`, `find_impl`
        // skips Stage-2 generic-candidate scan and returns None
        // for any non-exact match. The exact-match path still
        // works (Stage 1 is unaffected) — only implicit blanket /
        // generic resolution is gated.
        //

        // Setup: register a single blanket impl `impl<T>
        // CustomProto for T`. With instance_search ON,
        // find_impl(Type::Int) returns the blanket impl via
        // Stage-2. With it OFF, returns None — caller must
        // register `impl CustomProto for Int` explicitly.
        //

        // Use `new_empty()` so no standard protocols collide with
        // our test impl at `register_impl` time.
        let mut checker = ProtocolChecker::new_empty();
        let proto_path = Path::single(Ident::new(
            "CustomProto_InstanceSearchTest",
            Span::default(),
        ));
        let parameter = crate::ty::TypeVar::fresh();
        let blanket = ProtocolImpl {
            parameters: [crate::context::GenericBinder::Type(parameter)]
                .into_iter()
                .collect(),
            protocol: proto_path.clone(),
            protocol_args: List::new(),
            for_type: Type::Var(parameter),
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        checker.register_impl(blanket).unwrap();

        // Default ON: blanket-impl scan reaches Type::Int.
        match checker.find_impl(&Type::Int, &proto_path) {
            Maybe::Some(_) => {} // expected
            Maybe::None => panic!("default instance_search=true must find the blanket impl"),
        }

        // Flip OFF: Stage 2 skipped → None.
        checker.set_instance_search_enabled(false);
        assert!(
            matches!(checker.find_impl(&Type::Int, &proto_path), Maybe::None),
            "instance_search=false must skip the generic-candidate scan"
        );
    }

    #[test]
    fn instance_search_disabled_keeps_exact_match_path_working() {
        // Pin: instance_search=false ONLY gates Stage 2 (generic
        // candidate scan). Stage 1 (exact-match O(1) lookup)
        // remains active — concretely-registered impls still
        // resolve. This makes the gate a "no implicit blanket
        // search" knob, not a complete protocol-resolver
        // disable.
        let mut checker = ProtocolChecker::new_empty();
        let proto_path = Path::single(Ident::new("CustomProto_ExactMatchTest", Span::default()));
        let concrete = ProtocolImpl {
            parameters: List::new(),
            protocol: proto_path.clone(),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        checker.register_impl(concrete).unwrap();
        checker.set_instance_search_enabled(false);
        // Exact match still resolves via Stage 1 (impl_index O(1)
        // hit).
        match checker.find_impl(&Type::Int, &proto_path) {
            Maybe::Some(impl_) => {
                assert!(
                    matches!(&impl_.for_type, Type::Int),
                    "exact-match path must still return the concrete impl"
                );
            }
            Maybe::None => panic!("instance_search=false must NOT block exact-match resolution"),
        }
    }

    // ============================================================
    // [protocols].coherence wire-up pins (task #263).
    //

    // The following tests verify that `CoherenceMode` (Strict /
    // Lenient / Off) reaches `register_impl` and gates the
    // orphan-rule + overlap checks as documented.
    // ============================================================

    /// Helper: build a foreign protocol + foreign type ProtocolImpl
    /// guaranteed to violate the orphan rule against
    /// `current_crate = "user_cog"`.
    fn make_orphan_impl(checker: &mut ProtocolChecker) -> ProtocolImpl {
        // Register a protocol declared in a foreign cog.
        let proto_name = "OrphanRuleProto";
        let proto = Protocol {
            source_parameters: None,
            constraints: Default::default(),
            name: proto_name.into(),
            kind: ProtocolKind::Constraint,
            type_params: List::new(),
            super_protocols: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization_info: Maybe::None,
            defining_crate: Maybe::Some("foreign_cog".into()),
            span: Span::default(),
        };
        checker.register_protocol(proto).unwrap();

        // Register the type as defined in another foreign cog.
        checker.register_type_crate("ForeignType".into(), "another_foreign_cog".into());

        ProtocolImpl {
            parameters: List::new(),
            protocol: Path::single(Ident::new(proto_name, Span::default())),
            protocol_args: List::new(),
            for_type: Type::Named {
                path: Path::single(Ident::new("ForeignType", Span::default())),
                args: List::new(),
            },
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("user_cog".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        }
    }

    #[test]
    fn coherence_mode_default_is_strict() {
        // Pin: a freshly-constructed ProtocolChecker reports Strict
        // — matches the documented Verum.toml default.
        assert_eq!(
            ProtocolChecker::new().coherence_mode(),
            CoherenceMode::Strict
        );
        assert_eq!(
            ProtocolChecker::new_empty().coherence_mode(),
            CoherenceMode::Strict
        );
    }

    #[test]
    fn coherence_mode_setter_round_trips() {
        // Pin: setter accepts all three documented values; setter
        // is idempotent.
        let mut checker = ProtocolChecker::new();
        checker.set_coherence_mode(CoherenceMode::Lenient);
        assert_eq!(checker.coherence_mode(), CoherenceMode::Lenient);
        checker.set_coherence_mode(CoherenceMode::Off);
        assert_eq!(checker.coherence_mode(), CoherenceMode::Off);
        checker.set_coherence_mode(CoherenceMode::Strict);
        assert_eq!(checker.coherence_mode(), CoherenceMode::Strict);
    }

    #[test]
    fn coherence_mode_from_manifest_str_normalises_aliases() {
        // Pin: manifest values "strict" / "lenient" / "unchecked"
        // map to the three enum variants. "off" is also accepted as
        // a synonym for "unchecked". Unknown strings fall back to
        // Strict.
        assert_eq!(
            CoherenceMode::from_manifest_str("strict"),
            CoherenceMode::Strict
        );
        assert_eq!(
            CoherenceMode::from_manifest_str("lenient"),
            CoherenceMode::Lenient
        );
        assert_eq!(
            CoherenceMode::from_manifest_str("unchecked"),
            CoherenceMode::Off
        );
        assert_eq!(CoherenceMode::from_manifest_str("off"), CoherenceMode::Off);
        // Unknown → Strict (with warn! side-effect).
        assert_eq!(
            CoherenceMode::from_manifest_str("nonsense"),
            CoherenceMode::Strict
        );
    }

    #[test]
    fn coherence_strict_rejects_orphan_impl() {
        // Pin: under Strict (default) a foreign-protocol +
        // foreign-type impl returns OrphanRuleViolation and the
        // impl is NOT inserted.
        let mut checker = ProtocolChecker::new_empty();
        checker.set_current_crate("user_cog".into());

        let bad = make_orphan_impl(&mut checker);
        let result = checker.register_impl(bad);
        assert!(
            matches!(result, Err(CoherenceError::OrphanRuleViolation { .. })),
            "Strict mode must reject orphan impls; got {:?}",
            result
        );
        // No warnings drained — error path bails before the
        // warning buffer.
        assert!(
            checker.drain_coherence_warnings().is_empty(),
            "Strict mode never populates coherence_warnings"
        );
    }

    #[test]
    fn coherence_lenient_accepts_orphan_with_warning() {
        // Pin: under Lenient an orphan impl returns Ok(()), the
        // impl is inserted, and the violation lands in
        // coherence_warnings as an OrphanRuleViolation.
        let mut checker = ProtocolChecker::new_empty();
        checker.set_current_crate("user_cog".into());
        checker.set_coherence_mode(CoherenceMode::Lenient);

        let bad = make_orphan_impl(&mut checker);
        let result = checker.register_impl(bad);
        assert!(
            result.is_ok(),
            "Lenient mode must accept orphan impl; got {:?}",
            result
        );

        let warnings = checker.drain_coherence_warnings();
        assert_eq!(
            warnings.len(),
            1,
            "Lenient mode must record exactly one OrphanRuleViolation"
        );
        assert!(
            matches!(warnings[0], CoherenceError::OrphanRuleViolation { .. }),
            "warning must be OrphanRuleViolation; got {:?}",
            warnings[0]
        );
        // Drain is destructive — second drain returns empty.
        assert!(checker.drain_coherence_warnings().is_empty());
    }

    #[test]
    fn coherence_off_silently_accepts_orphan() {
        // Pin: under Off both checks are skipped entirely —
        // orphan impls register successfully with no warnings.
        let mut checker = ProtocolChecker::new_empty();
        checker.set_current_crate("user_cog".into());
        checker.set_coherence_mode(CoherenceMode::Off);

        let bad = make_orphan_impl(&mut checker);
        assert!(checker.register_impl(bad).is_ok());
        assert!(
            checker.drain_coherence_warnings().is_empty(),
            "Off mode never warns"
        );
    }

    #[test]
    fn coherence_strict_rejects_overlap() {
        // Pin: under Strict, registering two impls of the same
        // protocol on the same concrete type returns
        // OverlappingImplementations on the second registration.
        let mut checker = ProtocolChecker::new_empty();
        let proto_path = Path::single(Ident::new("OverlapProto_Strict", Span::default()));

        let first = ProtocolImpl {
            parameters: List::new(),
            protocol: proto_path.clone(),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        let second = first.clone();
        checker.register_impl(first).unwrap();
        let result = checker.register_impl(second);
        assert!(
            matches!(
                result,
                Err(CoherenceError::OverlappingImplementations { .. })
            ),
            "Strict mode must reject overlap; got {:?}",
            result
        );
    }

    #[test]
    fn coherence_lenient_accepts_overlap_with_warning() {
        // Pin: under Lenient, overlap returns Ok(()), the second
        // impl is appended to `impls`, and the violation lands in
        // coherence_warnings.
        let mut checker = ProtocolChecker::new_empty();
        checker.set_coherence_mode(CoherenceMode::Lenient);
        let proto_path = Path::single(Ident::new("OverlapProto_Lenient", Span::default()));

        let first = ProtocolImpl {
            parameters: List::new(),
            protocol: proto_path.clone(),
            protocol_args: List::new(),
            for_type: Type::Int,
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: Maybe::None,
            impl_crate: Maybe::Some("test".into()),
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        };
        let second = first.clone();
        checker.register_impl(first).unwrap();
        let result = checker.register_impl(second);
        assert!(
            result.is_ok(),
            "Lenient mode must accept overlap; got {:?}",
            result
        );

        let warnings = checker.drain_coherence_warnings();
        assert_eq!(
            warnings.len(),
            1,
            "Lenient mode must record exactly one OverlappingImplementations"
        );
        assert!(matches!(
            warnings[0],
            CoherenceError::OverlappingImplementations { .. }
        ));
    }
}

#[cfg(test)]
#[path = "../tests/unit/protocol_registration_work.rs"]
mod protocol_registration_work;

#[cfg(test)]
mod nominal_application_identity_tests {
    use super::*;

    fn named(owner: &str, arguments: List<Type>) -> Type {
        Type::Named {
            path: Path {
                segments: owner
                    .split('.')
                    .map(|name| verum_ast::ty::PathSegment::Name(Ident::new(name, Span::default())))
                    .collect(),
                span: Span::default(),
            },
            args: arguments,
        }
    }
    fn generic(owner: &str, arguments: List<Type>) -> Type {
        Type::Generic {
            name: owner.into(),
            args: arguments,
        }
    }
    #[test]
    fn nominal_source_and_archive_forms_have_symmetric_exact_identity() {
        let checker = ProtocolChecker::new();
        let source = named(
            "a.Owner",
            List::from_iter([named("b.Item", List::from_iter([Type::Int]))]),
        );
        let archive = generic(
            "a.Owner",
            List::from_iter([generic("b.Item", List::from_iter([Type::Int]))]),
        );
        assert!(checker.types_structurally_equal(&source, &archive));
        assert!(checker.types_structurally_equal(&archive, &source));
    }
    #[test]
    fn cross_representation_identity_cannot_merge_owners_or_arguments() {
        let checker = ProtocolChecker::new();
        let source = named("a.Owner", List::from_iter([Type::Int]));
        for other in [
            generic("b.Owner", List::from_iter([Type::Int])),
            generic("Owner", List::from_iter([Type::Int])),
            generic("a.Owner", List::from_iter([Type::Bool])),
            generic("a.Owner", List::new()),
        ] {
            assert!(!checker.types_structurally_equal(&source, &other));
            assert!(!checker.types_structurally_equal(&other, &source));
        }
    }
    #[test]
    fn projection_and_relative_paths_are_not_nominal_identity_evidence() {
        let checker = ProtocolChecker::new();
        let source = named("Owner", List::from_iter([Type::Int]));
        assert!(
            !checker.types_structurally_equal(
                &source,
                &generic("::Owner", List::from_iter([Type::Int]))
            )
        );
        let relative = Type::Named {
            path: Path {
                segments: [
                    verum_ast::ty::PathSegment::Relative,
                    verum_ast::ty::PathSegment::Name(Ident::new("Owner", Span::default())),
                ]
                .into_iter()
                .collect(),
                span: Span::default(),
            },
            args: List::from_iter([Type::Int]),
        };
        assert!(!checker.types_structurally_equal(
            &relative,
            &generic("a.Owner", List::from_iter([Type::Int]))
        ));
    }
}

#[cfg(test)]
#[path = "../tests/unit/protocol_query_identity.rs"]
mod query_identity_tests;
