//! Type context and environment for type checking.
//!
//! This module provides the typing context that tracks:
//! - Variable bindings and their types
//! - Type schemes for let-polymorphism
//! - Protocol implementations
//! - Context permissions (for Level 2 dynamic contexts)
//! - Type parameters with bounds: generic constraints (T: Protocol) tracked and verified at instantiation
//! - Module tracking for qualified type resolution (Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — )

use crate::cow_collections::{CowIndexMap, CowMap, CowSet};
use crate::protocol::ProtocolBound;
use crate::ty::{Substitution, Type, TypeVar, UniverseLevel, ValueId, ValueTerm};
pub use crate::variance::Variance;
use indexmap::IndexMap;
use verum_ast::span::Span;
use verum_common::well_known_types::WellKnownType as WKT;
use verum_common::{List, Map, Maybe, Set, Shared, Text};

// Module system integration
// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports
pub use verum_modules::ModuleId;

/// A declaration-owned explicit slot. Type and value arguments never share an inference variable.
#[derive(Debug, Clone, PartialEq)]
pub enum GenericBinder {
    Type(TypeVar),
    Value(Type),
    /// A source-owned level, instantiated in the same map as universe-bearing types.
    Universe(UniverseLevel),
    /// Explicit lifetime argument with no executable witness slot.
    ErasedLifetime,
}

impl GenericBinder {
    /// Convert a value already bound by a declaration's lexical parameter frame.
    pub(crate) fn declared(parameter: &Type) -> Result<Self, Text> {
        match parameter {
            Type::Var(variable) => Ok(Self::Type(*variable)),
            Type::Meta {
                value: ValueTerm::Parameter(_),
                ..
            } => Ok(Self::Value(parameter.clone())),
            _ => Err("implementation parameter lacks a declaration-owned identity".into()),
        }
    }

    pub(crate) fn declaration_type(&self) -> Result<Type, Text> {
        match self {
            GenericBinder::Type(variable) => Ok(Type::Var(*variable)),
            GenericBinder::Value(value @ Type::Meta { value: ValueTerm::Parameter(_), .. }) => Ok(value.clone()),
            _ => Err("declaration requires an owned type or value binder".into()),
        }
    }

    /// Check the declared role and domain before publishing a simultaneous binding.
    pub(crate) fn bind_argument(
        &self,
        argument: &Type,
        scope: &mut Substitution,
    ) -> Result<(), Text> {
        self.bind_argument_normalized(argument, scope, Type::clone)
    }

    pub(crate) fn bind_argument_normalized(
        &self,
        argument: &Type,
        scope: &mut Substitution,
        normalize: impl FnMut(&Type) -> Type,
    ) -> Result<(), Text> {
        match self {
            GenericBinder::Type(variable) => {
                if matches!(argument, Type::Meta { .. } | Type::TypeConstructor { .. } | Type::Lifetime { .. }) {
                    return Err("a type parameter requires an ordinary type argument".into());
                }
                scope.insert(*variable, argument.clone());
            }
            GenericBinder::Value(parameter @ Type::Meta { value: ValueTerm::Parameter(id), .. }) => {
                let parameter = parameter.try_apply_subst(scope)?;
                if !crate::value_parameter_domain::argument_satisfies_domain(&parameter, argument, normalize) {
                    return Err("value argument does not establish its declared sort and domain".into());
                }
                scope.value_bindings.insert(*id, argument.clone());
            }
            _ => return Err("declaration requires an owned type or value binder".into()),
        }
        Ok(())
    }
}

/// Freshen a declaration-owned mixed telescope once. Names remain diagnostic;
/// only the identities explicitly listed here are quantified.
pub(crate) fn instantiate_binders(
    parameters: &[GenericBinder],
    universe_parameters: &[u32],
) -> Result<Substitution, Text> {
    let mut substitution = Substitution::new();
    substitution.universes =
        crate::universe_inference::UniverseInference::instantiate(universe_parameters)?;
    for parameter in parameters {
        match parameter {
            GenericBinder::Universe(_) => {
                return Err("universe binders require their separate declaration-owned level roster".into());
            }
            GenericBinder::ErasedLifetime => {
                return Err("erased lifetime is not a quantified type or value binder".into());
            }
            GenericBinder::Type(variable) => {
                if substitution
                    .insert(*variable, Type::Var(TypeVar::fresh()))
                    .is_some()
                {
                    return Err("duplicate quantified type variable".into());
                }
            }
            GenericBinder::Value(Type::Meta {
                name,
                ty,
                refinement,
                value: ValueTerm::Parameter(id),
            }) => {
                let fresh = Type::Meta {
                    name: name.clone(),
                    ty: ty.clone(),
                    refinement: refinement.clone(),
                    value: ValueTerm::Inference(ValueId::fresh()),
                };
                if substitution.value_bindings.insert(*id, fresh).is_some() {
                    return Err("duplicate quantified value parameter".into());
                }
            }
            GenericBinder::Value(_) => {
                return Err(
                    "a quantified value parameter must have a rigid declaration identity".into(),
                );
            }
        }
    }
    substitution.value_bindings = substitution
        .value_bindings
        .iter()
        .map(|(id, value)| {
            value
                .try_apply_subst(&substitution)
                .map(|value| (*id, value))
        })
        .collect::<Result<IndexMap<_, _>, _>>()?;
    Ok(substitution)
}

/// Declaration policy travels with a value scheme through imports and aliases.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ValueDeclaration {
    pub name: Text,
    pub owner: Text,
    pub visibility: verum_ast::Visibility,
    pub constructor: Option<ConstructorIdentity>,
}

/// A nominal constructor is named by its own declaration. A case also
/// carries the enclosing sum's key for its payload visibility check.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum ConstructorIdentity {
    Nominal,
    Case(Text),
}

/// Well-formedness required by one exact nominal declaration application.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct NominalApplication {
    pub owner: Text,
    pub arguments: List<Type>,
}

/// A flat, source-owned body derivation. Every value edge selects an earlier
/// node; input writes remain separate from the returned value dependencies.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ReturnedValue {
    pub nodes: List<ReturnedValueNode>,
    pub result: usize,
    pub locals: List<usize>,
    /// Writes are separate from result dependencies. Each target names a
    /// declared input and a direct field path, validated against call types.
    pub writes: List<InputFieldWrite>,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct InputFieldWrite {
    pub place: Span,
    pub input: usize,
    pub fields: List<Text>,
    pub value: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BorrowedVariantCase {
    pub name: Text,
    pub arity: usize,
    /// Position of the borrowed binder returned by this arm. A terminal arm
    /// has no result and has separately proved its operation and operands.
    pub returned_field: Option<usize>,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum ReturnedValueNode {
    Parameter(usize),
    Receiver,
    Literal(Type),
    /// The defining file must select this module function when the result is checked.
    ModuleCallable {
        owner: Text,
        name: Text,
        declaration: Span,
    },
    /// Forming a closure retains its captures. Its call has its own signature.
    Closure {
        arity: usize,
        captures: List<usize>,
        body: Shared<ReturnedValue>,
    },
    Field { source: usize, name: Text },
    TupleIndex { source: usize, index: usize },
    Tuple(List<usize>),
    Record { owner: Text, case: Option<Text>, fields: List<(Text, usize)> },
    Variant { owner: Text, name: Text, fields: List<usize> },
    /// A direct, typed borrow of inline fields of a borrowed input.
    BorrowedField { input: usize, fields: List<Text>, mutable: bool },
    BorrowedVariant {
        input: usize,
        fields: List<Text>,
        mutable: bool,
        owner: Text,
        cases: List<BorrowedVariantCase>,
        terminal_wildcard: bool,
    },
    Compound { op: verum_ast::BinOp, left: usize, right: usize },
    ScalarBinary { op: verum_ast::BinOp, left: usize, right: usize },
    ScalarRead(usize),
    BooleanNot(usize),
    Condition(usize),
    Choice { condition: usize, arms: [usize; 2] },
    Index { source: usize, index: usize },
    /// Value transferred from an owning collection field through its registered raw read.
    StoredElement {
        input: usize,
        fields: List<Text>,
        index: usize,
        carrier: verum_common::well_known_types::WellKnownType,
        take: bool,
    },
    /// A reborrow of an element or range in pre-existing borrowed storage.
    BorrowedIndex { source: usize, bounds: List<usize>, range: bool, mutable: bool },
    SelectedCall { span: Span, receiver: Option<usize>, arguments: List<usize> },
    RetainedCopy { handle: usize, counter: usize, access: List<CounterAccess>, address: CounterAddress },
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum CounterAddress {
    Argument,
    MutableBorrow,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum CounterAccess {
    Field(Text),
    Dereference,
}

impl ReturnedValue {
    pub(crate) fn forwards_receiver(&self) -> bool {
        self.writes.is_empty() && matches!(self.nodes.get(self.result), Some(ReturnedValueNode::Receiver))
    }

    pub(crate) fn forwarded_parameter(&self) -> Option<usize> {
        // The shorthand is not a substitute for validating a write footprint.
        if !self.writes.is_empty() { return None; }
        match self.nodes.get(self.result)? {
            ReturnedValueNode::Parameter(index) => Some(*index),
            _ => None,
        }
    }
}

/// A type scheme represents a polymorphic type: ∀α β. T
///
/// This enables let-polymorphism where bound variables can
/// be instantiated differently at each use site.
///
/// Implicit arguments: compiler-inferred function arguments resolved by unification or type class search — Implicit arguments
#[derive(Debug, Clone, PartialEq)]
pub struct TypeScheme {
    /// Source identity is retained independently of fresh generic variables.
    pub(crate) callable_source: Option<(Text, Shared<verum_ast::FunctionDecl>)>,
    /// Older descriptors can carry the unsafe obligation without a source header.
    pub(crate) unsafe_descriptor_name: Option<Text>,
    /// A directly declared receiver method takes precedence over protocol entries in the dispatch cache.
    pub(crate) declared_inherent: bool,
    /// Replayed only for an exact, implemented inherent factory with no inputs.
    pub(crate) defined_nullary_factory: bool,
    /// Candidate only. A signature without its selected body proves no transfer.
    pub(crate) archived_constructor: Option<Text>,
    /// True only for `ItemKind::Axiom` logical proof declarations (zero runtime destructor).
    pub(crate) is_logical_axiom: bool,
    /// The lexical protocol implementation that supplied this callable. Its
    /// declaring module is retained by `callable_source`.
    pub(crate) protocol_implementation: Option<Span>,
    /// Explicit argument slots guaranteed by the selected protocol declaration.
    pub(crate) inherited_scoped_inputs: Option<Shared<verum_ast::source_signature::ScopedBorrowOperands>>,
    /// Writes through the declared mutable receiver, in this callable's own body.
    pub(crate) receiver_writes: List<(Span, OverwriteProjection)>,
    /// Conditional overwrites of named arguments forwarded by this source function.
    pub(crate) forwarded_overwrites: List<ReferentOverwrite>,
    pub(crate) value_declaration: Option<Shared<ValueDeclaration>>,
    /// Universally quantified type variables
    pub vars: List<TypeVar>,
    /// Rigid value parameters, including their exact scalar sorts and domains.
    pub value_parameters: List<Type>,
    /// Rigid declaration levels quantified by this scheme.
    pub(crate) universe_params: List<u32>,
    /// The body type
    pub ty: Type,
    /// Type variables that are implicit (inferred from context).
    /// Implicit parameters use `{...}` syntax: `fn id<{T}>(x: T) -> T`
    pub implicit_vars: Set<TypeVar>,
    /// Direct type bounds for type variables (e.g., F: fn() -> T).
    /// Maps type variables to their type bounds (function types, etc.).
    /// Unlike protocol bounds which use paths, these store actual Type values.
    /// Generic bounds tracking: type parameters carry protocol constraints (e.g., T: Ord) that are checked at instantiation sites
    pub var_type_bounds: Map<TypeVar, List<Type>>,
    /// Protocol bounds for type variables (e.g., T: Eq + Ord).
    /// Maps original type variables to their protocol constraints.
    /// These are checked at instantiation sites when the function is called.
    pub var_protocol_bounds: Map<TypeVar, List<ProtocolBound>>,
    /// Conditional obligations on arbitrary declared subjects, including Self.Item.
    pub where_clauses: List<crate::protocol::WhereClause>,
    /// Exact declaration equations, separate from directional callable bounds.
    pub type_equalities: List<TypeEquality>,
    pub(crate) receiver_results: List<ReceiverResultRequirement>,
    pub(crate) callable_results: List<CallableResultRequirement>,
    /// The selected inherent static declaration returns a call on its own by-value inputs.
    pub(crate) static_result_forwarder: bool,
    /// Constructor applications retain the selected nominal and its argument
    /// telescope; bounds are discharged after the caller has inferred arguments.
    pub(crate) nominal_applications: List<NominalApplication>,
    /// Number of leading type variables that come from the implement block.
    /// Used for instance methods to distinguish impl-level vars (bound from
    /// receiver type args) from method-level vars (inferred from arguments).
    /// A zero count means no leading variable is bound positionally from
    /// receiver arguments. Static source methods retain their exact pattern below.
    pub impl_var_count: usize,
    /// Permission of the implicit receiver stripped from the callable arguments.
    /// Legacy descriptors without this information cannot establish a shared borrow.
    pub(crate) receiver_kind: Option<crate::core_metadata::ReceiverKind>,
    /// Structural body derivation owned by this callable's exact source.
    pub(crate) returned_value: Option<Shared<ReturnedValue>>,
    /// An immutable local callable identified by its checked body returns a
    /// shared reference stored in its capture, independently of its arguments.
    pub(crate) returns_shared_capture: bool,
    /// Exact closure literal that initializes this immutable local. Its checked
    /// environment remains in the current source pass, outside the function type.
    pub(crate) local_closure_site: Option<Span>,
    /// A callable at one of these field paths may return a loan of its own
    /// captured receiver. A path also bounds any uninspected descendants.
    pub(crate) lending_callable_fields: List<List<Text>>,
    /// Immutable callable fields proven to return independently of their own storage.
    pub(crate) independent_callable_fields: List<List<Text>>,
    /// Ordinary shared arguments whose existing contents bound this immutable
    /// callable's return value even after their own storage is retired.
    pub(crate) payload_only_callback_inputs: List<u16>,
    /// The actual immutable move closure captures only shared references to
    /// values whose storage cannot hold an incoming loan.
    pub(crate) readonly_callback_captures: bool,
    /// Installed only by the language registrar for a direct terminating
    /// operation. A source function returning Never has its own write footprint.
    pub(crate) builtin_trap_arity: Option<usize>,
    /// This binding executes the assertion instruction, including its Unit result.
    pub(crate) builtin_assertion: bool,
    /// The two-operand assertion still needs a proof for the selected equality.
    pub(crate) builtin_comparison_assertion: bool,
    /// A language operation which observes a value and returns unit. This
    /// records its identity, not a proof about evaluation of the operand.
    pub(crate) builtin_value_observer: bool,
    /// Only the registered drop operation consumes its input without storing it.
    /// A source function with the same name or signature has no such proof.
    pub(crate) builtin_drop: bool,
    /// Declared implementation receiver using this scheme's type variables.
    /// This preserves reordered, nested and fixed receiver arguments without
    /// inferring the implementation relationship from a method's return type.
    /// None means an ordinary function or metadata without this source fact.
    pub impl_self_type: Option<Type>,
    /// Method-owned explicit argument slots in declaration order. The stored
    /// TypeVars belong to this scheme, not to the receiver's parameter list.
    /// None means legacy metadata; an empty list is a known nongeneric method.
    pub explicit_method_vars: Option<List<Option<GenericBinder>>>,
}

/// A selected declaration can replace a live value only when its instantiated
/// storage type permits the previous value to be discarded.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ReferentOverwrite {
    pub place: Span,
    pub owner: Type,
    pub projection: OverwriteProjection,
    /// Selected source introducing this obligation, plus the immediate callee
    /// if the obligation is forwarded by a direct wrapper.
    pub source: Option<(Text, Shared<verum_ast::FunctionDecl>)>,
    pub forwarded: Option<(Text, Shared<verum_ast::FunctionDecl>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum OverwriteProjection {
    Fields(List<Text>),
    WholeReceiver,
    IndexedElement,
    IndexedListField(List<Text>),
}

/// One call's fresh body and obligations. All fields use the same simultaneous
/// substitution, including level parameters nested in bounds and the receiver.
#[derive(Clone)]
pub struct InstantiatedScheme {
    substitution: Substitution,
    pub ty: Type,
    /// The permission declared on the selected method's implicit receiver.
    pub(crate) receiver_kind: Option<crate::core_metadata::ReceiverKind>,
    pub fresh_vars: List<TypeVar>,
    /// Span of the checked source body when this scheme comes from a body-bearing source declaration.
    pub(crate) source_body_span: Option<Span>,
    pub value_parameters: List<Type>,
    pub implicit_vars: Set<TypeVar>,
    pub type_bounds: Map<TypeVar, List<Type>>,
    pub protocol_bounds: Map<TypeVar, List<ProtocolBound>>,
    pub where_clauses: List<crate::protocol::WhereClause>,
    pub type_equalities: List<TypeEquality>,
    pub(crate) receiver_results: List<ReceiverResultRequirement>,
    pub(crate) callable_results: List<CallableResultRequirement>,
    pub(crate) nominal_applications: List<NominalApplication>,
    pub(crate) referent_overwrites: List<ReferentOverwrite>,
    /// A generic function whose whole returned value is a selected call.
    pub(crate) result_forwarder: Option<(Text, Shared<verum_ast::FunctionDecl>)>,
    pub impl_self_type: Option<Type>,
    pub explicit_method_vars: Option<List<Option<GenericBinder>>>,
}

/// Both sides belong to the same declaration telescope. An equation is a
/// premise inside that declaration and an obligation at each instantiation.
#[derive(Debug, Clone, PartialEq)]
pub struct TypeEquality {
    pub subject: Type,
    pub expected: Type,
}

/// A conditional use of a selected shared receiver method, instantiated in
/// the same substitution as the function's parameter and result types.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum ReceiverResultBinding {    Parameter(u16),
    BorrowedParameter(u16),
    Mutator {
        arguments: List<Type>,
    },
    DefaultMutator {
        parameter: u16,
        receiver: Type,
        arguments: List<Type>,
        bounds: List<crate::protocol::ProtocolBound>,
    },
    /// The selected static method consumes this input, under the declared protocol arguments.
    StaticFactory {
        input: Type,
        arguments: List<Type>,
    },
    Application(List<verum_ast::ty::ConsumedApplicationPart>),
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct ReceiverResultRequirement {
    /// The caller selects an inherited consuming default on this subject.
    pub consuming_arguments: Option<u16>,
    pub binding: ReceiverResultBinding,
    pub subject: Type,
    pub protocol: Text,
    pub method: Text,
    pub input_name: Option<Text>,
}

impl ReceiverResultRequirement {
    pub(crate) fn is_static_factory(&self) -> bool {
        matches!(self.binding, ReceiverResultBinding::StaticFactory { .. })
    }

    fn try_apply_subst(&self, substitution: &Substitution) -> Result<Self, Text> {
        let binding = match &self.binding {
            ReceiverResultBinding::StaticFactory { input, arguments } => ReceiverResultBinding::StaticFactory {
                input: input.try_apply_subst(substitution)?,
                arguments: arguments.iter().map(|arg| arg.try_apply_subst(substitution)).collect::<Result<_, _>>()?,
            },
            ReceiverResultBinding::DefaultMutator { parameter, receiver, arguments, bounds } => ReceiverResultBinding::DefaultMutator {
                parameter: *parameter, receiver: receiver.try_apply_subst(substitution)?,
                arguments: arguments.iter().map(|arg|arg.try_apply_subst(substitution)).collect::<Result<_, _>>()?,
                bounds: bounds.iter().map(|bound|bound.try_apply_subst(substitution)).collect::<Result<_, _>>()?,
            },
            ReceiverResultBinding::Mutator { arguments } => ReceiverResultBinding::Mutator {
                arguments: arguments.iter().map(|arg| arg.try_apply_subst(substitution)).collect::<Result<_, _>>()?,
            },
            other => other.clone(),
        };
        Ok(Self { subject: self.subject.try_apply_subst(substitution)?, binding, ..self.clone() })
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct CallableResultRequirement {
    pub condition: verum_ast::ty::CallableResultCondition,
    pub subject: Type,
    /// An ordinary argument of the callable, as distinct from the callable's
    /// captured storage. The source interface checks their ordinals separately.
    pub borrowed_argument: Option<u16>,
    /// The result must also be independent of a copied callback environment.
    pub check_environment: bool,
}

impl CallableResultRequirement {
    fn try_apply_subst(&self, substitution: &Substitution) -> Result<Self, Text> {
        Ok(Self {
            subject: self.subject.try_apply_subst(substitution)?,
            condition: self.condition.clone(),
            borrowed_argument: self.borrowed_argument,
            check_environment: self.check_environment,
        })
    }
}

impl TypeEquality {
    pub(crate) fn try_apply_subst(&self, substitution: &Substitution) -> Result<Self, Text> {
        Ok(Self {
            subject: self.subject.try_apply_subst(substitution)?,
            expected: self.expected.try_apply_subst(substitution)?,
        })
    }
}

impl InstantiatedScheme {
    /// Read-only provenance for independent checking of the native instance.
    pub fn universe_instantiation(&self) -> &crate::universe_inference::UniverseInference {
        &self.substitution.universes
    }
}

impl TypeScheme {
    pub(crate) fn is_constructor_callable(&self) -> bool {
        matches!(self.ty, Type::Function { .. })
            && self.value_declaration.as_ref().is_some_and(|item| item.constructor.is_some())
    }

    pub(crate) fn unsafe_callable_name(&self) -> Option<&Text> {
        self.callable_source.as_ref()
            .filter(|(_, declaration)| declaration.is_unsafe)
            .map(|(_, declaration)| &declaration.name.name)
            .or(self.unsafe_descriptor_name.as_ref())
    }

    /// Only a source-selected free function or inherent method can impose
    /// body-derived obligations on its caller. A protocol owns its own contract.
    pub(crate) fn referent_overwrites(&self, inherent: bool) -> List<ReferentOverwrite> {
        if !inherent && self.impl_self_type.is_none() && !self.forwarded_overwrites.is_empty() {
            return self.forwarded_overwrites.clone();
        }
        if inherent && let Some(owner) = &self.impl_self_type {
            return self.receiver_writes.iter().map(|(place, projection)| ReferentOverwrite {
                place: *place,
                owner: owner.clone(),
                projection: projection.clone(),
                source: self.callable_source.clone(), forwarded: None,
            }).collect();
        }
        let (Some(body), Some((_, source)), Type::Function { params, .. }) = (
            self.returned_value.as_ref(),
            self.callable_source.as_ref(),
            &self.ty,
        ) else {
            return List::new();
        };
        if self.vars.is_empty()
            || body.writes.is_empty()
            || self.impl_self_type.is_some()
            || params.len() != source.params.len()
        {
            return List::new();
        }
        body.writes
            .iter()
            .filter_map(|write| {
                let ReturnedValueNode::Parameter(index) = body.nodes.get(write.input)? else {
                    return None;
                };
                let owner = params.get(*index)?;
                if !matches!(
                    owner,
                    Type::Reference { mutable: true, .. }
                        | Type::CheckedReference { mutable: true, .. }
                        | Type::UnsafeReference { mutable: true, .. }
                ) {
                    return None;
                }
                let variables = owner.free_vars();
                if !self.vars.iter().any(|var| variables.contains(var)) {
                    return None;
                }
                Some(ReferentOverwrite {
                    place: write.place,
                    owner: owner.clone(),
                    projection: OverwriteProjection::Fields(write.fields.clone()),
                    source: self.callable_source.clone(), forwarded: None,
                })
            })
            .collect()
    }


    pub(crate) fn refine_callable_contract(
        &mut self,
        owner: &Text,
        declaration: &verum_ast::FunctionDecl,
        checked: &Type,
    ) -> bool {
        if self.callable_source.as_ref().is_some_and(|(source_owner, source)| {
            source_owner == owner
                && (std::ptr::eq(&**source, declaration) || &**source == declaration)
        }) {
            self.ty.copy_callable_contract(checked);
            return true;
        }
        false
    }

    pub fn try_instantiate(&self) -> Result<InstantiatedScheme, Text> {
        let parameters: List<GenericBinder> = self
            .vars
            .iter()
            .copied()
            .map(GenericBinder::Type)
            .chain(
                self.value_parameters
                    .iter()
                    .cloned()
                    .map(GenericBinder::Value),
            )
            .collect();
        let subst = instantiate_binders(&parameters, &self.universe_params)?;
        let mut fresh_vars = List::new();
        let mut implicit_vars = Set::new();
        for original in &self.vars {
            let Some(Type::Var(fresh)) = subst.get(original) else {
                return Err("quantified type variable lacks its fresh identity".into());
            };
            fresh_vars.push(*fresh);
            if self.implicit_vars.contains(original) {
                implicit_vars.insert(*fresh);
            }
        }
        let value_parameters = self
            .value_parameters
            .iter()
            .map(|parameter| parameter.try_apply_subst(&subst))
            .collect::<Result<List<_>, _>>()?;
        let explicit_method_vars = self.explicit_method_vars.as_ref().map(|slots| slots.iter().map(|slot| match slot {
            Some(GenericBinder::Type(var)) => subst.get(var).and_then(|ty| match ty {
                Type::Var(var) => Some(GenericBinder::Type(*var)), _ => None,
            }).ok_or_else(|| Text::from("explicit type slot has no quantified owner")).map(Some),
            Some(GenericBinder::Universe(level)) => {
                let UniverseLevel::Variable(id) = level else {
                    return Err("explicit universe slot lacks a rigid declaration identity".into());
                };
                if !self.universe_params.contains(id) {
                    return Err("explicit universe slot has no quantified owner".into());
                }
                subst.universes.apply(level).map(|level| Some(GenericBinder::Universe(level)))
            },
            Some(GenericBinder::ErasedLifetime) => Ok(Some(GenericBinder::ErasedLifetime)),
            Some(GenericBinder::Value(value)) => {
                let Type::Meta { value: ValueTerm::Parameter(id), ty, refinement, .. } = value else {
                    return Err("explicit value slot lacks a rigid declaration identity".into());
                };
                if !self.value_parameters.iter().any(|parameter| matches!(parameter,
                    Type::Meta { value: ValueTerm::Parameter(owner), ty: declared_ty,
                        refinement: declared_refinement, .. }
                    if owner == id && declared_ty == ty && declared_refinement == refinement)) {
                    return Err("explicit value slot has no matching quantified owner and domain".into());
                }
                value.try_apply_subst(&subst).map(|value| Some(GenericBinder::Value(value)))
            },
            None => Ok(None),
        }).collect::<Result<List<_>, Text>>()).transpose()?;
        let fresh_key = |original: &TypeVar| -> Result<TypeVar, Text> {
            match subst.get(original) {
                Some(Type::Var(fresh)) => Ok(*fresh),
                _ => Err("bound owner is absent from the quantified parameter roster".into()),
            }
        };
        let mut type_bounds = Map::new();
        for (original, bounds) in &self.var_type_bounds {
            type_bounds.insert(
                fresh_key(original)?,
                bounds
                    .iter()
                    .map(|bound| bound.try_apply_subst(&subst))
                    .collect::<Result<_, _>>()?,
            );
        }
        let mut protocol_bounds = Map::new();
        for (original, bounds) in &self.var_protocol_bounds {
            protocol_bounds.insert(
                fresh_key(original)?,
                bounds
                    .iter()
                    .map(|bound| bound.try_apply_subst(&subst))
                    .collect::<Result<_, _>>()?,
            );
        }
        Ok(InstantiatedScheme {
            result_forwarder: (self.static_result_forwarder || self.impl_self_type.is_none() && !self.vars.is_empty()
                && (self.returned_value.as_ref().is_some_and(|body| matches!(
                    body.nodes.get(body.result), Some(ReturnedValueNode::SelectedCall { .. })))
                    || self.callable_source.as_ref().is_some_and(|(_, source)|
                        crate::TypeChecker::returns_captured_protocol_call(source)
                            || (source.body.is_some() && verum_ast::source_signature::needs_checked_consumed_results(source))
                            || !verum_ast::source_signature::result_mutator_parameters(source).is_empty()
                            || verum_ast::source_signature::needs_checked_slot_applications(source))))
                .then(|| self.callable_source.clone()).flatten(),
            ty: self.ty.try_apply_subst(&subst)?,
            receiver_kind: self.receiver_kind,
            implicit_vars,
            type_bounds,
            protocol_bounds,
            where_clauses: self
                .where_clauses
                .iter()
                .map(|clause| clause.try_apply_subst(&subst))
                .collect::<Result<_, _>>()?,
            receiver_results: self.receiver_results.iter().map(|requirement|
                requirement.try_apply_subst(&subst)).collect::<Result<_, _>>()?,
            callable_results: self.callable_results.iter().map(|requirement|
                requirement.try_apply_subst(&subst)).collect::<Result<_, _>>()?,
            type_equalities: self.type_equalities.iter()
                .map(|equality| equality.try_apply_subst(&subst))
                .collect::<Result<_, _>>()?,
            nominal_applications: self.nominal_applications.iter().map(|application| {
                Ok(NominalApplication {
                    owner: application.owner.clone(),
                    arguments: application.arguments.iter().map(|argument|
                        argument.try_apply_subst(&subst)).collect::<Result<List<_>, Text>>()?,
                })
            }).collect::<Result<List<_>, Text>>()?,
            referent_overwrites: self.referent_overwrites(self.declared_inherent).into_iter().map(|write| {
                Ok(ReferentOverwrite { owner: write.owner.try_apply_subst(&subst)?, ..write })
            }).collect::<Result<List<_>, Text>>()?,
            impl_self_type: self
                .impl_self_type
                .as_ref()
                .map(|ty| ty.try_apply_subst(&subst))
                .transpose()?,
            explicit_method_vars,
            value_parameters,
            fresh_vars,
            source_body_span: self
                .callable_source
                .as_ref()
                .and_then(|(_, decl)| decl.body.as_ref().map(|_| decl.span)),
            substitution: subst,
        })
    }

    /// Create a monomorphic type scheme (no quantification)
    pub fn mono(ty: Type) -> Self {
        Self {
            vars: List::new(),
            ty,
            implicit_vars: Set::new(),
            var_type_bounds: Map::new(),
            var_protocol_bounds: Map::new(),
            where_clauses: List::new(),
            type_equalities: List::new(),
            receiver_results: List::new(),
            callable_results: List::new(),
            static_result_forwarder: false,
            nominal_applications: List::new(),
            impl_var_count: 0,
            impl_self_type: None,
            receiver_kind: None,
            returned_value: None,
            returns_shared_capture: false,
            local_closure_site: None,
            lending_callable_fields: List::new(),
            independent_callable_fields: List::new(),
            payload_only_callback_inputs: List::new(),
            readonly_callback_captures: false,
            builtin_trap_arity: None,
            builtin_assertion: false,
            builtin_comparison_assertion: false,
            builtin_value_observer: false,
            builtin_drop: false,
            explicit_method_vars: None,
            value_parameters: List::new(),
            universe_params: List::new(),
            callable_source: None,
            unsafe_descriptor_name: None,
            declared_inherent: false,
            defined_nullary_factory: false,
            archived_constructor: None,
            is_logical_axiom: false,
            protocol_implementation: None,
            inherited_scoped_inputs: None,
            receiver_writes: List::new(),
            forwarded_overwrites: List::new(),
            value_declaration: None,
        }
    }

    /// Create a polymorphic type scheme
    pub fn poly(vars: List<TypeVar>, ty: Type) -> Self {
        Self { vars, ..Self::mono(ty) }
    }

    /// Create a polymorphic type scheme with some implicit parameters.
    /// Implicit arguments: compiler-inferred function arguments resolved by unification or type class search
    pub fn poly_with_implicit(vars: List<TypeVar>, ty: Type, implicit_vars: Set<TypeVar>) -> Self {
        Self { vars, implicit_vars, ..Self::mono(ty) }
    }

    /// Create a polymorphic type scheme with type bounds.
    /// This is used for generic functions/methods with function type constraints
    /// like `F: fn(T) -> U`.
    pub fn poly_with_type_bounds(
        vars: List<TypeVar>,
        ty: Type,
        var_type_bounds: Map<TypeVar, List<Type>>,
    ) -> Self {
        Self { vars, var_type_bounds, ..Self::mono(ty) }
    }

    /// Add type bounds to an existing scheme.
    /// Returns a new scheme with the added bounds.
    ///
    /// CRITICAL: This also adds any free vars from the bounds to the scheme's vars
    /// if not already present. This ensures that when instantiating, all vars
    /// in the bounds get substituted with fresh vars.
    ///
    /// For example, for `fn map<U, F: fn(T) -> U>` where T is from the impl block:
    /// - method_ty is `fn(F) -> Maybe<U>` with free vars {F, U}
    /// - but the bound `fn(T) -> U` has free var T
    /// - we need to include T in the scheme so it gets substituted
    pub fn with_type_bounds(mut self, var_type_bounds: Map<TypeVar, List<Type>>) -> Self {
        // Collect all free vars from the bounds
        let mut bounds_vars: Set<TypeVar> = Set::new();
        for bounds in var_type_bounds.values() {
            for bound_ty in bounds {
                for v in bound_ty.free_vars() {
                    if !self.vars.contains(&v) {
                        bounds_vars.insert(v);
                    }
                }
            }
        }

        // Add any vars from bounds that aren't already in the scheme
        // Insert them at the beginning since they're typically impl-level params
        if !bounds_vars.is_empty() {
            let mut new_vars: List<TypeVar> = bounds_vars.into_iter().collect();
            new_vars.extend(self.vars.clone());
            self.vars = new_vars;
        }

        self.var_type_bounds = var_type_bounds;
        self
    }

    /// Add protocol bounds to an existing scheme.
    pub fn with_protocol_bounds(
        mut self,
        var_protocol_bounds: Map<TypeVar, List<ProtocolBound>>,
    ) -> Self {
        self.var_protocol_bounds = var_protocol_bounds;
        self
    }

    pub fn with_universe_parameters(mut self, parameters: List<u32>) -> Result<Self, Text> {
        let mut seen = Set::new();
        if parameters.len() > crate::universe_level::MAX_LEVEL_NODES
            || parameters.iter().any(|id| !seen.insert(*id))
        {
            return Err("invalid quantified universe parameter roster".into());
        }
        // Pure binder renaming does not enlarge level expressions. Validate
        // the shape before publishing a scheme used by infallible consumers.
        self.ty.try_apply_subst(&Substitution::new())?;
        for bounds in self.var_type_bounds.values() {
            for bound in bounds {
                bound.try_apply_subst(&Substitution::new())?;
            }
        }
        self.universe_params = parameters;
        Ok(self)
    }

    pub fn universe_parameters(&self) -> &[u32] {
        &self.universe_params
    }

    /// Check if a type variable is implicit (inferred from context)
    pub fn is_implicit(&self, var: &TypeVar) -> bool {
        self.implicit_vars.contains(var)
    }

    /// Get the number of explicit (non-implicit) type parameters
    pub fn explicit_var_count(&self) -> usize {
        self.vars
            .iter()
            .filter(|v| !self.implicit_vars.contains(v))
            .count()
    }

    /// Get the number of implicit type parameters
    pub fn implicit_var_count(&self) -> usize {
        self.implicit_vars.len()
    }

    /// Instantiate the type scheme with fresh type variables
    pub fn instantiate(&self) -> Type {
        self.try_instantiate()
            .expect("validated scheme instantiation")
            .ty
    }

    /// Instantiate the type scheme and return both the type and the ordered list of fresh type vars
    ///
    /// This is critical for correctly binding receiver type args to method type params.
    /// The returned Vec<TypeVar> preserves the order of vars in the scheme, which should match
    /// the order of type params in the original implement block + method declaration.
    pub fn instantiate_with_fresh_vars(&self) -> (Type, List<TypeVar>) {
        let instance = self
            .try_instantiate()
            .expect("validated scheme instantiation");
        (instance.ty, instance.fresh_vars)
    }

    /// Instantiate the type scheme and return the type, fresh vars, and which are implicit.
    ///
    /// This is needed for implicit argument resolution where we need to know which
    /// fresh type variables should be inferred vs. explicitly provided.
    /// Implicit arguments: compiler-inferred function arguments resolved by unification or type class search
    pub fn instantiate_with_implicit_info(&self) -> (Type, List<TypeVar>, Set<TypeVar>) {
        let instance = self
            .try_instantiate()
            .expect("validated scheme instantiation");
        (instance.ty, instance.fresh_vars, instance.implicit_vars)
    }

    /// Instantiate the type scheme and return type, fresh vars, and type bounds mapped to fresh vars.
    ///
    /// This is essential for proper closure type inference:
    /// - When a method like `map<U, F: fn(T) -> U>` is instantiated
    /// - We need to know that the fresh var for F has a function type bound
    /// - This enables checking closures against bounded type variables
    ///
    /// Returns: (instantiated_type, fresh_vars, type_bounds_for_fresh_vars)
    /// The Map maps fresh TypeVar to its type bounds (if any).
    pub fn instantiate_with_type_bounds(&self) -> (Type, List<TypeVar>, Map<TypeVar, List<Type>>) {
        let instance = self
            .try_instantiate()
            .expect("validated scheme instantiation");
        (instance.ty, instance.fresh_vars, instance.type_bounds)
    }

    /// Instantiate the type scheme and return the protocol bounds mapped to fresh vars.
    ///
    /// Returns (instantiated_type, fresh_vars, protocol_bounds_for_fresh_vars).
    /// Used at call sites to verify concrete types satisfy protocol constraints.
    pub fn instantiate_with_protocol_bounds(
        &self,
    ) -> (Type, List<TypeVar>, Map<TypeVar, List<ProtocolBound>>) {
        let instance = self
            .try_instantiate()
            .expect("validated scheme instantiation");
        (instance.ty, instance.fresh_vars, instance.protocol_bounds)
    }

    /// Get free type variables in the scheme
    pub fn free_vars(&self) -> Set<TypeVar> {
        let mut vars = self.ty.free_vars();
        if let Some(receiver) = &self.impl_self_type {
            for var in receiver.free_vars() {
                vars.insert(var);
            }
        }
        for v in &self.vars {
            vars.remove(v);
        }
        vars
    }
}

/// Type parameter with bounds and variance
/// Tensor types: Tensor<T, Shape: meta [usize]> with compile-time shape tracking for N-dimensional arrays
///
/// Used for generic functions and types with protocol constraints.
/// Example: `fn sort<T>(list: List<T>) where type T: Ord { ... }`
#[derive(Debug, Clone, PartialEq)]
pub struct TypeParam {
    /// Parameter name (e.g., T, U, K, V)
    pub name: Text,

    /// Protocol bounds (e.g., T: Ord + Clone)
    pub bounds: List<ProtocolBound>,

    /// Default type (e.g., T = Int)
    pub default: Maybe<Type>,

    /// Variance (covariant, contravariant, invariant)
    pub variance: Variance,

    /// Is this a meta (compile-time) parameter?
    pub is_meta: bool,

    /// Source location
    pub span: Span,
}

impl TypeParam {
    /// Create a new type parameter
    pub fn new(name: impl Into<Text>, span: Span) -> Self {
        Self {
            name: name.into(),
            bounds: List::new(),
            default: Maybe::None,
            variance: Variance::Invariant, // Default to safe invariance
            is_meta: false,
            span,
        }
    }

    /// Add a protocol bound
    pub fn with_bound(mut self, bound: ProtocolBound) -> Self {
        self.bounds.push(bound);
        self
    }

    /// Add multiple bounds
    pub fn with_bounds(mut self, bounds: List<ProtocolBound>) -> Self {
        self.bounds.extend(bounds);
        self
    }

    /// Set default type
    pub fn with_default(mut self, default: Type) -> Self {
        self.default = Maybe::Some(default);
        self
    }

    /// Mark as meta (compile-time) parameter
    pub fn meta(mut self) -> Self {
        self.is_meta = true;
        self
    }

    /// Set variance
    pub fn with_variance(mut self, variance: Variance) -> Self {
        self.variance = variance;
        self
    }
}

// =============================================================================
// UNIVERSE HIERARCHY TRACKING (Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter — )
// =============================================================================

/// Universe variable identifier for universe polymorphism
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct UniverseVar(u32);

impl UniverseVar {
    /// Create a fresh universe variable
    pub fn fresh() -> Self {
        use std::sync::atomic::{AtomicU32, Ordering};
        static COUNTER: AtomicU32 = AtomicU32::new(0);
        UniverseVar(COUNTER.fetch_add(1, Ordering::Relaxed))
    }

    /// Get the ID of this universe variable
    pub fn id(&self) -> u32 {
        self.0
    }
}

/// Universe constraint for universe level checking
/// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter
#[derive(Debug, Clone, PartialEq)]
pub enum UniverseConstraint {
    /// Level u must be less than or equal to level v (u ≤ v)
    LessOrEqual(UniverseLevel, UniverseLevel),
    /// Level u must be strictly less than level v (u < v)
    StrictlyLess(UniverseLevel, UniverseLevel),
    /// Level u must equal level v (u = v)
    Equal(UniverseLevel, UniverseLevel),
    /// Level is the maximum of two levels: w = max(u, v)
    Max(UniverseLevel, UniverseLevel, UniverseLevel),
    /// Level is the successor of another: v = u + 1
    Successor(UniverseLevel, UniverseLevel),
}

impl UniverseConstraint {
    pub(crate) fn levels(&self) -> List<&UniverseLevel> {
        match self {
            Self::LessOrEqual(u, v)
            | Self::StrictlyLess(u, v)
            | Self::Equal(u, v)
            | Self::Successor(u, v) => vec![u, v].into(),
            Self::Max(w, u, v) => vec![w, u, v].into(),
        }
    }

    /// Check a complete assignment by exact natural-number evaluation.
    /// Missing variables, bounded-evaluation failure and arithmetic overflow
    /// are unproved, never satisfied. This is independent of solver search.
    pub fn evaluate(&self, assignment: &Map<u32, u64>) -> Option<bool> {
        match self {
            Self::LessOrEqual(u, v) => Some(u.evaluate(assignment)? <= v.evaluate(assignment)?),
            Self::StrictlyLess(u, v) => Some(u.evaluate(assignment)? < v.evaluate(assignment)?),
            Self::Equal(u, v) => Some(u.evaluate(assignment)? == v.evaluate(assignment)?),
            Self::Max(w, u, v) => Some(
                w.evaluate(assignment)? == u.evaluate(assignment)?.max(v.evaluate(assignment)?),
            ),
            Self::Successor(v, u) => {
                Some(v.evaluate(assignment)? == u.evaluate(assignment)?.checked_add(1)?)
            }
        }
    }

    /// Validate a model, rather than assume unresolved metas are satisfiable.
    /// Universal ordering judgments belong to `UniverseLevel` instead.
    pub fn is_satisfied(&self, subst: &UniverseSubstitution) -> bool {
        let empty = Map::new();
        let value = |level: &UniverseLevel| subst.resolve(level).ok()?.evaluate(&empty);
        let result = match self {
            Self::LessOrEqual(u, v) => value(u).zip(value(v)).map(|(u, v)| u <= v),
            Self::StrictlyLess(u, v) => value(u).zip(value(v)).map(|(u, v)| u < v),
            Self::Equal(u, v) => value(u).zip(value(v)).map(|(u, v)| u == v),
            Self::Max(w, u, v) => value(w)
                .zip(value(u).zip(value(v)))
                .map(|(w, (u, v))| w == u.max(v)),
            Self::Successor(v, u) => value(v)
                .zip(value(u).and_then(|u| u.checked_add(1)))
                .map(|(v, successor)| v == successor),
        };
        result == Some(true)
    }

    /// Get every variable mentioned by the structural level expressions.
    pub fn variables(&self) -> List<u32> {
        let mut vars = List::new();
        match self {
            Self::LessOrEqual(u, v)
            | Self::StrictlyLess(u, v)
            | Self::Equal(u, v)
            | Self::Successor(u, v) => {
                vars.extend(u.variables());
                vars.extend(v.variables());
            }
            Self::Max(w, u, v) => {
                vars.extend(w.variables());
                vars.extend(u.variables());
                vars.extend(v.variables());
            }
        }
        vars.sort_unstable();
        vars.dedup();
        vars
    }
}

/// A checked universe substitution. Insertions and merges are transactional;
/// neither cycles nor resource exhaustion produce a partially updated map.
#[derive(Debug, Clone, Default)]
pub struct UniverseSubstitution {
    bindings: Map<u32, UniverseLevel>,
}

impl UniverseSubstitution {
    pub fn new() -> Self {
        Self {
            bindings: Map::new(),
        }
    }

    pub fn insert(&mut self, var: u32, level: UniverseLevel) -> Result<(), Text> {
        let previous = self.bindings.insert(var, level);
        if let Err(error) = self.resolve(&UniverseLevel::Variable(var)) {
            self.bindings.remove(&var);
            if let Some(previous) = previous {
                self.bindings.insert(var, previous);
            }
            return Err(error);
        }
        Ok(())
    }

    /// Iterative structural substitution with an active-variable cycle check.
    /// Unbound variables remain opaque; callers needing a model must evaluate
    /// the result and reject missing variables.
    pub fn resolve(&self, level: &UniverseLevel) -> Result<UniverseLevel, Text> {
        enum Work<'a> {
            Enter(&'a UniverseLevel),
            LeaveVariable(u32),
            Successor,
            Maximum,
        }
        let mut work = List::from_single(Work::Enter(level));
        let mut values = List::new();
        let mut active = Set::new();
        let mut remaining = crate::universe_level::MAX_LEVEL_NODES;
        while let Some(item) = work.pop() {
            match item {
                Work::Enter(level) => {
                    if remaining == 0 {
                        return Err("universe substitution exceeds its expression budget".into());
                    }
                    remaining -= 1;
                    match level {
                        UniverseLevel::Concrete(value) => {
                            values.push(UniverseLevel::Concrete(*value))
                        }
                        UniverseLevel::Meta(id) => values.push(UniverseLevel::Meta(*id)),
                        UniverseLevel::Variable(var) => {
                            if let Some(bound) = self.bindings.get(var) {
                                if !active.insert(*var) {
                                    return Err("cyclic universe substitution".into());
                                }
                                work.push(Work::LeaveVariable(*var));
                                work.push(Work::Enter(bound));
                            } else {
                                values.push(UniverseLevel::Variable(*var));
                            }
                        }
                        UniverseLevel::Succ(inner) => {
                            work.push(Work::Successor);
                            work.push(Work::Enter(inner));
                        }
                        UniverseLevel::Max(left, right) => {
                            work.push(Work::Maximum);
                            work.push(Work::Enter(right));
                            work.push(Work::Enter(left));
                        }
                    }
                }
                Work::LeaveVariable(var) => {
                    active.remove(&var);
                }
                Work::Successor => {
                    let value = values
                        .pop()
                        .ok_or_else(|| Text::from("invalid universe resolution stack"))?;
                    values.push(match value {
                        UniverseLevel::Concrete(n) if n < u32::MAX => {
                            UniverseLevel::Concrete(n + 1)
                        }
                        other => UniverseLevel::Succ(Box::new(other)),
                    });
                }
                Work::Maximum => {
                    let right = values
                        .pop()
                        .ok_or_else(|| Text::from("invalid universe resolution stack"))?;
                    let left = values
                        .pop()
                        .ok_or_else(|| Text::from("invalid universe resolution stack"))?;
                    values.push(match (left, right) {
                        (UniverseLevel::Concrete(a), UniverseLevel::Concrete(b)) => {
                            UniverseLevel::Concrete(a.max(b))
                        }
                        (UniverseLevel::Concrete(0), other)
                        | (other, UniverseLevel::Concrete(0)) => other,
                        (left, right) => UniverseLevel::Max(Box::new(left), Box::new(right)),
                    });
                }
            }
        }
        if values.len() != 1 {
            return Err("invalid universe resolution result".into());
        }
        values
            .pop()
            .ok_or_else(|| "missing universe resolution result".into())
    }

    pub fn merge(&mut self, other: &UniverseSubstitution) -> Result<(), Text> {
        let mut candidate = self.clone();
        for (var, level) in &other.bindings {
            candidate.insert(*var, level.clone())?;
        }
        *self = candidate;
        Ok(())
    }
}

/// IDs remain reserved when a lexical scope is popped or a context is cloned.
/// Constraints and solutions belong to each context; identity belongs to its
/// entire checking lineage.
#[derive(Debug, Default)]
struct UniverseVariableSupply {
    reserved: Set<u32>,
    next: u64,
}

/// Universe context for tracking universe levels and constraints
/// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter
#[derive(Debug, Clone)]
pub struct UniverseContext {
    /// Accumulated universe constraints
    constraints: List<UniverseConstraint>,
    /// Current substitution (solution to constraints)
    substitution: UniverseSubstitution,
    /// Every explicit or allocated ID is reserved independently of its magnitude.
    known_variables: Set<u32>,
    supply: Shared<parking_lot::Mutex<UniverseVariableSupply>>,
}

impl UniverseContext {
    /// Read-only access to the accumulated constraints.
    pub fn constraints(&self) -> &List<UniverseConstraint> {
        &self.constraints
    }

    /// Create a new universe context
    pub fn new() -> Self {
        Self {
            constraints: List::new(),
            substitution: UniverseSubstitution::new(),
            known_variables: Set::new(),
            supply: Shared::new(parking_lot::Mutex::new(UniverseVariableSupply::default())),
        }
    }

    /// Allocate a previously unused ID, bounded by variable count rather than
    /// the numeric magnitude of externally supplied IDs.
    pub fn fresh_universe_var(&mut self) -> Result<UniverseLevel, Text> {
        if self.known_variables.len()
            >= crate::universe_solver::SolverLimits::default().max_variables
        {
            return Err("universe context exceeds its variable budget".into());
        }
        let mut supply = self.supply.lock();
        loop {
            let id = u32::try_from(supply.next)
                .map_err(|_| Text::from("universe variable supply exhausted"))?;
            supply.next += 1; // id was u32, so this u64 addition cannot overflow.
            if supply.reserved.insert(id) {
                self.known_variables.insert(id);
                self.substitution = UniverseSubstitution::new();
                return Ok(UniverseLevel::Variable(id));
            }
        }
    }

    /// Make an existing declaration identity visible to this context. This
    /// also reserves explicit IDs against future allocations in sibling scopes.
    pub fn reserve_variable(&mut self, id: u32) -> Result<(), Text> {
        if !self.known_variables.contains(&id)
            && self.known_variables.len()
                >= crate::universe_solver::SolverLimits::default().max_variables
        {
            return Err("universe context exceeds its variable budget".into());
        }
        self.supply.lock().reserved.insert(id);
        self.known_variables.insert(id);
        self.substitution = UniverseSubstitution::new();
        Ok(())
    }

    /// Add a universe constraint
    pub fn add_constraint(&mut self, constraint: UniverseConstraint) {
        self.substitution = UniverseSubstitution::new();
        let variables = constraint.variables();
        self.supply
            .lock()
            .reserved
            .extend(variables.iter().copied());
        self.known_variables.extend(variables);
        self.constraints.push(constraint);
    }

    /// Add a cumulative constraint: Type_i : Type_{i+1}
    pub fn add_cumulative(&mut self, lower: UniverseLevel, upper: UniverseLevel) {
        self.add_constraint(UniverseConstraint::StrictlyLess(lower, upper));
    }

    /// Constrain that a type at level u forms a type at level max(u1, u2, ...)
    /// For example: (A: Type_u1) -> (B: Type_u2) : Type_max(u1, u2)
    pub fn add_max_constraint(&mut self, result: UniverseLevel, levels: List<UniverseLevel>) {
        let mut maximum = UniverseLevel::TYPE;
        for level in levels {
            maximum = maximum.max(&level);
        }
        self.add_constraint(UniverseConstraint::Equal(result, maximum));
    }

    /// Find a complete model and validate every original constraint before
    /// publishing it. Failed searches never leave an earlier solution visible.
    pub fn solve(&mut self) -> Result<(), Text> {
        self.substitution = UniverseSubstitution::new();
        if self.known_variables.len()
            > crate::universe_solver::SolverLimits::default().max_variables
        {
            return Err("universe context exceeds its variable budget".into());
        }
        let mut candidate = crate::universe_solver::solve_universe_constraints(&self.constraints)?;
        for var in &self.known_variables {
            if matches!(
                candidate.resolve(&UniverseLevel::Variable(*var))?,
                UniverseLevel::Variable(_)
            ) {
                candidate.insert(*var, UniverseLevel::Concrete(0))?;
            }
        }
        if !self
            .constraints
            .iter()
            .all(|constraint| constraint.is_satisfied(&candidate))
        {
            return Err("universe model failed independent constraint validation".into());
        }
        self.substitution = candidate;
        Ok(())
    }

    pub fn resolve(&self, level: &UniverseLevel) -> Result<UniverseLevel, Text> {
        self.substitution.resolve(level)
    }

    /// Get the universe level of a type
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter
    pub fn universe_of(&mut self, ty: &Type) -> Result<UniverseLevel, Text> {
        match ty {
            // Type₀ : Type₁
            Type::Universe { level } => Ok(level.succ()),
            Type::RecordField { level, .. } => Ok(level.clone()),
            Type::Neutral(term) => match &term.sort {
                Type::Universe { level } => Ok(level.clone()),
                _ => Err("a term index with a value sort is not a type".into()),
            },

            // Prop : Type₁, as in Type::type_of and the source grammar.
            Type::Prop => Ok(UniverseLevel::TYPE1),

            // Primitives are in Type₀
            Type::Unit | Type::Bool | Type::Int | Type::Float | Type::Char | Type::Text => {
                Ok(UniverseLevel::TYPE)
            }

            // Named types - lookup their definition
            Type::Named { .. } => Ok(UniverseLevel::TYPE), // Default assumption

            // Function types: (x: A) -> B : Type_max(level(A), level(B))
            Type::Function {
                params,
                return_type,
                ..
            } => {
                let mut levels = List::new();
                for param in params {
                    levels.push(self.universe_of(param)?);
                }
                levels.push(self.universe_of(return_type)?);

                let result = self.fresh_universe_var()?;
                self.add_max_constraint(result.clone(), levels);
                Ok(result)
            }

            // Tuple types: (A, B) : Type_max(level(A), level(B))
            Type::Tuple(types) => {
                let mut levels = List::new();
                for ty in types {
                    levels.push(self.universe_of(ty)?);
                }

                if levels.is_empty() {
                    Ok(UniverseLevel::TYPE)
                } else {
                    let result = self.fresh_universe_var()?;
                    self.add_max_constraint(result.clone(), levels);
                    Ok(result)
                }
            }

            // Reference types inherit the level of the referent
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => self.universe_of(inner),

            // Refinement types inherit the level of the base type
            Type::Refined { base, .. } => self.universe_of(base),

            // Dependent pairs: Sigma<A, B> : Type_max(level(A), level(B(x)))
            Type::Sigma {
                fst_type, snd_type, ..
            } => {
                let fst_level = self.universe_of(fst_type)?;
                let snd_level = self.universe_of(snd_type)?;
                let result = self.fresh_universe_var()?;
                self.add_max_constraint(result.clone(), List::from(vec![fst_level, snd_level]));
                Ok(result)
            }

            // Type variables - generate fresh universe variable
            Type::Var(_) => self.fresh_universe_var(),

            // Other types default to Type₀
            _ => Ok(UniverseLevel::TYPE),
        }
    }

    /// Check that a type can be used at a given universe level
    pub fn check_universe(&mut self, ty: &Type, expected_level: UniverseLevel) -> Result<(), Text> {
        let actual_level = self.universe_of(ty)?;
        self.add_constraint(UniverseConstraint::LessOrEqual(
            actual_level,
            expected_level,
        ));
        Ok(())
    }

    /// Get the current substitution (solved variable bindings).
    pub fn substitution(&self) -> &UniverseSubstitution {
        &self.substitution
    }
}

impl Default for UniverseContext {
    fn default() -> Self {
        Self::new()
    }
}

/// The loans an indirect write can install. A consuming operation receives
/// these capabilities through its owned inputs, including their stored loans.
#[derive(Clone, Copy)]
pub(crate) enum IndirectWriteBounds<'a> {
    Shared(&'a [crate::ty::RecordReceiver]),
    Consumed(&'a [crate::ty::RecordReceiver]),
}

impl<'a> IndirectWriteBounds<'a> {
    pub(crate) fn origins(self) -> &'a [crate::ty::RecordReceiver] {
        match self { Self::Shared(origins) | Self::Consumed(origins) => origins }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum ReferenceOrigin {
    Parameter(Span),
    /// A lifetime bound for the old contents of an exclusively borrowed input.
    /// It identifies the source parameter without denoting its slot address.
    InputPayload(u64),
    Exact(crate::ty::RecordReceiver),
    /// The address lies inside this storage. A dynamic element index gives a
    /// lifetime bound, but cannot identify a field for writes or type witnesses.
    Interior(crate::ty::RecordReceiver),
    /// An immutable raw pointer still designates these observed managed places.
    /// Its value does not itself carry a managed loan.
    RawAddress(Box<[crate::ty::RecordReceiver]>),
    Candidates(Box<[crate::ty::RecordReceiver]>),
    /// Every lifetime bound of a shared handle is known, but the selected
    /// address need not be any particular bound's own slot.
    BorrowBounds(Box<[crate::ty::RecordReceiver]>),
    /// All activation-local loans held by an owned value are accounted for.
    OwnedPayload(Box<[crate::ty::RecordReceiver]>),
    /// A record literal supplied an exhaustive observation for every field.
    OwnedRecord {
        origins: List<crate::ty::RecordReceiver>,
        fields: RecordFieldOrigins,
    },
}

pub(crate) type RecordFieldOrigins = Map<Text, RecordFieldOrigin>;

/// An exact lexical place and the acquisition retained by a literal.
pub(crate) type LiteralLoan = (crate::ty::RecordReceiver, crate::aliasing::RefId);

#[derive(Clone, Debug)]
pub(crate) struct RecordFieldOrigin {
    /// A call on the enclosing record can move an old loan between fields,
    /// including on a branch whose lexical environment has since been popped.
    precision: Shared<std::sync::atomic::AtomicU8>,
    origins: List<crate::ty::RecordReceiver>,
    address: Option<crate::ty::RecordReceiver>,
}

impl RecordFieldOrigin {
    const FIELD_BOUNDS: u8 = 1;
    const EXACT_ADDRESS: u8 = 2;

    pub(crate) fn new(
        origins: List<crate::ty::RecordReceiver>,
        address: Option<crate::ty::RecordReceiver>,
    ) -> Self {
        Self {
            precision: Shared::new(std::sync::atomic::AtomicU8::new(
                if address.is_some() { Self::EXACT_ADDRESS } else { Self::FIELD_BOUNDS })),
            origins,
            address,
        }
    }

    fn referent(&self) -> Option<&crate::ty::RecordReceiver> {
        (self.precision.load(std::sync::atomic::Ordering::Relaxed) == Self::EXACT_ADDRESS)
            .then(|| self.address.as_ref()).flatten()
    }

    fn forget_separate_bounds(&self) {
        self.precision.store(0, std::sync::atomic::Ordering::Relaxed);
    }

    pub(crate) fn merge(&mut self, other: &Self) {
        if other.precision.load(std::sync::atomic::Ordering::Relaxed) < Self::FIELD_BOUNDS {
            self.forget_separate_bounds();
        }
        if self.referent() != other.referent() {
            self.invalidate_address();
            self.address = None;
        }
        for origin in &other.origins {
            if !self.origins.contains(origin) {
                self.origins.push(origin.clone());
            }
        }
    }

    /// A write in a cloned flow scope can replace the field before the paths rejoin.
    fn invalidate_address(&self) {
        self.precision.fetch_min(Self::FIELD_BOUNDS, std::sync::atomic::Ordering::Relaxed);
    }
}

#[derive(Clone, Copy)]
enum StoredRead {
    Referent,
    Exchanged(u64),
    CollectionElement,
    InlineField,
}

/// Only uncertain writes travel along control-flow edges. The frame distance
/// is measured from the join's lexical scope, so shadowed names stay distinct.
#[derive(Clone, Default)]
pub(crate) struct BranchPayloadWrites(Map<usize, Map<Text, UnverifiedWrites>>);

#[derive(Clone, Debug, Default)]
struct UnverifiedWrites {
    direct: List<(List<Text>, Span)>,
    // A write reachable only through an unknown callback environment.
    // Never let it subsume the evidence of a concrete overlapping write.
    indirect: Option<Span>,
}

impl UnverifiedWrites {
    fn is_empty(&self) -> bool {
        self.direct.is_empty() && self.indirect.is_none()
    }

    fn insert(&mut self, fields: &[Text], span: Span) {
        if self.direct.iter().any(|(written, _)| fields.starts_with(written)) {
            return;
        }
        self.direct.retain(|(written, _)| !written.starts_with(fields));
        self.direct.push((List::from(fields), span));
    }

    fn merge(&mut self, other: &Self) {
        self.indirect = self.indirect.or(other.indirect);
        for (fields, span) in &other.direct {
            self.insert(fields, *span);
        }
    }

    fn overlapping(&self, fields: &[Text]) -> Option<Span> {
        self.direct_overlap(fields).or(self.indirect)
    }

    fn direct_overlap(&self, fields: &[Text]) -> Option<Span> {
        self.direct.iter().find_map(|(written, span)|
            (written.starts_with(fields) || fields.starts_with(written)).then_some(*span))
    }
}

/// A separate body check records writes on every branch, including paths
/// that return or unwind before the normal join. Cloned flow states share
/// this observation. A missing parameter never certifies the method.
#[derive(Debug, Default)]
pub(crate) struct ReceiverPayloadWrites {
    attached: std::sync::atomic::AtomicBool,
    changed: std::sync::atomic::AtomicBool,
}

impl ReceiverPayloadWrites {
    fn changed(&self) { self.changed.store(true, std::sync::atomic::Ordering::Relaxed); }

    pub(crate) fn preserves_bounds(&self) -> bool {
        self.attached.load(std::sync::atomic::Ordering::Relaxed)
            && !self.changed.load(std::sync::atomic::Ordering::Relaxed)
    }
}

/// Identity changes on a write. An old alias can never attach its evidence
/// to a subsequently installed value, even when the binding name is reused.
#[derive(Clone, Debug, Default)]
struct RecordPlace {
    id: Option<u64>,
    /// Lexical slot observed by path conditions, stable across replacement of its value.
    flow_id: Option<u64>,
    loan_region: Option<usize>,
    /// The address lent to this invocation expires on return. A copied value
    /// from the input still carries the caller's independent payload bound.
    scoped_input_payload: Option<u64>,
    mutable: bool,
    /// Private immutable callable slot that bounds a captured exclusive loan.
    /// Invoking its contents may write into the environment, not this slot.
    copied_callable: bool,
    projection: Option<Span>,
    reference: Option<ReferenceOrigin>,
    /// Binding identity of the other half of the same exclusive slice split.
    split_sibling: Option<u64>,
    /// The scope keeps the loan active. This evidence only prevents
    /// destructuring the same value from acquiring it a second time.
    literal_loans: Maybe<Shared<List<LiteralLoan>>>,
    /// Origins inserted after construction into a proved owned storage slot.
    /// The existing binding still owns its original incoming loan identity.
    inserted_origins: List<crate::ty::RecordReceiver>,
    /// Each path identifies an inline subplace whose previous stored loans
    /// no longer describe its payload. An empty path covers the entire binding.
    unverified_writes: UnverifiedWrites,
    observed_writes: Option<Shared<ReceiverPayloadWrites>>,
}

impl RecordPlace {
    /// A store into a reference slot can replace the reference itself.
    /// Its previous referent remains a candidate on paths that skip the store.
    fn may_replace_reference(&mut self) {
        self.split_sibling = None;
        self.literal_loans = None;
        if let Some(ReferenceOrigin::OwnedRecord { fields, .. }) = &self.reference {
            for field in fields.values() {
                field.invalidate_address();
            }
        }
        if let Some(ReferenceOrigin::Exact(origin) | ReferenceOrigin::Interior(origin)) = &self.reference {
            self.reference = Some(ReferenceOrigin::Candidates(Box::new([origin.clone()])));
        } else if let Some(ReferenceOrigin::BorrowBounds(origins)) = &self.reference {
            self.reference = Some(ReferenceOrigin::Candidates(origins.clone()));
        }
    }

    fn identity(&mut self) -> Option<u64> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        if let Some(id) = self.id {
            return Some(id);
        }
        let id = NEXT
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .ok()?;
        self.id = Some(id);
        Some(id)
    }
}

/// Type environment maps variables to type schemes.
///
/// This supports lexical scoping through a chain of environments.
/// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Module awareness for type resolution
///
/// PERF NOTE: Uses Box for parent. The child() method still clones, but
/// push_scope/pop_scope provide zero-copy scope management for the common
/// case of lexical scoping. Use push_scope/pop_scope when possible.
#[derive(Debug, Clone)]
pub struct TypeEnv {
    /// Current scope bindings
    bindings: CowIndexMap<Text, TypeScheme>,
    /// Sparse lexical record places. A mutable binding cannot acquire a stable
    /// projection identity. Immutable bindings receive one on their first use.
    record_places: Map<Text, RecordPlace>,
    expression_temporaries: Set<u64>,
    /// Declaration-owned type parameters mirrored into the value namespace.
    type_parameter_mirrors: Set<Text>,
    /// Roles supplied by the declaration that installed a binding. In
    /// particular, a root value cannot be identified from its type scheme.
    declared_values: CowSet<Text>,
    constant_values: CowSet<Text>,
    meta_parameter_values: Set<Text>,
    /// The declaration telescope survives same-scope runtime value shadowing.
    meta_parameters: Map<Text, Type>,
    /// Transparent immutable `let` bindings lowered to `EqTerm` for dependent
    /// equality / HoTT proof elaboration in the current lexical scope.
    eq_term_bindings: Map<Text, crate::ty::EqTerm>,
    /// Parent environment (for nested scopes)
    parent: Option<Box<TypeEnv>>,
    /// This expression block executes on the parent's current path. Branch,
    /// loop and callable scopes are barriers to definite overwrite facts.
    origins_dominate_parent: bool,
    /// Type parameters in scope with their bounds
    /// Generic bounds tracking: type parameters carry protocol constraints (e.g., T: Ord) that are checked at instantiation sites
    type_params: Map<Text, TypeParam>,
    /// Current module context (Maybe for backward compatibility)
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Track current module during type checking
    current_module: Maybe<ModuleId>,
    /// Universe context for dependent type checking
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter — Universe hierarchy tracking
    universe_ctx: UniverseContext,
}

impl TypeEnv {
    /// Create a new empty environment
    pub fn new() -> Self {
        Self {
            bindings: CowIndexMap::new(),
            record_places: Map::new(),
            expression_temporaries: Set::new(),
            type_parameter_mirrors: Set::new(),
            declared_values: CowSet::new(),
            constant_values: CowSet::new(),
            meta_parameter_values: Set::new(),
            meta_parameters: Map::new(),
            eq_term_bindings: Map::new(),
            parent: None,
            origins_dominate_parent: false,
            type_params: Map::new(),
            current_module: Maybe::None,
            universe_ctx: UniverseContext::new(),
        }
    }

    /// Create a child environment (nested scope)
    ///
    /// NOTE: This clones the current environment. For better performance,
    /// use push_scope/pop_scope which avoids cloning.
    pub fn child(&self) -> Self {
        Self {
            bindings: CowIndexMap::new(),
            record_places: Map::new(),
            expression_temporaries: Set::new(),
            type_parameter_mirrors: Set::new(),
            declared_values: CowSet::new(),
            constant_values: CowSet::new(),
            meta_parameter_values: Set::new(),
            meta_parameters: Map::new(),
            eq_term_bindings: Map::new(),
            parent: Some(Box::new(self.clone())),
            origins_dominate_parent: false,
            type_params: Map::new(),
            current_module: self.current_module, // Inherit module context
            universe_ctx: self.universe_ctx.clone(), // Inherit universe context
        }
    }

    /// Push a new scope (mutates the current environment to have a new child scope)
    ///
    /// PERF: This is the efficient way to create nested scopes - no cloning!
    /// The current environment is moved into parent, not cloned.
    /// Inherits current_module and universe_ctx like child() does.
    pub fn push_scope(&mut self) {
        let current_module = self.current_module;
        let universe_ctx = self.universe_ctx.clone();
        let old = std::mem::take(self);
        self.parent = Some(Box::new(old));
        self.current_module = current_module;
        self.universe_ctx = universe_ctx;
    }

    /// Save a lexical boundary without cloning away declarations loaded later.
    pub(crate) fn scope_depth(&self) -> usize {
        let mut depth = 0;
        let mut current = self;
        while let Some(parent) = current.parent.as_deref() {
            depth += 1;
            current = parent;
        }
        depth
    }

    pub(crate) fn binding_scope_depth(&self, name: &Text) -> Option<usize> {
        let mut depth = self.scope_depth();
        let mut scope = self;
        loop {
            if scope.bindings.contains_key(name) { return Some(depth); }
            scope = scope.parent.as_deref()?;
            depth = depth.checked_sub(1)?;
        }
    }

    pub(crate) fn mark_origins_dominate_parent(&mut self) {
        self.origins_dominate_parent = true;
    }

    /// Unwind an aborted body while keeping mutations to its outer/root scopes.
    pub(crate) fn restore_scope_depth(&mut self, depth: usize) {
        let current = self.scope_depth();
        assert!(current >= depth, "body checker escaped its lexical boundary");
        for _ in depth..current {
            self.pop_scope();
        }
    }

    /// Pop the current scope and restore the parent
    ///
    /// PERF: Zero-copy restoration of parent scope.
    pub fn pop_scope(&mut self) {
        if let Some(parent) = self.parent.take() {
            *self = *parent;
        }
    }

    /// Record a transparent immutable `let` binding's lowered `EqTerm` in the
    /// current lexical scope.
    pub(crate) fn insert_eq_term_binding(&mut self, name: Text, term: crate::ty::EqTerm) {
        self.eq_term_bindings.insert(name, term);
    }

    /// Fast-path check: true when any enclosing lexical scope has recorded an
    /// `EqTerm` binding.
    pub(crate) fn has_eq_term_bindings(&self) -> bool {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if !env.eq_term_bindings.is_empty() {
                return true;
            }
            scope = env.parent.as_deref();
        }
        false
    }

    /// Look up the nearest lexical `EqTerm` binding for `name`, stopping if an
    /// inner scope shadows `name` with a non-transparent binding (e.g. a
    /// closure parameter or mutable local).
    pub(crate) fn lookup_eq_term_binding(&self, name: &Text) -> Option<&crate::ty::EqTerm> {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some(term) = env.eq_term_bindings.get(name) {
                return Some(term);
            }
            if env.bindings.contains_key(name.as_str()) {
                return None;
            }
            scope = env.parent.as_deref();
        }
        None
    }

    /// Every binding name visible in this environment, including parent scopes.
    /// This read-only inventory carries no builtin provenance.
    pub fn binding_names(&self) -> Vec<Text> {
        let mut out = Vec::new();
        let mut cur = Some(self);
        while let Some(env) = cur {
            out.extend(env.bindings.keys().cloned());
            cur = env.parent.as_deref();
        }
        out
    }

    /// Set the current module context
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports
    pub fn set_current_module(&mut self, module_id: ModuleId) {
        self.current_module = Maybe::Some(module_id);
    }

    /// Get the current module context
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports
    pub fn current_module(&self) -> Maybe<ModuleId> {
        self.current_module
    }

    /// Insert a binding in the current scope
    pub fn insert(&mut self, name: impl Into<Text>, scheme: TypeScheme) {
        let name_text: Text = name.into();
        self.record_places.remove(&name_text);
        self.type_parameter_mirrors.remove(&name_text);
        self.declared_values.remove(&name_text);
        self.constant_values.remove(&name_text);
        self.meta_parameter_values.remove(&name_text);
        self.bindings.insert(name_text, scheme);
    }

    /// Install a binding with the role of its actual source/metadata declaration.
    /// Replacing it through ordinary insertion deliberately discards that role.
    pub fn insert_value(&mut self, name: impl Into<Text>, scheme: TypeScheme) {
        let name = name.into();
        self.insert(name.clone(), scheme);
        self.declared_values.insert(name);
    }

    /// Constant provenance follows the actual lexical declaration, never its
    /// scalar type. Ordinary insertions revoke it when a runtime value shadows.
    pub(crate) fn insert_constant(&mut self, name: impl Into<Text>, scheme: TypeScheme) {
        let name = name.into();
        self.insert_value(name.clone(), scheme);
        self.constant_values.insert(name);
    }

    pub(crate) fn insert_meta_parameter(&mut self, name: impl Into<Text>, scheme: TypeScheme) {
        let name = name.into();
        self.meta_parameters.insert(name.clone(), scheme.ty.clone());
        self.insert_value(name.clone(), scheme);
        self.meta_parameter_values.insert(name);
    }

    /// Compare against the exact installed declaration parameter. Before its
    /// value scope is entered (signature elaboration), outer homonyms cannot
    /// shadow the new binder. In its body, the nearest value binding decides.
    pub(crate) fn shadows_meta_parameter(&self, name: &str, parameter: &Type) -> bool {
        let key = Text::from(name);
        let mut scope = Some(self);
        let mut nearest = None;
        let mut depth = 0;
        while let Some(env) = scope {
            if nearest.is_none() && env.bindings.contains_key(&key) {
                nearest = Some((depth, env.meta_parameter_values.contains(&key)));
            }
            if env.meta_parameters.get(&key) == Some(parameter) {
                return nearest != Some((depth, true));
            }
            depth += 1;
            scope = env.parent.as_deref();
        }
        false
    }

    /// Bare local names unavailable to constant evaluation. Stop at each nearest
    /// binding; declaration-owned globals and qualified module paths are separate.
    pub(crate) fn unavailable_constant_names(&self) -> Set<Text> {
        let mut seen = Set::new();
        let mut unavailable = Set::new();
        let mut scope = self;
        while let Some(parent) = scope.parent.as_deref() {
            for name in scope.bindings.keys() {
                if seen.insert(name.clone()) && !scope.constant_values.contains(name) {
                    unavailable.insert(name.clone());
                }
            }
            scope = parent;
        }
        unavailable
    }

    /// Rebind an existing name without inventing or discarding its declaration
    /// role. The nearest source binding supplies both the scheme and provenance.
    pub fn insert_binding_alias(&mut self, alias: impl Into<Text>, original: &str) -> bool {
        let original = Text::from(original);
        let mut scope = Some(&*self);
        let binding = loop {
            let Some(env) = scope else {
                return false;
            };
            if let Some(scheme) = env.bindings.get(&original) {
                break (
                    scheme.clone(),
                    env.declared_values.contains(&original),
                    env.type_parameter_mirrors.contains(&original),
                    env.constant_values.contains(&original),
                    env.meta_parameter_values.contains(&original),
                );
            }
            scope = env.parent.as_deref();
        };
        let alias = alias.into();
        self.insert(alias.clone(), binding.0);
        if binding.1 {
            self.declared_values.insert(alias.clone());
        }
        if binding.2 {
            self.type_parameter_mirrors.insert(alias.clone());
        }
        if binding.3 {
            self.constant_values.insert(alias.clone());
        }
        if binding.4 {
            self.meta_parameter_values.insert(alias);
        }
        true
    }

    /// Publish a declared type parameter in the expression environment.
    /// Ordinary value insertion always clears this role, even for the same type.
    pub fn insert_type_parameter_mirror(&mut self, name: impl Into<Text>, scheme: TypeScheme) {
        let name = name.into();
        self.insert(name.clone(), scheme);
        self.type_parameter_mirrors.insert(name);
    }

    /// Insert a binding in the ROOT (module-level) scope, surviving
    /// every `pop_scope` between here and the top.
    ///
    /// T0716 — lazy stdlib registration runs WHEREVER inference first
    /// touches a type, which is frequently inside a temporary rib
    /// (`push_scope`-ed block/function body).  A module-level fact
    /// written with plain `insert` then dies with that rib: measured,
    /// `Maybe` claimed the bare `None` unit-ctor first (correct
    /// declaration order), the rib popped, and `GPUBackend`'s later
    /// claim — from a longer-lived scope — repopulated the name, so
    /// `let x = None;` silently typed as the GPU Backend variant.
    /// Stdlib registration facts are module-level BY NATURE; they
    /// belong to the root rib regardless of where laziness fired.
    pub fn insert_root(&mut self, name: impl Into<Text>, scheme: TypeScheme) {
        let name_text: Text = name.into();
        let mut env: &mut Self = self;
        while let Some(parent) = env.parent.as_deref_mut() {
            env = parent;
        }
        env.record_places.remove(&name_text);
        env.type_parameter_mirrors.remove(&name_text);
        env.declared_values.remove(&name_text);
        env.constant_values.remove(&name_text);
        env.meta_parameter_values.remove(&name_text);
        env.bindings.insert(name_text, scheme);
    }

    /// Insert a monomorphic type
    pub fn insert_mono(&mut self, name: impl Into<Text>, ty: Type) {
        self.insert(name, TypeScheme::mono(ty));
    }

    pub(crate) fn refine_callable_contract(
        &mut self,
        name: &str,
        owner: &Text,
        declaration: &verum_ast::FunctionDecl,
        checked: &Type,
    ) {
        let mut scope = self;
        loop {
            if let Some(scheme) = scope.bindings.get_mut(name) {
                scheme.refine_callable_contract(owner, declaration, checked);
                return;
            }
            let Some(parent) = scope.parent.as_deref_mut() else { return; };
            scope = parent;
        }
    }

    /// Remove a binding from the current scope (only).
    ///
    /// Does NOT reach into parent scopes — caller discipline: only use
    /// this to evict a binding owned by the current scope (e.g. a stdlib
    /// variant-constructor that a user type declaration should shadow).
    /// Returns `true` if a binding with `name` was present and removed.
    pub fn remove(&mut self, name: &str) -> bool {
        let name = Text::from(name);
        self.record_places.remove(&name);
        self.type_parameter_mirrors.remove(&name);
        self.declared_values.remove(&name);
        self.constant_values.remove(&name);
        self.meta_parameter_values.remove(&name);
        self.bindings.shift_remove(&name).is_some()
    }

    pub(crate) fn mark_mutable_place(&mut self, name: &str) {
        self.record_places.entry(name.into()).or_default().mutable = true;
    }

    pub(crate) fn binding_place_is_mutable(&mut self, name: &str) -> bool {
        self.local_record_place(name).is_some_and(|place| place.mutable)
    }

    pub(crate) fn mark_copied_callable(&mut self, name: &str) {
        if let Some(place) = self.local_record_place(name) {
            place.copied_callable = true;
        }
    }

    pub(crate) fn is_copied_callable_slot(&self, id: u64) -> bool {
        std::iter::successors(Some(self), |env| env.parent.as_deref()).any(|env|
            env.record_places.values().any(|place| place.copied_callable && place.id == Some(id)))
    }

    pub(crate) fn set_reference_origin(&mut self, name: &str, source: ReferenceOrigin) {
        self.set_stored_origin(name, source, List::new());
    }

    pub(crate) fn set_stored_origin(
        &mut self, name: &str, source: ReferenceOrigin, loans: List<LiteralLoan>,
    ) {
        let place = self.record_places.entry(name.into()).or_default();
        place.reference = Some(source);
        place.literal_loans = (!loans.is_empty()).then(|| Shared::new(loans));
    }

    pub(crate) fn literal_loans(&mut self, name: &str) -> Maybe<Shared<List<LiteralLoan>>> {
        let place = self.local_record_place(name)?;
        if !place.unverified_writes.is_empty() { return None; }
        place.literal_loans.clone()
    }

    pub(crate) fn scope_parameter_borrow(&mut self, name: &Text) -> Option<()> {
        let place = self.record_places.get_mut(name)?;
        if !matches!(place.reference, Some(ReferenceOrigin::Parameter(_))) { return None; }
        let binding = place.identity()?;
        let region = place.loan_region;
        let payload = self.input_payload_identity(binding, region)?;
        self.record_places.get_mut(name)?.scoped_input_payload = Some(payload);
        Some(())
    }

    pub(crate) fn scoped_input_address(&self, binding: u64) -> Option<&Text> {
        std::iter::successors(Some(self), |scope| scope.parent.as_deref())
            .flat_map(|scope| scope.record_places.iter())
            .find(|(_, place)| place.id == Some(binding))
            .and_then(|(name, place)| place.scoped_input_payload.map(|_| name))
    }

    pub(crate) fn pair_split_slices(&mut self, left: &Text, right: &Text) {
        let Some(a) = self.record_places.get_mut(left).and_then(RecordPlace::identity) else { return };
        let Some(b) = self.record_places.get_mut(right).and_then(RecordPlace::identity) else { return };
        if a != b {
            self.record_places.get_mut(left).unwrap().split_sibling = Some(b);
            self.record_places.get_mut(right).unwrap().split_sibling = Some(a);
        }
    }

    pub(crate) fn split_slice_identity(&mut self, name: &Text) -> Option<(u64, u64)> {
        let place = self.local_record_place(name)?;
        Some((place.id?, place.split_sibling?))
    }

    pub(crate) fn raw_address_origins(&mut self, name: &str) -> Option<List<crate::ty::RecordReceiver>> {
        let ReferenceOrigin::RawAddress(targets) = self.local_record_place(name)?.reference.as_ref()? else {
            return None;
        };
        Some(List::from(targets.as_ref()))
    }

    pub(crate) fn set_binding_loan_region(&mut self, name: &str, region: usize) {
        self.record_places.entry(name.into()).or_default().loan_region = Some(region);
    }

    /// An implicit borrow materializes a value for this expression. Its
    /// address expires independently of any references copied into the value.
    pub(crate) fn borrowed_temporary(
        &mut self, region: usize, payload: Option<ReferenceOrigin>,
    ) -> Option<crate::ty::RecordReceiver> {
        let mut place = RecordPlace {
            loan_region: Some(region), reference: payload,
            ..Default::default()
        };
        let source = crate::ty::RecordReceiver { binding: place.identity()?, fields: List::new() };
        if place.reference.is_none() {
            // Missing payload evidence cannot authorize taking a reference out.
            place.reference = Some(ReferenceOrigin::Candidates(Box::new([source.clone()])));
        }
        self.record_places.insert(format!("<temporary {}>", source.binding).into(), place);
        self.expression_temporaries.insert(source.binding);
        Some(source)
    }

    pub(crate) fn has_expression_temporaries(&self) -> bool { !self.expression_temporaries.is_empty() }

    pub(crate) fn is_expression_temporary(&self, id: u64, current_scope_only: bool) -> bool {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if env.expression_temporaries.contains(&id) { return true; }
            if current_scope_only { break; }
            scope = env.parent.as_deref();
        }
        false
    }

    pub(crate) fn binding_loan_region(&mut self, name: &str) -> Option<usize> {
        self.local_record_place(name)?.loan_region
    }

    pub(crate) fn storage_loan_region(&self, id: u64) -> Option<usize> {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some(place) = env.record_places.values().find(|place| place.id == Some(id)) {
                return place.loan_region;
            }
            scope = env.parent.as_deref();
        }
        None
    }

    pub(crate) fn storage_binding_type(&self, id: u64) -> Option<Type> {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some((name, _)) = env.record_places.iter().find(|(_, place)| place.id == Some(id))
            {
                if let Some(scheme) = env.bindings.get(name) {
                    return Some(scheme.ty.clone());
                }
            }
            scope = env.parent.as_deref();
        }
        None
    }

    pub(crate) fn incoming_referent_parameter(&self, id: u64) -> Option<Span> {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some(place) = env.record_places.values().find(|place| place.id == Some(id)) {
                return match place.reference {
                    Some(ReferenceOrigin::Parameter(span)) => Some(span),
                    _ => None,
                };
            }
            scope = env.parent.as_deref();
        }
        None
    }

    pub(crate) fn is_incoming_referent(&self, id: u64) -> bool {
        self.incoming_referent_parameter(id).is_some()
    }

    pub(crate) fn observe_receiver_writes(&mut self, parameter: Span, writes: Shared<ReceiverPayloadWrites>) {
        if let Some(place) = self.local_record_place("self")
            && matches!(place.reference, Some(ReferenceOrigin::Parameter(span)) if span == parameter)
            && place.identity().is_some()
        {
            writes.attached.store(true, std::sync::atomic::Ordering::Relaxed);
            place.observed_writes = Some(writes);
        }
    }

    /// Bounds of a shared reference copied out of an incoming value. These
    /// constrain its lifetime without identifying the address to write.
    pub(crate) fn copied_input_payload_bounds(
        &mut self, place: &crate::ty::RecordReceiver,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        if !place.fields.is_empty() { return None; }
        let (_, binding) = self.loan_input_source(place.binding)?;
        if binding == place.binding || !self.storage_has_payload_origins(binding) {
            return None;
        }
        self.exchanged_value_origins(&crate::ty::RecordReceiver { binding, fields: List::new() })
    }

    /// Assignments may run conditionally or zero times in a loop. Retain every
    /// possible origin in the destination's owning scope, including its old value.
    /// When both the existing place and the assigned value carry complete payload
    /// origins without unverified writes, their union remains a complete payload.
    pub(crate) fn assign_reference_origins(
        &mut self, name: &str, sources: &[crate::ty::RecordReceiver], complete: bool,
    ) {
        let mut candidates = self.reference_candidates(name);
        for source in sources {
            if !candidates.contains(source) { candidates.push(source.clone()); }
        }
        if let Some(place) = self.local_record_place(name) {
            let keep_complete = complete
                && place.unverified_writes.is_empty()
                && matches!(place.reference, Some(ReferenceOrigin::OwnedPayload(_)));
            place.reference = Some(if keep_complete {
                ReferenceOrigin::OwnedPayload(candidates.into_boxed_slice())
            } else {
                ReferenceOrigin::Candidates(candidates.into_boxed_slice())
            });
        }
    }

    fn local_record_place(&mut self, name: &str) -> Option<&mut RecordPlace> {
        let key = Text::from(name);
        let mut scope = self;
        while scope.parent.is_some() {
            if scope.bindings.contains_key(&key) {
                if scope.type_parameter_mirrors.contains(&key) {
                    return None;
                }
                return Some(scope.record_places.entry(key).or_default());
            }
            scope = scope.parent.as_deref_mut()?;
        }
        None
    }

    pub(crate) fn flow_binding(&mut self, name: &Text) -> Option<u64> {
        let mut scope = self;
        loop {
            if scope.bindings.contains_key(name) {
                if scope.type_parameter_mirrors.contains(name)
                    || (scope.parent.is_none() && !scope.constant_values.contains(name))
                {
                    return None;
                }
                let place = scope.record_places.entry(name.clone()).or_default();
                if place.flow_id.is_none() {
                    place.flow_id = place.identity();
                }
                return place.flow_id;
            }
            scope = scope.parent.as_deref_mut()?;
        }
    }

    pub(crate) fn visible_flow_id(&self, name: &Text) -> Option<u64> {
        let mut scope = self;
        loop {
            if scope.bindings.contains_key(name) {
                return scope.record_places.get(name)?.flow_id;
            }
            scope = scope.parent.as_deref()?;
        }
    }

    pub(crate) fn check_record_place_write(
        &mut self,
        name: &str,
        invalidate_binding: bool,
    ) -> Result<(), Span> {
        if let Some(place) = self.local_record_place(name) {
            if let Some(origin) = place.projection {
                return Err(origin);
            }
            if invalidate_binding {
                *place = RecordPlace {
                    mutable: true,
                    flow_id: place.flow_id,
                    loan_region: place.loan_region,
                    ..Default::default()
                };
            }
        }
        Ok(())
    }

    /// Borrow formation reserves the current storage identity without claiming
    /// a witness. Only projection pins it; rebinding invalidates unused identities.
    pub(crate) fn record_source(
        &mut self,
        name: &str,
        reference: bool,
    ) -> Option<crate::ty::RecordReceiver> {
        let place = self.local_record_place(name)?;
        if reference {
            match place.reference.as_ref()? {
                ReferenceOrigin::Exact(source) => return Some(source.clone()),
                ReferenceOrigin::InputPayload(_) | ReferenceOrigin::Interior(_) | ReferenceOrigin::RawAddress(_) | ReferenceOrigin::Candidates(_) | ReferenceOrigin::BorrowBounds(_) | ReferenceOrigin::OwnedPayload(_)
                | ReferenceOrigin::OwnedRecord { .. } => return None,
                ReferenceOrigin::Parameter(_) => {}
            }
        }
        Some(crate::ty::RecordReceiver {
            binding: place.identity()?,
            fields: List::new(),
        })
    }

    pub(crate) fn reference_candidates(&mut self, name: &str) -> List<crate::ty::RecordReceiver> {
        let Some(place) = self.local_record_place(name) else {
            return List::new();
        };
        if !matches!(
            place.reference,
            Some(ReferenceOrigin::Parameter(_) | ReferenceOrigin::Exact(_))
        ) {
            let mut origins = match &place.reference {
                Some(ReferenceOrigin::Interior(storage)) => List::from_single(storage.clone()),
                Some(
                    ReferenceOrigin::Candidates(inputs) | ReferenceOrigin::BorrowBounds(inputs) | ReferenceOrigin::OwnedPayload(inputs),
                ) => List::from(inputs.as_ref()),
                Some(ReferenceOrigin::OwnedRecord { origins, .. }) => origins.clone(),
                _ => List::new(),
            };
            for origin in &place.inserted_origins {
                if !origins.contains(origin) {
                    origins.push(origin.clone());
                }
            }
            return origins;
        }
        self.record_source(name, true).into_iter().collect()
    }

    /// A complete assignment in the binding's own lexical block dominates
    /// subsequent reads. A nested branch or loop retains the incoming state.
    pub(crate) fn replace_current_binding_origins(
        &mut self,
        name: &str,
        sources: &[crate::ty::RecordReceiver],
        complete: bool,
        loans: List<LiteralLoan>,
    ) -> bool {
        let mut scope = self;
        loop {
            if scope.bindings.contains_key(name) {
                let place = scope.record_places.entry(name.into()).or_default();
                place.reference = Some(if complete { ReferenceOrigin::OwnedPayload(sources.into()) }
                    else { ReferenceOrigin::Candidates(sources.into()) });
                place.literal_loans = (!loans.is_empty()).then(|| Shared::new(loans));
                place.inserted_origins.clear();
                place.unverified_writes = UnverifiedWrites::default();
                return true;
            }
            if !scope.origins_dominate_parent { return false; }
            let Some(parent) = scope.parent.as_deref_mut() else { return false; };
            scope = parent;
        }
    }

    /// A bounded mutation can exchange the old contents of inline fields.
    /// Preserve their union, and discard exact addresses on every flow path.
    pub(crate) fn preserve_scoped_receiver_bounds(&mut self, destination: &crate::ty::RecordReceiver) -> bool {
        let Some(old) = self.exchanged_place_origins(destination, true) else { return false };
        if destination.fields.is_empty() {
            let owner = std::iter::successors(Some(&*self), |scope| scope.parent.as_deref())
                .flat_map(|scope| scope.record_places.values()).find(|place| place.id == Some(destination.binding));
            if let Some(ReferenceOrigin::OwnedRecord { fields, .. }) = owner.and_then(|place| place.reference.as_ref()) {
                for field in fields.values() { field.forget_separate_bounds(); }
            }
        }
        self.insert_owned_slot_origins(destination, &old)
    }

    pub(crate) fn insert_owned_slot_origins(
        &mut self,
        destination: &crate::ty::RecordReceiver,
        incoming: &[crate::ty::RecordReceiver],
    ) -> bool {
        let mut scope = &mut *self;
        let observed = loop {
            if let Some(place) = scope.record_places.values_mut()
                .find(|place| place.id == Some(destination.binding))
            {
                if destination.fields.is_empty() { place.may_replace_reference(); }
                if let Some(ReferenceOrigin::OwnedRecord { origins, fields }) = &mut place.reference
                    && let Some(field) = destination.fields.first().and_then(|field| fields.get_mut(field))
                {
                    field.invalidate_address();
                    for origin in incoming {
                        if !field.origins.contains(origin) { field.origins.push(origin.clone()); }
                        if !origins.contains(origin) { origins.push(origin.clone()); }
                    }
                } else {
                    for origin in incoming {
                        if !place.inserted_origins.contains(origin) {
                            place.inserted_origins.push(origin.clone());
                        }
                    }
                }
                break place.observed_writes.as_ref().map(Shared::clone);
            }
            scope = match scope.parent.as_deref_mut() {
                Some(parent) => parent,
                None => return false,
            };
        };
        // A reborrow of the receiver's own slot would become a new loan in
        // the sum. Only bounds of the previous contents may be retained.
        if let Some(writes) = observed
            && !incoming.iter().all(|origin| origin.binding != destination.binding
                && self.loan_input_source(origin.binding).is_some_and(|(_, input)| input == destination.binding))
        {
            writes.changed();
        }
        true
    }

    pub(crate) fn binding_has_payload_origins(&mut self, name: &str) -> bool {
        self.local_record_place(name).is_some_and(|place| {
            place.unverified_writes.is_empty()
                && matches!(place.reference, Some(ReferenceOrigin::BorrowBounds(_) | ReferenceOrigin::OwnedPayload(_) | ReferenceOrigin::OwnedRecord { .. }))
        })
    }

    pub(crate) fn interior_borrow_storage(&mut self, name: &str) -> Option<crate::ty::RecordReceiver> {
        let place = self.local_record_place(name)?;
        let Some(ReferenceOrigin::Interior(storage)) = &place.reference else { return None; };
        place.unverified_writes.is_empty().then(|| storage.clone())
    }

    pub(crate) fn exact_stored_field(
        &mut self, name: &str, field: &Text,
    ) -> Option<crate::ty::RecordReceiver> {
        let place = self.local_record_place(name)?;
        if place.unverified_writes.overlapping(std::slice::from_ref(field)).is_some() {
            return None;
        }
        let ReferenceOrigin::OwnedRecord { fields, .. } = place.reference.as_ref()? else { return None; };
        fields.get(field)?.referent().cloned()
    }

    pub(crate) fn storage_has_payload_origins(&self, binding: u64) -> bool {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some(place) = env
                .record_places
                .values()
                .find(|place| place.id == Some(binding))
            {
                return matches!(
                    place.reference,
                    Some(
                        ReferenceOrigin::OwnedPayload(_)
                            | ReferenceOrigin::OwnedRecord { .. }
                            | ReferenceOrigin::Parameter(_)
                            | ReferenceOrigin::InputPayload(_)
                            | ReferenceOrigin::Exact(_)
                    )
                ) && place.unverified_writes.is_empty();
            }
            scope = env.parent.as_deref();
        }
        false
    }

    /// Accumulate writes on a reachable predecessor, excluding bindings local
    /// to its pattern guards. Clean bindings and the module scope cost no copies.
    pub(crate) fn collect_branch_payload_writes(&self, skip: usize, into: &mut BranchPayloadWrites) {
        let scopes = std::iter::successors(Some(self), |env| env.parent.as_deref());
        for (depth, env) in scopes.skip(skip).take_while(|env| env.parent.is_some()).enumerate() {
            for (name, place) in &env.record_places {
                if !place.unverified_writes.is_empty() {
                    into.0.entry(depth).or_default().entry(name.clone()).or_default()
                        .merge(&place.unverified_writes);
                }
            }
        }
    }

    pub(crate) fn restore_branch_payload_writes(&mut self, mut state: BranchPayloadWrites) {
        let mut env = self;
        let mut depth = 0;
        while env.parent.is_some() {
            let mut writes = state.0.remove(&depth).unwrap_or_default();
            for (name, place) in &mut env.record_places {
                place.unverified_writes = writes.remove(name).unwrap_or_default();
            }
            env = env.parent.as_deref_mut().expect("lexical parent");
            depth += 1;
        }
    }

    pub(crate) fn invalidate_payload_origins(
        &mut self,
        destination: &crate::ty::RecordReceiver,
        inline_fields: &[Text],
        span: Span,
    ) {
        let mut scope = self;
        loop {
            if let Some(place) = scope.record_places.values_mut()
                .find(|place| place.id == Some(destination.binding))
            {
                if destination.fields.is_empty() {
                    place.may_replace_reference();
                }
                if let Some(ReferenceOrigin::OwnedRecord { fields, .. }) = &place.reference {
                    if let Some(first) = inline_fields.first() {
                        if let Some(field) = fields.get(first) {
                            field.invalidate_address();
                        }
                    } else {
                        for field in fields.values() {
                            field.invalidate_address();
                        }
                    }
                }
                if let Some(writes) = &place.observed_writes { writes.changed(); }
                place.unverified_writes.insert(inline_fields, span);
                return;
            }
            let Some(parent) = scope.parent.as_deref_mut() else { return; };
            scope = parent;
        }
    }

    /// An unknown incoming environment may alias incoming referents. It cannot
    /// name a fresh local slot merely because that slot is in lexical scope.
    /// Explicit arguments and known captures are invalidated by their actual
    /// origins separately, including payloads of copied owned arguments.
    pub(crate) fn invalidate_unknown_referent_write(
        &mut self, span: Span, bounds: Option<IndirectWriteBounds<'_>>,
    ) {
        let mut scope = self;
        while scope.parent.is_some() {
            for (name, place) in &mut scope.record_places {
                if matches!(place.reference, Some(ReferenceOrigin::Parameter(_))) {
                    if let Some(writes) = &place.observed_writes { writes.changed(); }
                    if let Some(bounds) = bounds && scope.bindings.get(name).is_some_and(|scheme|
                        matches!(scheme.ty, Type::Reference { mutable, .. }
                            if !mutable || matches!(bounds, IndirectWriteBounds::Consumed(_))))
                    {
                        for origin in bounds.origins() {
                            if place.id != Some(origin.binding) && !place.inserted_origins.contains(origin) {
                                place.inserted_origins.push(origin.clone());
                            }
                        }
                    } else {
                        place.unverified_writes.indirect.get_or_insert(span);
                    }
                }
            }
            scope = scope.parent.as_deref_mut().expect("lexical parent");
        }
    }

    /// An explicitly passed opaque raw address may also point into a local.
    pub(crate) fn invalidate_unknown_raw_write(&mut self, span: Span) {
        let mut scope = self;
        while scope.parent.is_some() {
            for place in scope.record_places.values_mut() {
                if matches!(place.reference, Some(ReferenceOrigin::Parameter(_) | ReferenceOrigin::Exact(_) | ReferenceOrigin::Interior(_)
                    | ReferenceOrigin::Candidates(_) | ReferenceOrigin::BorrowBounds(_) | ReferenceOrigin::OwnedPayload(_) | ReferenceOrigin::OwnedRecord { .. })) {
                    place.may_replace_reference();
                    if let Some(writes) = &place.observed_writes { writes.changed(); }
                    place.unverified_writes.insert(&[], span);
                }
            }
            scope = scope.parent.as_deref_mut().expect("lexical parent");
        }
    }

    pub(crate) fn only_indirect_write(&self, source: &crate::ty::RecordReceiver) -> bool {
        self.payload_writes(source.binding).is_some_and(|writes|
            writes.indirect.is_some() && writes.direct_overlap(&source.fields).is_none())
    }

    pub(crate) fn unverified_payload_write(&self, source: &crate::ty::RecordReceiver) -> Option<Span> {
        self.payload_writes(source.binding)?.overlapping(&source.fields)
    }

    fn payload_writes(&self, binding: u64) -> Option<&UnverifiedWrites> {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some(place) = env.record_places.values().find(|place| place.id == Some(binding)) {
                return Some(&place.unverified_writes);
            }
            scope = env.parent.as_deref();
        }
        None
    }

    /// Reading a referent copies its stored loans, independently of the loan
    /// of the slot containing it. Resolve the exact live identity so a shadowed
    /// binding cannot supply a different value's origins.
    pub(crate) fn referent_value_origins(
        &self,
        source: &crate::ty::RecordReceiver,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        self.stored_value_origins(source, StoredRead::Referent)
    }

    /// A typed exchange transfers the previous value. Its pre-existing loans
    /// originate in the caller, but they do not borrow the input slot itself.
    /// Keep a distinct lifetime bound for this input and all loans inserted
    /// since it arrived. A projected slot may still depend on sibling storage.
    pub(crate) fn exchanged_value_origins(
        &mut self, source: &crate::ty::RecordReceiver,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        self.exchanged_place_origins(source, source.fields.is_empty())
    }

    pub(crate) fn exchanged_place_origins(
        &mut self, source: &crate::ty::RecordReceiver, complete_input: bool,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        let mut scope = self;
        loop {
            let input = scope.record_places.values().find(|place| place.id == Some(source.binding))
                .map(|place| (
                    matches!(place.reference, Some(ReferenceOrigin::Parameter(_))),
                    matches!(place.reference, Some(ReferenceOrigin::InputPayload(_))),
                    place.loan_region,
                ));
            if let Some((is_input, is_input_payload, region)) = input {
                if is_input_payload {
                    return Some(List::from_single(source.clone()));
                }
                if !is_input || !complete_input {
                    return scope.referent_value_origins(source);
                }
                let read = StoredRead::Exchanged(scope.input_payload_identity(source.binding, region)?);
                return scope.stored_value_origins(source, read);
            }
            scope = scope.parent.as_deref_mut()?;
        }
    }

    fn input_payload_identity(&mut self, binding: u64, region: Option<usize>) -> Option<u64> {
        let key = format!("<input payload {binding}>").into();
        self.record_places.entry(key).or_insert_with(|| RecordPlace {
            loan_region: region,
            reference: Some(ReferenceOrigin::InputPayload(binding)),
            ..Default::default()
        }).identity()
    }

    /// Attribute a returned payload loan to the original input when a checked
    /// body determines which caller arguments can reach the result.
    pub(crate) fn loan_input_source(&self, binding: u64) -> Option<(Text, u64)> {
        let scopes = std::iter::successors(Some(self), |env| env.parent.as_deref());
        let (name, place) = scopes.flat_map(|env| env.record_places.iter())
            .find(|(_, place)| place.id == Some(binding))?;
        match place.reference {
            Some(ReferenceOrigin::InputPayload(input)) => Some((self.record_storage_name(input)?, input)),
            _ => Some((name.clone(), binding)),
        }
    }

    /// An incoming collection's pre-existing elements belong to the caller.
    /// Moving an element borrows no local storage in the callee. Loans added
    /// by this activation still travel with that element.
    pub(crate) fn collection_element_origins(
        &self, source: &crate::ty::RecordReceiver,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        self.stored_value_origins(source, StoredRead::CollectionElement)
    }

    /// Distinct inline slots can hold references to the same external object.
    /// An exclusive input whose other fields cannot expose a loan can retain
    /// the selected slot. Previously inserted loans still travel with the value.
    pub(crate) fn inline_field_value_origins(
        &self, source: &crate::ty::RecordReceiver, exclusive_field: bool,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        let read = if exclusive_field { StoredRead::Referent } else { StoredRead::InlineField };
        self.stored_value_origins(source, read)
    }

    fn stored_value_origins(
        &self, source: &crate::ty::RecordReceiver, read: StoredRead,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some(place) = env
                .record_places
                .values()
                .find(|place| place.id == Some(source.binding))
            {
                let mut origins = match &place.reference {
                    Some(ReferenceOrigin::Exact(origin) | ReferenceOrigin::Interior(origin)) => List::from_iter([origin.clone()]),
                    Some(ReferenceOrigin::Candidates(origins) | ReferenceOrigin::BorrowBounds(origins) | ReferenceOrigin::OwnedPayload(origins)) => List::from(origins.as_ref()),
                    Some(ReferenceOrigin::OwnedRecord { origins, fields }) => source.fields.first()
                        .and_then(|field| fields.get(field))
                        .filter(|field| field.precision.load(std::sync::atomic::Ordering::Relaxed) >= RecordFieldOrigin::FIELD_BOUNDS)
                        .map(|field| field.origins.clone())
                        .unwrap_or_else(|| origins.clone()),
                    Some(ReferenceOrigin::Parameter(_)) => match place.scoped_input_payload.map(StoredRead::Exchanged).unwrap_or(read) {
                        StoredRead::CollectionElement => List::new(),
                        StoredRead::Referent => List::from_single(source.clone()),
                        StoredRead::Exchanged(binding) => List::from_single(crate::ty::RecordReceiver {
                            binding, fields: List::new(),
                        }),
                        StoredRead::InlineField => List::from_single(crate::ty::RecordReceiver {
                            binding: source.binding, fields: List::new(),
                        }),
                    },
                    Some(ReferenceOrigin::InputPayload(_)) => return None,
                    Some(ReferenceOrigin::RawAddress(_)) | None => List::new(),
                };
                for origin in &place.inserted_origins {
                    if !origins.contains(origin) { origins.push(origin.clone()); }
                }
                return Some(origins);
            }
            scope = env.parent.as_deref();
        }
        None
    }

    /// A stored loan can cross a block if its owner is outside that
    /// block, and a function if it comes from an incoming reference.
    pub(crate) fn dropping_loan_storage(&self, id: u64, returning: bool, minimum_depth: Option<usize>) -> Option<Text> {
        let mut scope = self;
        let mut depth = self.scope_depth();
        loop {
            if returning && minimum_depth.is_some_and(|minimum| depth < minimum) {
                return None;
            }
            if let Some((name, place)) = scope
                .record_places
                .iter()
                .find(|(_, place)| place.id == Some(id))
            {
                return (!returning || place.scoped_input_payload.is_some()
                    || !matches!(place.reference, Some(ReferenceOrigin::Parameter(_) | ReferenceOrigin::InputPayload(_))))
                .then(|| if scope.expression_temporaries.contains(&id) { "<temporary value>".into() } else { name.clone() });
            }
            if !returning {
                return None;
            }
            scope = scope.parent.as_deref()?;
            depth = depth.checked_sub(1)?;
        }
    }

    pub(crate) fn record_storage_name(&self, id: u64) -> Option<Text> {
        self.record_loan_target(id).map(|(name, _)| name)
    }

    /// Follow the original binding through shadowing. A write can change
    /// the value identity, but it cannot replace its lexical storage slot.
    pub(crate) fn record_loan_target(&self, id: u64) -> Option<(Text, u64)> {
        let mut scope = Some(self);
        while let Some(env) = scope {
            if let Some((name, place)) = env
                .record_places
                .iter()
                .find(|(_, place)| place.id == Some(id))
            {
                return Some((name.clone(), place.flow_id.unwrap_or(id)));
            }
            scope = env.parent.as_deref();
        }
        None
    }

    pub(crate) fn project_record_source(
        &mut self,
        name: &str,
        reference: bool,
        origin: Span,
    ) -> Option<crate::ty::RecordReceiver> {
        let source = self.record_source(name, reference)?;
        let holder = self.local_record_place(name)?;
        if holder.mutable {
            return None;
        }
        if holder.id == Some(source.binding) {
            holder.projection.get_or_insert(origin);
            return Some(source);
        }
        // Only pin the holder after confirming that the original storage still
        // exists at this identity. A rejected projection creates no evidence.
        self.pin_record_source(&source, origin)?;
        self.local_record_place(name)?
            .projection
            .get_or_insert(origin);
        Some(source)
    }

    pub(crate) fn pin_record_source(
        &mut self,
        source: &crate::ty::RecordReceiver,
        origin: Span,
    ) -> Option<()> {
        let mut scope = self;
        loop {
            if let Some(place) = scope
                .record_places
                .values_mut()
                .find(|p| p.id == Some(source.binding))
            {
                place.projection.get_or_insert(origin);
                return Some(());
            }
            scope = scope.parent.as_deref_mut()?;
        }
    }

    /// Look up a variable, searching parent scopes if needed
    pub fn lookup(&self, name: &str) -> Option<&TypeScheme> {
        self.bindings
            .get(&Text::from(name))
            .or_else(|| self.parent.as_ref().and_then(|p| p.lookup(name)))
    }

    /// Look up `name` ONLY in the root (module-level) scope, ignoring
    /// every intermediate nested scope.
    ///
    /// This is the canonical predicate for "is this identifier a
    /// module-level item (const, function, type, …) rather than a
    /// function-local binding".  The lifetime checker
    /// (`check_return_lifetime` in `infer/decls.rs`) uses it to refine
    /// the `is_local_variable` heuristic: pre-fix the checker treated
    /// every name that is not a function parameter as "local", which
    /// produced E312 false-positives on `&CONST_NAME` returns even
    /// though module-level consts have process lifetime and are
    /// always safe to return references to.
    ///
    /// The walk follows the parent chain to the root, then looks up
    /// in the root's `bindings` map.  This is O(depth) but `depth`
    /// is bounded by the nested-scope depth at the call site, which
    /// is small in practice (function-body scope + a couple of `let`
    /// scopes for in-function control flow).
    pub fn lookup_in_root_only(&self, name: &str) -> Option<&TypeScheme> {
        // Walk to the root (no parent).
        let mut scope = self;
        while let Some(parent) = scope.parent.as_deref() {
            scope = parent;
        }
        scope.bindings.get(&Text::from(name))
    }

    /// True when a NESTED (non-root) scope binds `name` — i.e. the
    /// name is function-local at this point and shadows any
    /// module-level item of the same spelling. Complements
    /// [`Self::lookup_in_root_only`]: that answers "is there a
    /// module-level item", this answers "does a local currently win".
    pub fn is_locally_bound(&self, name: &str) -> bool {
        let key = Text::from(name);
        let mut scope = self;
        while let Some(parent) = scope.parent.as_deref() {
            if scope.bindings.contains_key(&key) {
                return true;
            }
            scope = parent;
        }
        false
    }

    pub(crate) fn binds_in_current_scope(&self, name: &str) -> bool {
        self.bindings.contains_key(name)
    }

    pub(crate) fn local_lending_callable_fields(&mut self, name: &str) -> Option<&mut List<List<Text>>> {
        let mut scope = self;
        while scope.parent.is_some() {
            if let Some(binding) = scope.bindings.get_mut(name) {
                return Some(&mut binding.lending_callable_fields);
            }
            scope = scope.parent.as_deref_mut()?;
        }
        None
    }

    /// Whether the first visible binding is a declared type-parameter mirror.
    /// Type equality is not evidence: a value may have the very same type variable.
    pub fn is_type_parameter_mirror(&self, name: &str) -> bool {
        let key = Text::from(name);
        let mut scope = Some(self);
        while let Some(env) = scope {
            if env.bindings.contains_key(&key) {
                return env.type_parameter_mirrors.contains(&key);
            }
            scope = env.parent.as_deref();
        }
        false
    }

    /// A lexical value, rather than a type-parameter mirror, shadows a type
    /// expression. Stop at the first binding, including a mirror in an inner scope.
    pub fn is_locally_bound_value(&self, name: &str) -> bool {
        let key = Text::from(name);
        let mut scope = self;
        while let Some(parent) = scope.parent.as_deref() {
            if scope.bindings.contains_key(&key) {
                return !scope.type_parameter_mirrors.contains(&key);
            }
            scope = parent;
        }
        false
    }

    /// The nearest binding decides whether an expression names a value.
    /// Lexical bindings retain their value role; root declarations require
    /// explicit provenance, and an inner type-parameter mirror
    /// stops the search instead of exposing an outer same-spelled value.
    pub fn is_bound_value(&self, name: &str) -> bool {
        let key = Text::from(name);
        let mut scope = Some(self);
        while let Some(env) = scope {
            if env.bindings.contains_key(&key) {
                if env.type_parameter_mirrors.contains(&key) {
                    return false;
                }
                return env.declared_values.contains(&key) || env.parent.is_some();
            }
            scope = env.parent.as_deref();
        }
        false
    }

    /// Collect all names visible in this scope (current + parents).
    /// Used by error messages to compute "did you mean?" suggestions.
    /// Deduplicates inner-shadowing outer (inner scope wins, matching
    /// regular lookup semantics).
    pub fn visible_names(&self) -> Vec<Text> {
        let mut seen = indexmap::IndexSet::new();
        let mut scope = Some(self);
        while let Some(e) = scope {
            for k in e.bindings.keys() {
                seen.insert(k.clone());
            }
            scope = e.parent.as_deref();
        }
        seen.into_iter().collect()
    }

    /// Get all free type variables in the environment
    pub fn free_vars(&self) -> Set<TypeVar> {
        let mut vars = Set::new();
        for scheme in self.bindings.values() {
            for v in scheme.free_vars() {
                vars.insert(v);
            }
        }
        if let Some(parent) = &self.parent {
            for v in parent.free_vars() {
                vars.insert(v);
            }
        }
        vars
    }

    /// Generalize a type relative to this environment
    ///
    /// This creates a type scheme by quantifying over free variables
    /// that don't appear in the environment (let-polymorphism).
    pub fn generalize(&self, ty: Type) -> TypeScheme {
        let ty_vars = ty.free_vars();
        if ty_vars.is_empty() {
            return TypeScheme::mono(ty);
        }
        let env_vars = self.free_vars();

        // Only quantify over vars not in the environment, in a DETERMINISTIC
        // order: free_vars() returns a hash Set, so iterating it directly makes
        // the quantifier list — and every scheme generalized here — depend on
        // hash iteration order. Sort the fresh vars by TypeVar id (T0368).
        let mut fresh: Vec<_> = ty_vars
            .into_iter()
            .filter(|v| !env_vars.contains(v))
            .collect();
        fresh.sort_by_key(|v| v.id());
        let mut quantified = List::new();
        for v in fresh {
            quantified.push(v);
        }

        if quantified.is_empty() {
            TypeScheme::mono(ty)
        } else {
            TypeScheme::poly(quantified, ty)
        }
    }

    /// Generalize a type into a type scheme, tracking which vars are implicit.
    /// Implicit arguments: compiler-inferred function arguments resolved by unification or type class search
    ///
    /// This enables functions with implicit parameters: `fn id<{T}>(x: T) -> T`
    pub fn generalize_with_implicit(
        &self,
        ty: Type,
        implicit_var_names: &Set<TypeVar>,
    ) -> TypeScheme {
        let ty_vars = ty.free_vars();
        if ty_vars.is_empty() {
            return TypeScheme::mono(ty);
        }
        let env_vars = self.free_vars();

        // Only quantify over vars not in environment
        let mut quantified = List::new();
        let mut implicit_quantified = Set::new();

        // Deterministic quantifier order (see generalize; T0368).
        let mut fresh: Vec<_> = ty_vars
            .into_iter()
            .filter(|v| !env_vars.contains(v))
            .collect();
        fresh.sort_by_key(|v| v.id());
        for v in fresh {
            quantified.push(v);
            // Track if this var was marked as implicit
            if implicit_var_names.contains(&v) {
                implicit_quantified.insert(v);
            }
        }

        if quantified.is_empty() {
            TypeScheme::mono(ty)
        } else {
            TypeScheme::poly_with_implicit(quantified, ty, implicit_quantified)
        }
    }

    /// Get the number of bindings in current scope
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Check if the current scope is empty
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    // ==================== Type Parameter Management ====================

    /// Add type parameter to environment
    /// Generic bounds tracking: type parameters carry protocol constraints (e.g., T: Ord) that are checked at instantiation sites
    pub fn add_type_param(&mut self, param: TypeParam) {
        self.type_params.insert(param.name.clone(), param);
    }

    /// Get type parameter by name
    pub fn get_type_param(&self, name: &str) -> Maybe<&TypeParam> {
        // Check current scope first
        if let Some(param) = self.type_params.get(&name.into()) {
            return Maybe::Some(param);
        }

        // Then check parent scopes
        if let Some(parent) = &self.parent {
            return parent.get_type_param(name);
        }

        Maybe::None
    }

    // `check_param_bounds` REMOVED (T1073): superseded by the
    // `func_param_protocol_bounds` path in infer/modules.rs (9 sites),
    // which is what `scheme.with_protocol_bounds` consults and what
    // T1074/T1075 repaired. This one had no caller and would have been
    // a second, divergent authority on the same question.

    /// Get the bounds for a type parameter (for external checking)
    /// Generic bounds checking: verifying type arguments satisfy protocol constraints at instantiation sites
    ///
    /// Returns the protocol bounds for a type parameter, or None if not found.
    pub fn get_param_bounds(&self, param_name: &str) -> Maybe<List<ProtocolBound>> {
        self.get_type_param(param_name)
            .map(|param| param.bounds.clone())
    }

    /// Get all type parameters in scope (including parent scopes)
    pub fn all_type_params(&self) -> List<TypeParam> {
        let mut params = List::new();

        // Collect from parent first (so they can be overridden)
        if let Some(parent) = &self.parent {
            params.extend(parent.all_type_params());
        }

        // Add current scope params
        for param in self.type_params.values() {
            // Remove duplicates by name
            params.retain(|p: &TypeParam| p.name != param.name);
            params.push(param.clone());
        }

        params
    }

    // ==================== Universe Hierarchy Tracking ====================
    // Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter

    /// Get a mutable reference to the universe context
    pub fn universe_ctx_mut(&mut self) -> &mut UniverseContext {
        &mut self.universe_ctx
    }

    /// Get an immutable reference to the universe context
    pub fn universe_ctx(&self) -> &UniverseContext {
        &self.universe_ctx
    }

    /// Generate a fresh universe variable
    pub fn fresh_universe_var(&mut self) -> Result<UniverseLevel, Text> {
        self.universe_ctx.fresh_universe_var()
    }

    /// Add a universe constraint
    pub fn add_universe_constraint(&mut self, constraint: UniverseConstraint) {
        self.universe_ctx.add_constraint(constraint);
    }

    /// Get the universe level of a type
    pub fn universe_of(&mut self, ty: &Type) -> Result<UniverseLevel, Text> {
        self.universe_ctx.universe_of(ty)
    }

    /// Check that a type can be used at a given universe level
    pub fn check_universe(&mut self, ty: &Type, expected_level: UniverseLevel) -> Result<(), Text> {
        self.universe_ctx.check_universe(ty, expected_level)
    }

    /// Solve accumulated universe constraints
    pub fn solve_universe_constraints(&mut self) -> Result<(), Text> {
        self.universe_ctx.solve()
    }

    /// Resolve a universe level with current substitutions
    pub fn resolve_universe(&self, level: &UniverseLevel) -> Result<UniverseLevel, Text> {
        self.universe_ctx.resolve(level)
    }

    /// Infer universe level for a let-binding generalization
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter — Universe polymorphism for let-bindings
    pub fn infer_universe_for_binding(&mut self, ty: &Type) -> Result<UniverseLevel, Text> {
        // Compute the universe level of the type
        let level = self.universe_of(ty)?;

        // For let-polymorphism, we generalize over universe variables
        // that don't appear in the environment
        let resolved = self.resolve_universe(&level)?;

        Ok(resolved)
    }

    /// Check universe cumulativity: Type_i : Type_{i+1}
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter — Cumulative universe hierarchy
    pub fn check_cumulative(
        &mut self,
        lower: UniverseLevel,
        upper: UniverseLevel,
    ) -> Result<(), Text> {
        self.universe_ctx.add_cumulative(lower, upper);
        Ok(())
    }
}

impl Default for TypeEnv {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, Default)]
struct TypeDefinitionJournal {
    active: bool,
    types: List<(Text, Option<Type>)>,
    aliases: List<(Text, Option<Type>)>,
    module_types: List<((ModuleId, Text), Option<Type>)>,
    module_aliases: List<((ModuleId, Text), Option<Type>)>,
    constructors: List<(Text, Option<List<crate::ty::InductiveConstructor>>)>,
}

impl TypeDefinitionJournal {
    fn clear(&mut self) {
        self.types.clear();
        self.aliases.clear();
        self.module_types.clear();
        self.module_aliases.clear();
        self.constructors.clear();
    }
}

/// Type context for the entire type checker.
///
/// This maintains global state including:
/// - Current type environment
/// - Protocol implementations
/// - Named types
/// - Type aliases
/// - Context permissions (for Level 2 dynamic contexts)
/// - Module-qualified type definitions (Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — )
/// - Inductive type constructors (Dependent type checking: bidirectional type checking with dependent types, elaboration to core calculus — .1)
#[derive(Debug, Clone)]
pub struct TypeContext {
    /// Current typing environment
    pub env: TypeEnv,
    /// Named type definitions (unqualified for backward compatibility)
    pub type_defs: CowMap<Text, Type>,
    /// Type aliases map: alias_name -> target_type
    /// Used for resolving `type Int is i64;` style aliases
    /// When looking up a type, we follow alias chains until we reach a non-alias type
    pub type_aliases: CowMap<Text, Type>,
    /// Language declarations captured only by their actual registrars. Source
    /// aliases and cached consumer spellings cannot grant or replace this authority.
    builtin_type_definitions: CowMap<Text, Type>,
    /// Exact writes made while a source declaration and its dependencies load.
    /// This journals type namespaces only, not the complete type checker.
    type_definition_journal: TypeDefinitionJournal,
    /// Module-qualified type definitions
    /// Maps (module_id, type_name) -> Type
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Qualified type lookup
    pub module_type_defs: CowMap<(ModuleId, Text), Type>,
    /// Module-qualified type aliases
    /// Maps (module_id, alias_name) -> target_type
    pub module_type_aliases: CowMap<(ModuleId, Text), Type>,
    /// Protocol implementations (type -> protocol -> impl)
    pub protocol_impls: CowMap<Text, Map<Text, ProtocolImpl>>,
    /// Allowed contexts in current scope
    pub allowed_contexts: Set<Text>,
    /// T0266 — dependent value-parameter ARITY per indexed type family
    /// (`type Eq<T>(a: T, b: T)` records 2 under "Eq"). Keyed by the
    /// SIMPLE declared name; consumed by `ast_to_type`'s DependentApp
    /// arm to reject wrong-arity applications. Per-index TYPE checking
    /// is the dependent-binder-scoping follow-up (T0266 journal).
    pub dependent_value_params: Map<Text, usize>,
    /// Inductive type constructors for exhaustiveness checking
    /// Maps type name -> list of constructors
    /// Dependent type checking: bidirectional type checking with dependent types, elaboration to core calculus — .1 - Inductive Types
    pub inductive_constructors: CowMap<Text, List<crate::ty::InductiveConstructor>>,
    /// Protocol bounds on type variables
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .4 - GAT where clause constraints
    ///
    /// Maps TypeVar -> List<ProtocolBound> for constraint checking during
    /// GAT instantiation and generic function type checking.
    /// Example: `fn sort<T: Ord>(list: List<T>) -> List<T>` binds T -> [Ord]
    pub type_var_bounds: CowMap<TypeVar, List<ProtocolBound>>,

    /// Audit-A4: meta-parameter / const-generic environment.
    ///
    /// Maps a meta-param name (e.g. `N` in `fn foo<N: meta usize>()`)
    /// to its current binding. Populated during generic-param
    /// processing in `infer.rs` at the `GenericParamKind::Meta` and
    /// `GenericParamKind::Const` arms. Consulted during refinement
    /// substitution so a predicate like `where len(arr) == N`
    /// rewrites `N` to its concrete value at instantiation time
    /// (rather than translating to an unbound Z3 variable that the
    /// solver couldn't satisfy).
    ///
    /// `Bound(value)` means a concrete instantiation has been seen
    /// (e.g. `foo::<5>()` sets `N -> Bound(MetaValue::Int(5))`).
    /// `Symbolic` means the meta-param is in scope but unbound — its
    /// refinement bounds are tracked symbolically through the SMT
    /// solver. Removed from the map when the generic-scope exits.
    pub meta_param_environment: Map<Text, MetaParamBinding>,
}

/// Audit-A4: binding of a meta / const-generic parameter.
///
/// The environment in `TypeContext::meta_param_environment` carries
/// these so refinement-predicate substitution can either inline a
/// concrete value (`Bound`) or preserve the symbolic reference
/// (`Symbolic`) for SMT to constrain.
#[derive(Debug, Clone, PartialEq)]
pub enum MetaParamBinding {
    /// Concrete instantiation — used to inline the value into
    /// refinement predicates and to short-circuit SMT translation
    /// for paths that reference this meta-param.
    Bound(verum_ast::MetaValue),
    /// Meta-param is declared but not yet bound to a concrete value.
    /// Refinement predicates referencing it are passed through to
    /// SMT verbatim so the solver can reason about the bound.
    Symbolic,
}

impl TypeContext {
    /// Create a new type context with language primitives only.
    ///
    /// This is the STDLIB-AGNOSTIC constructor that includes only:
    /// - Language primitives (Bool, Unit)
    /// - Compiler intrinsics (transmute, alloc, free, etc.)
    /// - CBGR type aliases (RawPtr, Epoch)
    ///
    /// **STDLIB TYPES ARE NOT INCLUDED** - they must be loaded from:
    /// - core/*.vr source files (via pipeline.load_stdlib_modules())
    /// - Pre-compiled VBC archives (via CoreMetadata)
    ///
    /// Stdlib bootstrap: dependency-ordered compilation of core .vr modules, type metadata extracted from parsed stdlib files
    pub fn new() -> Self {
        let mut ctx = Self::new_minimal();

        // Add only language primitives (NOT stdlib types)
        ctx.add_primitive_constructors();
        // Add CBGR type aliases (RawPtr, u32, Epoch)
        ctx.add_cbgr_type_aliases();
        // Add protocol implementations for primitive types (Int, Text, Bool, Float)
        ctx.add_primitive_protocol_impls();
        ctx
    }

    /// Create a minimal type context without any types.
    ///
    /// Used for stdlib bootstrap where types are registered dynamically
    /// as stdlib .vr files are parsed.
    ///
    /// Stdlib bootstrap: dependency-ordered compilation of core .vr modules, type metadata extracted from parsed stdlib files
    pub fn new_minimal() -> Self {
        Self {
            env: TypeEnv::new(),
            type_defs: CowMap::new(),
            type_aliases: CowMap::new(),
            builtin_type_definitions: CowMap::new(),
            type_definition_journal: TypeDefinitionJournal::default(),
            module_type_defs: CowMap::new(),
            module_type_aliases: CowMap::new(),
            protocol_impls: CowMap::new(),
            allowed_contexts: Set::new(),
            dependent_value_params: Map::new(),
            type_var_bounds: CowMap::new(),
            meta_param_environment: Map::new(),
            inductive_constructors: CowMap::new(),
        }
    }

    /// Register constructors for an inductive type
    /// Dependent type checking: bidirectional type checking with dependent types, elaboration to core calculus — .1 - Inductive Types
    pub fn register_inductive_type(
        &mut self,
        type_name: impl Into<Text>,
        constructors: List<crate::ty::InductiveConstructor>,
    ) {
        let type_name = type_name.into();
        if self.type_definition_journal.active {
            let previous = self
                .inductive_constructors
                .insert(type_name.clone(), constructors);
            self.type_definition_journal
                .constructors
                .push((type_name, previous));
        } else {
            self.inductive_constructors.insert(type_name, constructors);
        }
    }

    /// Get constructors for an inductive type (for exhaustiveness checking)
    /// Dependent pattern matching: patterns that refine types in branches, with coverage checking and type narrowing — Dependent Pattern Matching
    pub fn get_constructors(
        &self,
        type_name: &Text,
    ) -> Maybe<&List<crate::ty::InductiveConstructor>> {
        self.inductive_constructors.get(type_name)
    }

    /// Add ONLY language primitive type constructors.
    ///
    /// STDLIB-AGNOSTIC: This method adds ONLY true language primitives:
    /// - Bool (true | false)
    /// - Unit (())
    ///
    /// All other types (Maybe, Result, List, Map, Set, Heap, Shared)
    /// MUST come from stdlib source files, NOT hardcoded here.
    fn add_primitive_constructors(&mut self) {
        use crate::ty::{InductiveConstructor, Type};

        // Bool constructors: true | false
        // Bool is a language primitive with special compiler support
        let bool_constructors = List::from_iter([
            InductiveConstructor::unit("true".into(), Type::Bool),
            InductiveConstructor::unit("false".into(), Type::Bool),
        ]);
        self.register_inductive_type(WKT::Bool.as_str(), bool_constructors);

        // Unit constructor: ()
        // Unit is a language primitive representing the absence of a value
        let unit_constructors =
            List::from_iter([InductiveConstructor::unit("()".into(), Type::Unit)]);
        self.register_inductive_type("Unit", unit_constructors);
    }

    /// Add low-level type aliases for CBGR memory safety system.
    ///
    /// STDLIB-AGNOSTIC: These are language-level type aliases, NOT stdlib types.
    /// They define raw pointer and epoch types used by the CBGR memory model.
    ///
    /// NOTE: Intrinsic FUNCTIONS (transmute, alloc, free, etc.) are registered
    /// in TypeChecker::register_primitives() to keep all function signatures
    /// in one place. This function only defines TYPE ALIASES.
    ///
    /// Type aliases:
    /// - RawPtr: raw mutable pointer (void* equivalent)
    /// - u32: 32-bit unsigned integer (for CBGR generation counters)
    /// - Epoch: epoch counter type for CBGR tracking
    pub(crate) fn add_cbgr_type_aliases(&mut self) {
        fn translate(target: &verum_ast::Type) -> Type {
            use verum_ast::TypeKind;
            match &target.kind {
                TypeKind::Int => Type::Int,
                TypeKind::Path(path) => Type::Named {
                    path: path.clone(),
                    args: List::new(),
                },
                TypeKind::Pointer { mutable, inner } => Type::Pointer {
                    mutable: *mutable,
                    inner: verum_common::Heap::new(translate(inner)),
                },
                // The immutable registry contains only these structurally
                // bounded declaration forms; unsupported additions fail closed.
                _ => panic!("unsupported language alias declaration: {target:?}"),
            }
        }
        for declaration in verum_ast::language_aliases::declarations() {
            self.define_builtin_alias(declaration.name, translate(&declaration.target));
        }
    }

    /// Add protocol implementations for language primitive types.
    ///
    /// IMPORTANT: These are NOT stdlib types - Int, Text, Bool, Float are
    /// language primitives with built-in protocol implementations.
    ///
    /// Protocols:
    /// - Eq: equality comparison (==, !=)
    /// - Ord: ordering comparison (<, <=, >, >=)
    /// - Add: addition (+)
    /// - Sub: subtraction (-)
    /// - Mul: multiplication (*)
    /// - Div: division (/)
    ///
    /// These are part of the language specification, not stdlib.
    fn add_primitive_protocol_impls(&mut self) {
        // Int implements all numeric protocols
        self.impl_protocol(WKT::Int.as_str(), "Eq");
        self.impl_protocol(WKT::Int.as_str(), "Ord");
        self.impl_protocol(WKT::Int.as_str(), "Add");
        self.impl_protocol(WKT::Int.as_str(), "Sub");
        self.impl_protocol(WKT::Int.as_str(), "Mul");
        self.impl_protocol(WKT::Int.as_str(), "Div");

        // Float implements all numeric protocols
        self.impl_protocol(WKT::Float.as_str(), "Eq");
        self.impl_protocol(WKT::Float.as_str(), "Ord");
        self.impl_protocol(WKT::Float.as_str(), "Add");
        self.impl_protocol(WKT::Float.as_str(), "Sub");
        self.impl_protocol(WKT::Float.as_str(), "Mul");
        self.impl_protocol(WKT::Float.as_str(), "Div");

        // Text implements Eq (equality comparison)
        // Note: Text does NOT implement Add - concatenation uses ++ operator
        self.impl_protocol(WKT::Text.as_str(), "Eq");
        self.impl_protocol(WKT::Text.as_str(), "Ord");

        // Bool implements Eq
        self.impl_protocol(WKT::Bool.as_str(), "Eq");

        // Unit implements Eq (trivially - () == () is always true)
        self.impl_protocol("Unit", "Eq");
    }

    /// Register a stdlib type dynamically from parsed source.
    ///
    /// STDLIB-AGNOSTIC: This method is used by the compilation pipeline
    /// to register types discovered in core/*.vr source files.
    ///
    /// Example: When parsing core/base/maybe.vr, the compiler calls:
    /// `ctx.register_stdlib_type("Maybe", maybe_type, maybe_constructors)`
    pub fn register_stdlib_type(
        &mut self,
        type_name: impl Into<Text>,
        type_def: crate::ty::Type,
        constructors: List<crate::ty::InductiveConstructor>,
    ) {
        let name = type_name.into();
        self.define_type(name.as_str(), type_def);
        self.register_inductive_type(name, constructors);
    }

    /// Register a generic stdlib type with type parameters.
    ///
    /// STDLIB-AGNOSTIC: For generic types like Maybe<T>, Result<T,E>, List<T>.
    pub fn register_generic_stdlib_type(
        &mut self,
        type_name: impl Into<Text>,
        type_def: crate::ty::Type,
        constructors: List<crate::ty::InductiveConstructor>,
        type_params: indexmap::IndexMap<Text, crate::ty::Type>,
    ) {
        let name = type_name.into();
        self.define_type(name.as_str(), type_def);
        self.register_inductive_type(name.clone(), constructors);
        // Register type params for substitution
        let params_key = format!("__type_params_{}", name);
        self.define_type(params_key.as_str(), crate::ty::Type::Record(type_params));
    }

    /// Set the current module context
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports
    pub fn set_current_module(&mut self, module_id: ModuleId) {
        self.env.set_current_module(module_id);
    }

    /// Get the current module context
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports
    pub fn current_module(&self) -> Maybe<ModuleId> {
        self.env.current_module()
    }

    /// Add a protocol to the registry
    ///
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Complete Protocol System
    /// Protocol coherence: ensuring unique implementations across the program, orphan rules, overlap detection — .1 - Coherence Rules
    ///
    /// This registers a protocol in the type context, enabling:
    /// - Type checking of protocol implementations
    /// - Protocol bound verification on generic types
    /// - VTable generation for dynamic dispatch
    ///
    /// The protocol registry tracks:
    /// - Protocol name -> set of implementing types
    /// - Each implementing type maps to its implementation details
    fn add_protocol(&mut self, name: &str) {
        let protocol_name = Text::from(name);
        if self.protocol_impls.get(&protocol_name).is_none() {
            // Initialize the protocol with an empty implementation map
            // Implementations are added via impl_protocol() calls
            self.protocol_impls.insert(protocol_name, Map::new());
        }
    }

    fn impl_protocol(&mut self, ty: &str, protocol: &str) {
        let protocol_key = Text::from(protocol);
        if self.protocol_impls.get(&protocol_key).is_none() {
            self.protocol_impls.insert(protocol_key.clone(), Map::new());
        }

        if let Some(proto_map) = self.protocol_impls.get_mut(&protocol_key) {
            proto_map.insert(
                Text::from(ty),
                ProtocolImpl {
                    protocol: Text::from(protocol),
                    for_type: Text::from(ty),
                },
            );
        }
    }

    /// Enter a new scope
    pub fn enter_scope(&mut self) {
        self.env.push_scope();
    }

    /// Exit the current scope
    pub fn exit_scope(&mut self) {
        self.env.pop_scope();
    }

    /// Add a type definition (unqualified, for backward compatibility)
    ///
    /// `VERUM_TRACE_DEFTYPE` is a FILTER, not a flag: set it to the
    /// exact name to trace (or `1` for everything). `#[track_caller]`
    /// prints the REGISTRAR's file:line — release backtraces are
    /// unsymbolicated, which is what cost the first T0683 hunt.
    #[track_caller]
    pub fn define_type(&mut self, name: impl Into<Text>, ty: Type) {
        let name = name.into();
        if let Some(filter) = crate::env_var_cached!("VERUM_TRACE_DEFTYPE")
            && (filter == "1" || filter == name.as_str())
        {
            eprintln!(
                "[deftype] {:?} <- {:?} at {}",
                name,
                ty,
                std::panic::Location::caller()
            );
        }
        // TYPE-REDEFINE TRAP (#41): overwriting a registered VARIANT type's
        // definition with a DIFFERENT shape (e.g. an applied instance
        // replacing the template) poisons every later use of the type.
        // VERUM_TRACE_CTOR-gated diagnostic.
        if crate::ctor_trace_enabled()
            && let Some(prev) = self.type_defs.get(&name)
            && matches!(prev, Type::Variant(_))
            && format!("{:?}", prev) != format!("{:?}", ty)
        {
            eprintln!(
                "[ctor-trace] TYPE-REDEFINE {:?}\n  prev={:?}\n  new ={:?}",
                name, prev, ty
            );
        }
        if self.type_definition_journal.active {
            let previous = self.type_defs.insert(name.clone(), ty);
            self.type_definition_journal.types.push((name, previous));
        } else {
            self.type_defs.insert(name, ty);
        }
    }

    pub(crate) fn begin_type_definition_journal(&mut self) {
        debug_assert!(!self.type_definition_journal.active);
        self.type_definition_journal.clear();
        self.type_definition_journal.active = true;
    }

    pub(crate) fn finish_type_definition_journal(&mut self, commit: bool) {
        if !self.type_definition_journal.active {
            return;
        }
        self.type_definition_journal.active = false;
        if commit {
            self.type_definition_journal.clear();
            return;
        }
        while let Some((name, previous)) = self.type_definition_journal.types.pop() {
            match previous {
                Some(ty) => {
                    self.type_defs.insert(name, ty);
                }
                None => {
                    self.type_defs.remove(&name);
                }
            }
        }
        while let Some((name, previous)) = self.type_definition_journal.aliases.pop() {
            match previous {
                Some(ty) => {
                    self.type_aliases.insert(name, ty);
                }
                None => {
                    self.type_aliases.remove(&name);
                }
            }
        }
        while let Some((name, previous)) = self.type_definition_journal.module_types.pop() {
            match previous {
                Some(ty) => {
                    self.module_type_defs.insert(name, ty);
                }
                None => {
                    self.module_type_defs.remove(&name);
                }
            }
        }
        while let Some((name, previous)) = self.type_definition_journal.module_aliases.pop() {
            match previous {
                Some(ty) => {
                    self.module_type_aliases.insert(name, ty);
                }
                None => {
                    self.module_type_aliases.remove(&name);
                }
            }
        }
        while let Some((name, previous)) = self.type_definition_journal.constructors.pop() {
            match previous {
                Some(constructors) => {
                    self.inductive_constructors.insert(name, constructors);
                }
                None => {
                    self.inductive_constructors.remove(&name);
                }
            }
        }
    }

    /// Remove a type definition (for cleanup of temporary type parameters)
    ///
    /// Same `VERUM_TRACE_DEFTYPE` filter as [`Self::define_type`] —
    /// the define/remove interleaving is the whole story when a
    /// parameter name leaks (T0683).
    #[track_caller]
    pub fn remove_type(&mut self, name: &Text) {
        if let Some(filter) = crate::env_var_cached!("VERUM_TRACE_DEFTYPE")
            && (filter == "1" || filter == name.as_str())
        {
            eprintln!(
                "[deftype] {:?} REMOVED (was: {}) at {}",
                name,
                if self.type_defs.contains_key(name) {
                    "present"
                } else {
                    "ABSENT"
                },
                std::panic::Location::caller()
            );
        }
        let previous = self.type_defs.remove(name);
        if self.type_definition_journal.active && previous.is_some() {
            self.type_definition_journal
                .types
                .push((name.clone(), previous));
        }
    }

    /// Iterate over all type definitions.
    ///
    /// Returns an iterator over (name, type) pairs. Used by two-pass type
    /// resolution to verify that no placeholder types remain after resolution.
    pub fn all_types(&self) -> impl Iterator<Item = (&Text, &Type)> {
        self.type_defs.iter()
    }

    /// Define a type in a specific module
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Module-qualified type definitions
    pub fn define_module_type(&mut self, module_id: ModuleId, name: impl Into<Text>, ty: Type) {
        let name = name.into();
        // Store in both qualified and unqualified maps for compatibility
        if self.type_definition_journal.active {
            let key = (module_id, name.clone());
            let previous = self.module_type_defs.insert(key.clone(), ty.clone());
            self.type_definition_journal
                .module_types
                .push((key, previous));
        } else {
            self.module_type_defs
                .insert((module_id, name.clone()), ty.clone());
        }
        // Also store unqualified if in current module
        if let Maybe::Some(current) = self.current_module()
            && current == module_id
        {
            self.define_type(name, ty);
        }
    }

    /// Look up a type definition (unqualified)
    /// Follows alias chains automatically
    pub fn lookup_type(&self, name: &str) -> Option<&Type> {
        // First check if it's a direct type definition
        if let Some(ty) = self.type_defs.get(&Text::from(name)) {
            return Option::Some(ty);
        }

        // Then check if it's an alias and resolve it
        self.resolve_alias(name)
    }

    /// Look up a type definition, preferring the module-qualified version.
    /// Tries `module_path.name` first, then falls back to unqualified `name`.
    pub fn lookup_type_in_module(&self, module_path: &str, name: &str) -> Option<&Type> {
        if !module_path.is_empty() && module_path != "cog" {
            let qualified = Text::from(format!("{}.{}", module_path, name));
            if let Some(ty) = self.type_defs.get(&qualified) {
                return Option::Some(ty);
            }
        }
        self.lookup_type(name)
    }

    /// Generalize a type with ordered type parameter names
    ///
    /// This creates a type scheme by quantifying over type variables in the specified order.
    /// Uses lookup_type to find type params which are stored in type_defs (not env.bindings).
    ///
    /// This is critical for correct type argument binding in generic method calls:
    /// - For `implement<L, R> Either<L, R> { fn map_left<L2>(...) }` with receiver `Either<Int, Text>`
    /// - We need vars = [L, R, L2] so that Int binds to L and Text binds to R
    /// - Using unordered free_vars() could produce [L2, R, L] causing wrong bindings
    ///
    /// CRITICAL: For methods, ALL impl type params MUST be included in the scheme even if
    /// they don't appear in the function type (because self was excluded). This ensures
    /// proper alignment: receiver_type_args[i] binds to scheme.vars[i].
    /// Example: `implement<T> Maybe<T> { fn and<U>(self, other: Maybe<U>) -> Maybe<U> }`
    /// - method_ty = fn(Maybe<U>) -> Maybe<U> (self excluded, so T not in free_vars)
    /// - ordered_params = ["T", "U"]
    /// - scheme.vars MUST be [T, U] for correct binding, not just [U]
    pub fn generalize_ordered(&self, ty: Type, ordered_param_names: &[Text]) -> TypeScheme {
        use crate::ty::TypeVar;

        let ty_vars = ty.free_vars();

        // Build ordered list of type vars by looking up each name in type_defs
        // CRITICAL: Include ALL ordered params, even if they don't appear in free_vars.
        // This maintains positional alignment for method call binding where
        // receiver_type_args[i] must bind to scheme.vars[i].
        //

        // BEWARE: this variant resolves TypeVars by *name*. If the
        // calling context has shadowed one of `ordered_param_names`
        // with a later `define_type` (e.g. method-level params
        // shadowing impl-level params with the same spelling), the
        // shadowed var is picked up instead of the intended impl-level
        // one and positional binding breaks. Prefer
        // `generalize_with_vars` below when both impl-level and
        // method-level params are in play.
        let mut quantified = List::new();
        for name in ordered_param_names {
            if let Option::Some(param_ty) = self.lookup_type(name.as_str()) {
                if let Type::Var(v) = param_ty {
                    // Include ALL type params from ordered list, not just those in free_vars
                    // This ensures correct alignment during method instantiation
                    quantified.push(*v);
                }
            }
        }

        // Add any remaining free vars not in the ordered list (should be
        // rare), in a deterministic order — ty_vars is a hash Set (T0368).
        let mut remaining: Vec<_> = ty_vars
            .iter()
            .filter(|&v| !quantified.contains(v))
            .copied()
            .collect();
        remaining.sort_by_key(|v| v.id());
        for v in remaining {
            quantified.push(v);
        }

        if quantified.is_empty() {
            TypeScheme::mono(ty)
        } else {
            TypeScheme::poly(quantified, ty)
        }
    }

    /// Generalize with an explicitly-ordered list of TypeVars — no
    /// name lookup, no possibility of shadow collision. Use this
    /// when impl-level and method-level type parameters might share
    /// a name (e.g. `impl<T, F: fn()->T> …` and
    /// `fn map<B, F: fn(Self.Item)->B>`): the caller already holds
    /// the impl and method TypeVars separately, so pass them in the
    /// correct order directly.
    ///
    /// `ordered_vars` should list impl-level TypeVars first, in
    /// declaration order, followed by method-level TypeVars in
    /// declaration order. Any additional free_vars not already in
    /// the list are appended, matching `generalize_ordered`'s
    /// fallback behaviour.
    pub fn generalize_with_vars(
        &self,
        ty: Type,
        ordered_vars: &[crate::ty::TypeVar],
    ) -> TypeScheme {
        let ty_vars = ty.free_vars();

        let mut quantified = List::new();
        for v in ordered_vars {
            // Preserve positional alignment: duplicates (same name at
            // both impl and method level but we've been handed both
            // TypeVars) are kept distinct.
            quantified.push(*v);
        }

        // Deterministic order for the remaining free vars — ty_vars is a hash
        // Set (T0368).
        let mut remaining: Vec<_> = ty_vars
            .iter()
            .filter(|&v| !quantified.contains(v))
            .copied()
            .collect();
        remaining.sort_by_key(|v| v.id());
        for v in remaining {
            quantified.push(v);
        }

        if quantified.is_empty() {
            TypeScheme::mono(ty)
        } else {
            TypeScheme::poly(quantified, ty)
        }
    }

    /// Register a language type independently of mutable source lookup slots.
    pub(crate) fn define_builtin_type(&mut self, name: impl Into<Text>, ty: Type) {
        let name = name.into();
        self.builtin_type_definitions.insert(name.clone(), ty.clone());
        self.define_type(name, ty);
    }

    fn define_builtin_alias(&mut self, name: impl Into<Text>, target: Type) {
        let name = name.into();
        self.builtin_type_definitions.insert(name.clone(), target.clone());
        self.define_alias(name, target);
    }

    /// Return the declaration installed by the language registrar, not a
    /// same-named binding a different source scope may have left in the cache.
    pub(crate) fn builtin_type_definition(&self, name: &str) -> Option<&Type> {
        self.builtin_type_definitions.get(&Text::from(name))
    }

    /// Register a type alias: `type Alias is Target;`
    pub fn define_alias(&mut self, alias_name: impl Into<Text>, target_type: Type) {
        let alias_name = alias_name.into();
        if self.type_definition_journal.active {
            let previous = self.type_aliases.insert(alias_name.clone(), target_type);
            self.type_definition_journal
                .aliases
                .push((alias_name, previous));
        } else {
            self.type_aliases.insert(alias_name, target_type);
        }
    }

    /// Remove a type alias (used when user types override stdlib aliases)
    pub fn remove_alias(&mut self, alias_name: &str) {
        let key: Text = alias_name.into();
        let previous = self.type_aliases.remove(&key);
        if self.type_definition_journal.active && previous.is_some() {
            self.type_definition_journal.aliases.push((key, previous));
        }
    }

    /// Register a module-qualified type alias
    pub fn define_module_alias(
        &mut self,
        module_id: ModuleId,
        alias_name: impl Into<Text>,
        target_type: Type,
    ) {
        let alias_name = alias_name.into();
        if self.type_definition_journal.active {
            let key = (module_id, alias_name.clone());
            let previous = self
                .module_type_aliases
                .insert(key.clone(), target_type.clone());
            self.type_definition_journal
                .module_aliases
                .push((key, previous));
        } else {
            self.module_type_aliases
                .insert((module_id, alias_name.clone()), target_type.clone());
        }

        // Also store unqualified if in current module
        if let Maybe::Some(current) = self.current_module()
            && current == module_id
        {
            self.define_alias(alias_name, target_type);
        }
    }

    /// Resolve a type alias to its target type
    /// Follows alias chains: if `type A is B; type B is C;`, resolves A -> C
    /// Returns None if name is not an alias
    pub fn resolve_alias(&self, name: &str) -> Option<&Type> {
        let mut current_name = Text::from(name);
        let mut target = self.type_aliases.get(&current_name)?;
        let mut visited = Set::new();
        const MAX_ALIAS_DEPTH: usize = 100;

        // Follow only alias edges. At a nominal declaration return the last
        // named target, never its field/case representation from type_defs.
        for _ in 0..MAX_ALIAS_DEPTH {
            if !visited.insert(current_name) {
                return None;
            }
            let Type::Named { path, args } = target else { return Some(target); };
            if !args.is_empty() { return Some(target); }
            let Some(next_name) = crate::ty::nominal_path_name(path) else { return Some(target); };
            current_name = Text::from(next_name.as_ref());
            let Some(next) = self.type_aliases.get(&current_name) else { return Some(target); };
            target = next;
        }

        None
    }

    /// Resolve a module-qualified alias
    pub fn resolve_module_alias(&self, module_id: ModuleId, name: &str) -> Option<&Type> {
        let key = (module_id, Text::from(name));
        if let Some(target_type) = self.module_type_aliases.get(&key) {
            return Option::Some(target_type);
        }
        Option::None
    }

    /// Look up a type definition in a specific module
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Qualified type lookup (Module.Type)
    pub fn lookup_module_type(&self, module_id: ModuleId, name: &str) -> Option<&Type> {
        self.module_type_defs.get(&(module_id, Text::from(name)))
    }

    /// Look up a qualified type by path (e.g., "Module.Type" or "module::type")
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Path-based type resolution
    ///
    /// Supports both dot (.) and double-colon (::) separators for qualified paths.
    /// Qualified paths require an exact definition; unqualified paths use the
    /// ordinary lexical lookup. Module-ID lookup remains a separate API.
    pub fn lookup_qualified_type(&self, path: &str) -> Option<&Type> {
        // Exact paths are identities, not hints for a leaf-name search. The
        // module-ID API is separate because an ID alone supplies no path.
        let normalized = path.replace("::", ".");
        self.lookup_type(&normalized)
    }

    /// Get the module ID that defines a type
    /// Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Reverse module lookup
    ///
    /// This allows determining which module a type belongs to,
    /// useful for visibility checking and qualified name generation.
    pub fn get_type_module(&self, type_name: &str) -> Option<ModuleId> {
        // Search through module_type_defs for the type
        for ((module_id, name), _ty) in &self.module_type_defs {
            if name.as_str() == type_name {
                return Option::Some(*module_id);
            }
        }
        Option::None
    }

    /// Look up a type with visibility checking
    /// Visibility and access control: private (default), public, cog-public, module-scoped
    ///
    /// Returns the type only if it's accessible from the current module.
    /// Private types are only accessible within their defining module.
    pub fn lookup_type_visible(
        &self,
        module_id: ModuleId,
        name: &str,
        from_module: ModuleId,
    ) -> Option<&Type> {
        // First check if the type exists
        if let Option::Some(ty) = self.lookup_module_type(module_id, name) {
            // For now, assume all types are public
            // Future: integrate with verum_modules::VisibilityChecker
            // to check if `from_module` can access types in `module_id`

            // Same module - always visible
            if module_id == from_module {
                return Option::Some(ty);
            }

            // Different module - check visibility
            // For now, we follow standard visibility rules:
            // - Public items are always visible
            // - Private items are only visible in the same module
            // Future: Integrate with full visibility checker with AST metadata

            // Assume types are public by default (conservative approach)
            // Private types would need to be marked explicitly in metadata
            Option::Some(ty)
        } else {
            Option::None
        }
    }

    /// Add a protocol bound to a type variable
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .4 - GAT where clause constraints
    ///
    /// This method tracks protocol bounds on type variables for later verification.
    /// Used primarily during GAT instantiation to apply where clause constraints.
    ///
    /// # Protocol Bound Tracking
    ///
    /// When processing generic declarations like:
    /// ```verum
    /// fn sort<T: Ord + Clone>(list: List<T>) -> List<T>
    /// ```
    ///
    /// This method is called twice:
    /// 1. `add_protocol_bound(T_var, Ord)`
    /// 2. `add_protocol_bound(T_var, Clone)`
    ///
    /// The bounds are accumulated and later verified during type checking when
    /// the generic is instantiated with concrete types.
    ///
    /// # GAT Integration
    ///
    /// For GAT where clauses:
    /// ```verum
    /// protocol Container {
    ///  type Item<T> where T: Clone + Debug
    /// }
    /// ```
    ///
    /// The bounds are tracked per-GAT instantiation to ensure constraints are
    /// satisfied when the associated type is resolved.
    pub fn add_protocol_bound(&mut self, var: TypeVar, bound: crate::protocol::ProtocolBound) {
        if let Some(bounds) = self.type_var_bounds.get_mut(&var) {
            // Add to existing bounds list
            bounds.push(bound);
        } else {
            // Create new bounds list for this type variable
            self.type_var_bounds.insert(var, List::from_iter([bound]));
        }
    }

    /// Get all protocol bounds for a type variable
    /// Generic Associated Types (GATs): associated types with their own type parameters, enabling lending iterators and monadic abstractions — .4 - GAT where clause constraints
    ///
    /// Returns the list of protocol bounds that must be satisfied when the
    /// type variable is instantiated with a concrete type.
    pub fn get_protocol_bounds(&self, var: &TypeVar) -> Maybe<&List<ProtocolBound>> {
        self.type_var_bounds.get(var)
    }

    /// Check if a type variable has a specific protocol bound
    /// Protocol system: method resolution, associated types, default implementations, protocol objects (&dyn Protocol) — Complete Protocol System
    ///
    /// Returns true if the type variable is bounded by the given protocol.
    pub fn has_protocol_bound(&self, var: &TypeVar, protocol: &Text) -> bool {
        if let Some(bounds) = self.type_var_bounds.get(var) {
            bounds.iter().any(|b| {
                // Compare protocol path to the given protocol name
                // First try as_ident for simple single-segment paths
                if let Some(ident) = b.protocol.as_ident() {
                    return ident.name.as_str() == protocol.as_str();
                }
                // For multi-segment paths, check the last segment
                match b.protocol.segments.last() {
                    Some(verum_ast::ty::PathSegment::Name(ident)) => {
                        ident.name.as_str() == protocol.as_str()
                    }
                    _ => false,
                }
            })
        } else {
            false
        }
    }

    /// Remove all protocol bounds for a type variable
    /// Used when exiting a scope where the type variable was defined
    pub fn clear_protocol_bounds(&mut self, var: &TypeVar) {
        self.type_var_bounds.remove(var);
    }

    /// Check if a type implements a protocol
    pub fn implements_protocol(&self, ty: &str, protocol: &str) -> bool {
        if let Some(impls) = self.protocol_impls.get(&Text::from(protocol)) {
            impls.get(&Text::from(ty)).is_some()
        } else {
            false
        }
    }

    /// Add a context permission
    pub fn allow_context(&mut self, context: impl Into<Text>) {
        self.allowed_contexts.insert(context.into());
    }

    /// Check if a context is allowed
    pub fn is_context_allowed(&self, context: &str) -> bool {
        self.allowed_contexts.contains(&Text::from(context))
    }

    // allow_effect() and is_effect_allowed() removed in v6.0-BALANCED
    // Use allow_context() and is_context_allowed() instead

    /// Generate accessor functions for record/struct types
    /// Cross-field refinements on structs: "type T is { f1: A, f2: B } where constraint(f1, f2)" — .2.1 lines 1839-1857
    ///
    /// For each field in a record, generates a function:
    /// `fn field_name(self: RecordType) -> FieldType { self.field_name }`
    ///
    /// These accessors are used in inline refinement syntax:
    /// `type ValidUser is User{age(it) >= 18 && email(it).contains("@")}`
    pub fn generate_accessors(&mut self, type_name: &str, ty: &Type) -> Result<(), Text> {
        match ty {
            Type::Record(fields) => {
                for (field_name, field_ty) in fields {
                    // Create accessor function type:
                    // fn field_name(self: RecordType) -> FieldType
                    let accessor_name = format!("{}.{}", type_name, field_name);

                    // The self parameter has the record type
                    let self_ty = Type::Named {
                        path: verum_ast::ty::Path::single(verum_ast::ty::Ident::new(
                            type_name,
                            verum_ast::span::Span::dummy(),
                        )),
                        args: List::new(),
                    };

                    let accessor_ty = Type::function(List::from(vec![self_ty]), field_ty.clone());

                    // Register the accessor as a monomorphic function
                    self.env.insert_mono(accessor_name, accessor_ty);
                }
                Ok(())
            }
            Type::Named { path: _, args: _ } => {
                // Look up the named type and generate accessors for it
                if let Option::Some(resolved_ty) = self.lookup_type(type_name).cloned() {
                    self.generate_accessors(type_name, &resolved_ty)
                } else {
                    Ok(()) // Not a record type, nothing to generate
                }
            }
            _ => Ok(()), // Not a record type, nothing to generate
        }
    }

    /// Register a type definition and generate accessors
    /// Cross-field refinements on structs: "type T is { f1: A, f2: B } where constraint(f1, f2)" — .2.1 lines 1839-1857
    pub fn define_type_with_accessors(
        &mut self,
        name: impl Into<Text>,
        ty: Type,
    ) -> Result<(), Text> {
        let name = name.into();
        // Generate accessors before defining the type
        // (so the type is available for accessor signatures)
        self.generate_accessors(name.as_str(), &ty)?;

        // Define the type
        self.define_type(name, ty);

        Ok(())
    }

    // ==================== Universe Hierarchy Tracking ====================
    // Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter

    /// Get a mutable reference to the universe context
    pub fn universe_ctx_mut(&mut self) -> &mut UniverseContext {
        self.env.universe_ctx_mut()
    }

    /// Get an immutable reference to the universe context
    pub fn universe_ctx(&self) -> &UniverseContext {
        self.env.universe_ctx()
    }

    /// Generate a fresh universe variable
    pub fn fresh_universe_var(&mut self) -> Result<UniverseLevel, Text> {
        self.env.fresh_universe_var()
    }

    /// Add a universe constraint
    pub fn add_universe_constraint(&mut self, constraint: UniverseConstraint) {
        self.env.add_universe_constraint(constraint);
    }

    /// Get the universe level of a type
    pub fn universe_of(&mut self, ty: &Type) -> Result<UniverseLevel, Text> {
        self.env.universe_of(ty)
    }

    /// Check that a type can be used at a given universe level
    pub fn check_universe(&mut self, ty: &Type, expected_level: UniverseLevel) -> Result<(), Text> {
        self.env.check_universe(ty, expected_level)
    }

    /// Solve accumulated universe constraints
    pub fn solve_universe_constraints(&mut self) -> Result<(), Text> {
        self.env.solve_universe_constraints()
    }

    /// Resolve a universe level with current substitutions
    pub fn resolve_universe(&self, level: &UniverseLevel) -> Result<UniverseLevel, Text> {
        self.env.resolve_universe(level)
    }

    /// Infer universe level for a let-binding generalization
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter — Universe polymorphism for let-bindings
    pub fn infer_universe_for_binding(&mut self, ty: &Type) -> Result<UniverseLevel, Text> {
        self.env.infer_universe_for_binding(ty)
    }

    /// Check universe cumulativity: Type_i : Type_{i+1}
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter — Cumulative universe hierarchy
    pub fn check_cumulative(
        &mut self,
        lower: UniverseLevel,
        upper: UniverseLevel,
    ) -> Result<(), Text> {
        self.env.check_cumulative(lower, upper)
    }

    /// Type check a universe type (Type_i)
    /// Ensures that Type_i : Type_{i+1}
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter
    pub fn check_universe_type(&mut self, level: UniverseLevel) -> Result<UniverseLevel, Text> {
        // Type_i has type Type_{i+1}
        let result = level.succ();

        // Add cumulative constraint
        self.add_universe_constraint(UniverseConstraint::StrictlyLess(level, result.clone()));

        Ok(result)
    }

    /// Check function type formation with universe polymorphism
    /// (x: A) -> B : Type_max(level(A), level(B))
    /// Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter
    pub fn check_function_universe(
        &mut self,
        param_types: &List<Type>,
        return_type: &Type,
    ) -> Result<UniverseLevel, Text> {
        let mut levels = List::new();

        // Get universe levels of all parameters
        for param_ty in param_types {
            levels.push(self.universe_of(param_ty)?);
        }

        // Get universe level of return type
        levels.push(self.universe_of(return_type)?);

        // Result is max of all levels
        let result = self.fresh_universe_var()?;
        self.env
            .universe_ctx_mut()
            .add_max_constraint(result.clone(), levels);

        Ok(result)
    }

    /// Check dependent pair (Sigma type) formation
    /// (x: A, B(x)) : Type_max(level(A), level(B))
    /// Sigma types (dependent pairs): (x: A, B(x)) where second component type depends on first value, refinement types desugar to Sigma
    pub fn check_sigma_universe(
        &mut self,
        base_type: &Type,
        dependent_type: &Type,
    ) -> Result<UniverseLevel, Text> {
        let base_level = self.universe_of(base_type)?;
        let dep_level = self.universe_of(dependent_type)?;

        let result = self.fresh_universe_var()?;
        self.env
            .universe_ctx_mut()
            .add_max_constraint(result.clone(), List::from(vec![base_level, dep_level]));

        Ok(result)
    }
}

impl Default for TypeContext {
    fn default() -> Self {
        Self::new()
    }
}

/// A protocol implementation record
#[derive(Debug, Clone)]
pub struct ProtocolImpl {
    pub protocol: Text,
    pub for_type: Text,
}

// =============================================================================
// DEFINITE ASSIGNMENT ANALYSIS
// Spec: L0-critical/memory-safety/uninitialized - Partial initialization detection
// =============================================================================

/// Initialization state for definite assignment analysis.
///
/// Tracks whether a variable is fully initialized, partially initialized,
/// or completely uninitialized. This enables detection of partial initialization
/// errors at compile time.
///
/// # Example States
///
/// ```verum
/// let x: Int; // x: Uninitialized
/// let tuple: (Int, Int, Int); // tuple: Uninitialized
/// tuple.0 = 1; // tuple: PartiallyInitialized(Tuple { [0] })
/// tuple.1 = 2; // tuple: PartiallyInitialized(Tuple { [0, 1] })
/// tuple.2 = 3; // tuple: FullyInitialized
/// ```
#[derive(Debug, Clone, PartialEq)]
pub enum InitState {
    /// Variable is completely uninitialized - no elements/fields have been assigned
    Uninitialized,
    /// Variable is partially initialized - some but not all elements/fields assigned
    PartiallyInitialized(PartialInit),
    /// Variable is fully initialized - all elements/fields assigned (or initialized via literal)
    FullyInitialized,
}

impl InitState {
    /// Check if this variable is fully initialized
    pub fn is_fully_initialized(&self) -> bool {
        matches!(self, InitState::FullyInitialized)
    }

    /// Check if this variable is completely uninitialized
    pub fn is_uninitialized(&self) -> bool {
        matches!(self, InitState::Uninitialized)
    }

    /// Check if a specific field is initialized (for records)
    pub fn is_field_initialized(&self, field: &Text) -> bool {
        match self {
            InitState::FullyInitialized => true,
            InitState::Uninitialized => false,
            InitState::PartiallyInitialized(partial) => match partial {
                PartialInit::Record { initialized, .. } => initialized.contains(field),
                _ => false,
            },
        }
    }

    /// Check if a specific index is initialized (for tuples/arrays)
    pub fn is_index_initialized(&self, index: usize) -> bool {
        match self {
            InitState::FullyInitialized => true,
            InitState::Uninitialized => false,
            InitState::PartiallyInitialized(partial) => match partial {
                PartialInit::Tuple { initialized, .. } | PartialInit::Array { initialized, .. } => {
                    initialized.contains(&index)
                }
                PartialInit::Record { .. } => false,
            },
        }
    }

    /// Get missing fields for error reporting
    pub fn missing_fields(&self) -> List<Text> {
        match self {
            InitState::Uninitialized => List::new(), // All missing but we don't know which
            InitState::FullyInitialized => List::new(),
            InitState::PartiallyInitialized(partial) => match partial {
                PartialInit::Record {
                    initialized,
                    required,
                } => required.difference(initialized).cloned().collect(),
                _ => List::new(),
            },
        }
    }

    /// Get missing indices for error reporting
    pub fn missing_indices(&self) -> List<usize> {
        match self {
            InitState::Uninitialized => List::new(), // All missing but we don't know which
            InitState::FullyInitialized => List::new(),
            InitState::PartiallyInitialized(partial) => match partial {
                PartialInit::Tuple { initialized, total } => {
                    (0..*total).filter(|i| !initialized.contains(i)).collect()
                }
                PartialInit::Array { initialized, len } => {
                    (0..*len).filter(|i| !initialized.contains(i)).collect()
                }
                _ => List::new(),
            },
        }
    }
}

/// Details of partial initialization for compound types.
#[derive(Debug, Clone, PartialEq)]
pub enum PartialInit {
    /// Tuple with some elements initialized
    ///
    /// Example: `tuple.0 = 1; tuple.1 = 2;` with total=3 gives initialized={0, 1}
    Tuple {
        /// Indices that have been initialized
        initialized: Set<usize>,
        /// Total number of elements in the tuple
        total: usize,
    },
    /// Array with some elements initialized
    ///
    /// Example: `arr[0] = 10; arr[1] = 20;` with len=5 gives initialized={0, 1}
    Array {
        /// Indices that have been initialized (only tracks statically known indices)
        initialized: Set<usize>,
        /// Total length of the array
        len: usize,
    },
    /// Record/struct with some fields initialized
    ///
    /// Example: `person.name = "Alice";` gives initialized={"name"}, required={"name", "age", "email"}
    Record {
        /// Fields that have been initialized
        initialized: Set<Text>,
        /// All required fields
        required: Set<Text>,
    },
}

impl PartialInit {
    /// Create partial init state for a tuple with given size
    pub fn tuple(total: usize) -> Self {
        PartialInit::Tuple {
            initialized: Set::new(),
            total,
        }
    }

    /// Create partial init state for an array with given length
    pub fn array(len: usize) -> Self {
        PartialInit::Array {
            initialized: Set::new(),
            len,
        }
    }

    /// Create partial init state for a record with given required fields
    pub fn record(required: Set<Text>) -> Self {
        PartialInit::Record {
            initialized: Set::new(),
            required,
        }
    }

    /// Mark a tuple/array index as initialized
    pub fn initialize_index(&mut self, index: usize) {
        match self {
            PartialInit::Tuple { initialized, .. } | PartialInit::Array { initialized, .. } => {
                initialized.insert(index);
            }
            PartialInit::Record { .. } => {}
        }
    }

    /// Mark a record field as initialized
    pub fn initialize_field(&mut self, field: Text) {
        if let PartialInit::Record { initialized, .. } = self {
            initialized.insert(field);
        }
    }

    /// Check if all elements/fields are now initialized
    pub fn is_complete(&self) -> bool {
        match self {
            PartialInit::Tuple { initialized, total } => initialized.len() == *total,
            PartialInit::Array { initialized, len } => initialized.len() == *len,
            PartialInit::Record {
                initialized,
                required,
            } => required.is_subset(initialized),
        }
    }
}

/// Initialization tracker for definite assignment analysis.
///
/// Tracks the initialization state of variables in the current scope.
/// Used during type checking to detect use of uninitialized or
/// partially initialized variables.
#[derive(Debug, Clone, Default)]
pub struct InitTracker {
    /// Maps variable names to their initialization state
    states: Map<Text, InitState>,
    /// Parent tracker (for nested scopes)
    parent: Maybe<Box<InitTracker>>,
}

impl InitTracker {
    /// Create a new initialization tracker
    pub fn new() -> Self {
        Self {
            states: Map::new(),
            parent: Maybe::None,
        }
    }

    /// Create a child tracker for a nested scope
    pub fn child(&self) -> Self {
        Self {
            states: Map::new(),
            parent: Maybe::Some(Box::new(self.clone())),
        }
    }

    /// Push a new scope (for entering blocks)
    pub fn push_scope(&mut self) {
        let old = std::mem::take(self);
        self.parent = Maybe::Some(Box::new(old));
    }

    /// Pop the current scope (for exiting blocks)
    pub fn pop_scope(&mut self) {
        if let Maybe::Some(parent) = self.parent.take() {
            *self = *parent;
        }
    }

    /// Register a new variable as uninitialized
    pub fn register_uninitialized(&mut self, name: impl Into<Text>) {
        self.states.insert(name.into(), InitState::Uninitialized);
    }

    /// Register a new variable as fully initialized (e.g., from literal or full assignment)
    pub fn register_initialized(&mut self, name: impl Into<Text>) {
        self.states.insert(name.into(), InitState::FullyInitialized);
    }

    /// Register a variable with partial initialization tracking for a tuple
    pub fn register_tuple(&mut self, name: impl Into<Text>, size: usize) {
        self.states.insert(
            name.into(),
            InitState::PartiallyInitialized(PartialInit::tuple(size)),
        );
    }

    /// Register a variable with partial initialization tracking for an array
    pub fn register_array(&mut self, name: impl Into<Text>, len: usize) {
        self.states.insert(
            name.into(),
            InitState::PartiallyInitialized(PartialInit::array(len)),
        );
    }

    /// Register a variable with partial initialization tracking for a record
    pub fn register_record(&mut self, name: impl Into<Text>, required_fields: Set<Text>) {
        self.states.insert(
            name.into(),
            InitState::PartiallyInitialized(PartialInit::record(required_fields)),
        );
    }

    /// Mark a field of a variable as initialized
    pub fn initialize_field(&mut self, var_name: &Text, field: Text) {
        if let Some(state) = self.states.get_mut(var_name) {
            match state {
                InitState::Uninitialized => {
                    // This shouldn't happen for records, but handle defensively
                }
                InitState::PartiallyInitialized(partial) => {
                    partial.initialize_field(field);
                    if partial.is_complete() {
                        *state = InitState::FullyInitialized;
                    }
                }
                InitState::FullyInitialized => {
                    // Already fully initialized, no-op
                }
            }
        } else if let Maybe::Some(ref mut parent) = self.parent {
            parent.initialize_field(var_name, field);
        }
    }

    /// Mark an index of a variable as initialized
    pub fn initialize_index(&mut self, var_name: &Text, index: usize) {
        if let Some(state) = self.states.get_mut(var_name) {
            match state {
                InitState::Uninitialized => {
                    // This shouldn't happen for tuples/arrays that need tracking
                }
                InitState::PartiallyInitialized(partial) => {
                    partial.initialize_index(index);
                    if partial.is_complete() {
                        *state = InitState::FullyInitialized;
                    }
                }
                InitState::FullyInitialized => {
                    // Already fully initialized, no-op
                }
            }
        } else if let Maybe::Some(ref mut parent) = self.parent {
            parent.initialize_index(var_name, index);
        }
    }

    /// Mark a variable as fully initialized (from whole-value assignment)
    pub fn mark_fully_initialized(&mut self, var_name: &Text) {
        if self.states.contains_key(var_name) {
            self.states
                .insert(var_name.clone(), InitState::FullyInitialized);
        } else if let Maybe::Some(ref mut parent) = self.parent {
            parent.mark_fully_initialized(var_name);
        }
    }

    /// Get the initialization state of a variable
    pub fn get_state(&self, var_name: &Text) -> Maybe<&InitState> {
        if let Some(state) = self.states.get(var_name) {
            Maybe::Some(state)
        } else if let Maybe::Some(ref parent) = self.parent {
            parent.get_state(var_name)
        } else {
            Maybe::None
        }
    }

    /// Check if a variable is fully initialized
    pub fn is_fully_initialized(&self, var_name: &Text) -> bool {
        match self.get_state(var_name) {
            Maybe::Some(state) => state.is_fully_initialized(),
            Maybe::None => true, // If not tracked, assume initialized (for non-tracked vars)
        }
    }

    /// Check if a specific field is initialized
    pub fn is_field_initialized(&self, var_name: &Text, field: &Text) -> bool {
        match self.get_state(var_name) {
            Maybe::Some(state) => state.is_field_initialized(field),
            Maybe::None => true, // If not tracked, assume initialized
        }
    }

    /// Check if a specific index is initialized
    pub fn is_index_initialized(&self, var_name: &Text, index: usize) -> bool {
        match self.get_state(var_name) {
            Maybe::Some(state) => state.is_index_initialized(index),
            Maybe::None => true, // If not tracked, assume initialized
        }
    }
}

// Tests moved to tests/ directory
