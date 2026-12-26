//! Structural identity for a small, closed subset of nominal applications.
//! The representation is injective on this subset. A slot collision costs
//! a miss, never a change in the selected implementation. No recursive type
//! comparison, hashing or cloning is performed on unbounded user input.
use super::{FunctionId, Maybe, StringId, TypeId, TypeRef};
use crate::interpreter::stack::ConcreteArguments;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Nominal {
    Concrete(TypeId),
    Applied(TypeId, ConcreteArguments),
}

impl Nominal {
    pub(super) fn closed(ty: &TypeRef) -> Maybe<Self> {
        match ty {
            TypeRef::Concrete(id) => Some(Self::Concrete(*id)),
            TypeRef::Instantiated { base, args } => {
                Some(Self::Applied(*base, ConcreteArguments::from_witnesses(args)?))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Application {
    receiver: Nominal,
    selector: StringId,
    arity: u8,
    protocol: Maybe<Nominal>,
    witnesses: ConcreteArguments,
}

impl Application {
    pub(super) fn new(
        receiver: &TypeRef,
        selector: StringId,
        arity: u8,
        protocol: Maybe<&TypeRef>,
        witnesses: &[TypeRef],
    ) -> Maybe<Self> {
        Some(Self {
            receiver: Nominal::closed(receiver)?,
            selector,
            arity,
            protocol: match protocol {
                Some(ty) => Some(Nominal::closed(ty)?),
                None => None,
            },
            witnesses: ConcreteArguments::from_witnesses(witnesses)?,
        })
    }

    pub(super) fn slot(&self) -> usize {
        let head = match self.receiver {
            Nominal::Concrete(id) | Nominal::Applied(id, _) => id,
        };
        super::slot(head, self.selector, self.arity)
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Specialization {
    pub(super) key: Application,
    pub(super) target: FunctionId,
    // These are the resolver's *output* arguments in declaration order.
    // They need not be the inputs or even have the same arity.
    arguments: ConcreteArguments,
}

impl Specialization {
    pub(super) fn new(key: Application, target: FunctionId, args: &[TypeRef]) -> Maybe<Self> {
        Some(Self {
            key,
            target,
            arguments: ConcreteArguments::from_witnesses(args)?,
        })
    }

    pub(super) fn arguments(&self) -> impl ExactSizeIterator<Item = TypeRef> {
        let ids: &[TypeId] = match &self.arguments {
            ConcreteArguments::Empty => &[],
            ConcreteArguments::One(a) => std::slice::from_ref(a),
            ConcreteArguments::Two(ids) => ids,
        };
        ids.iter().copied().map(TypeRef::Concrete)
    }
}
