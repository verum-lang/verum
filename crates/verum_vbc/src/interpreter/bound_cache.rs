//! Per-VM protocol declarations and resolved calls for closed type applications.
mod application;
mod instance;
pub(super) mod layout;
pub(super) mod prefix;

use crate::instruction::{Reg, RegRange};
use crate::interpreter::dispatch_table::conventions::Receiver;
use crate::module::BoundMethodResult;
use crate::types::{ProtocolId, StringId, TypeId, TypeRef};
use crate::{FunctionId, VbcModule};
use application::{Application, Specialization};
use std::sync::{Arc, Weak};
use verum_common::{List, Maybe};

const SLOTS: usize = 256;

#[inline]
fn slot(receiver: TypeId, selector: StringId, tag: u8) -> usize {
    let hash = receiver.0.wrapping_mul(0x9e37_79b1)
        ^ selector.0.wrapping_mul(0x85eb_ca77)
        ^ u32::from(tag);
    (hash ^ (hash >> 16)) as usize & (SLOTS - 1)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Key {
    receiver: TypeId,
    selector: StringId,
    arity: u8,
}

impl Key {
    /// Only the concrete, witness-free form is completely described by
    /// these three IDs. Applied protocols and generic methods use the resolver.
    #[inline]
    fn new(
        receiver: &TypeRef,
        selector: StringId,
        arity: u8,
        protocol: Maybe<&TypeRef>,
        witnesses: &[TypeRef],
    ) -> Maybe<Self> {
        match (receiver, protocol, witnesses) {
            (TypeRef::Concrete(id), None, []) => Some(Self {
                receiver: *id,
                selector,
                arity,
            }),
            _ => None,
        }
    }

    #[inline]
    fn slot(self) -> usize {
        slot(self.receiver, self.selector, self.arity)
    }
}

#[derive(Clone, Copy, Debug)]
struct Member {
    head: TypeId,
    selector: StringId,
    protocol: ProtocolId,
    static_only: bool,
    parameterized: bool,
}

// The selector is always the original StringId in this exact module.
// An owner means "type name + last selector component". Without an owner
// this is the verbatim selector. Never cache a rewritten dispatch name here.
#[derive(Clone, Copy, Debug)]
struct NameAnswer {
    owner: Maybe<TypeId>,
    selector: StringId,
    target: Maybe<FunctionId>,
}

/// Monomorphic site-level cache entry for plain heap-receiver `CallM`
/// dispatches (direct regular heap pointers or live CBGR register refs to
/// nominal/user/stdlib heap objects whose `ObjectHeader` type & flags match) (T6610).
///
/// Stores ONLY immutable bytecode/declaration facts for one `(caller, call_pc)`
/// in the bound `VbcModule` image; never stores addresses, slots, or witnesses.
#[derive(Clone, Copy, Debug)]
pub(in crate::interpreter) struct PlainHeapCall {
    pub caller: FunctionId,
    pub call_pc: u32,
    pub resume: u32,
    pub receiver_type_id: TypeId,
    pub receiver_flags: u16,
    pub was_direct_ptr: bool,
    pub target: FunctionId,
    pub registers: u16,
    pub shape: Receiver,
    pub dst: Reg,
    pub receiver_reg: Reg,
    pub args: RegRange,
}

impl PlainHeapCall {
    #[inline]
    fn slot(caller: FunctionId, call_pc: u32) -> usize {
        let key = caller.0.wrapping_mul(0x85eb_ca77) ^ call_pc.wrapping_mul(0x9e37_79b1);
        (key ^ (key >> 16)) as usize & (SLOTS - 1)
    }
}

#[derive(Debug, Default)]
pub(super) struct BoundCache {
    // Keep the allocation identity alive without retaining its contents.
    // A replacement (including Arc::make_mut) cannot reuse this address.
    owner: Weak<VbcModule>,
    slots: List<Maybe<(Key, FunctionId)>>,
    members: List<Maybe<Member>>,
    names: List<Maybe<NameAnswer>>,
    applications: List<Maybe<Specialization>>,
    instances: List<Maybe<instance::Instance>>,
    witnessed: List<Maybe<instance::Instance>>,
    #[cfg(test)]
    witness_scans: usize,
    prefixes: List<Maybe<(prefix::Site, prefix::Plan)>>,
    generic_prefixes: List<Maybe<(prefix::Site, crate::types::TypeParamId, TypeId, prefix::Plan)>>,
    plain_heap: List<Maybe<PlainHeapCall>>,
    layouts: List<Maybe<layout::Answer>>,
    #[cfg(test)]
    pub(super) layout_hits: usize,
    #[cfg(test)]
    application_hits: usize,
    #[cfg(test)]
    owner_hits: usize,
    #[cfg(test)]
    owner_scans: usize,
}

impl BoundCache {
    #[inline]
    fn lookup(&self, module: &Arc<VbcModule>, key: Key) -> Maybe<FunctionId> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let (stored, target) = (*self.slots.get(key.slot())?)?;
        (stored == key).then_some(target)
    }

    fn prepare(&mut self, module: &Arc<VbcModule>) {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            self.slots.clear();
            self.members.clear();
            self.names.clear();
            self.applications.clear();
            self.instances.clear();
            self.witnessed.clear();
            self.prefixes.clear();
            self.generic_prefixes.clear();
            self.plain_heap.clear();
            self.layouts.clear();
            self.owner = Arc::downgrade(module);
        }
    }

    #[inline]
    pub(in crate::interpreter) fn plain_heap_call(
        &self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        call_pc: u32,
    ) -> Maybe<PlainHeapCall> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let hit = (*self.plain_heap.get(PlainHeapCall::slot(caller, call_pc))?)?;
        (hit.caller == caller && hit.call_pc == call_pc).then_some(hit)
    }

    pub(in crate::interpreter) fn record_plain_heap_call(
        &mut self,
        module: &Arc<VbcModule>,
        entry: PlainHeapCall,
    ) {
        self.prepare(module);
        if self.plain_heap.is_empty() {
            self.plain_heap.resize(SLOTS, None);
        }
        let idx = PlainHeapCall::slot(entry.caller, entry.call_pc);
        self.plain_heap[idx] = Some(entry);
    }

    /// Memoize only the module's text lookup (including misses). Protocol
    /// selection, arity, receiver conventions and witnesses stay at the call.
    #[inline]
    pub(in crate::interpreter) fn named_function(
        &mut self,
        module: &Arc<VbcModule>,
        owner: Maybe<TypeId>,
        selector: StringId,
    ) -> Maybe<FunctionId> {
        // The VM's behavior switches are fixed at process startup. Preserve
        // the module's presence test even for a non-Unicode value.
        static SCAN: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let scan = *SCAN.get_or_init(|| std::env::var_os("VERUM_NO_FN_INDEX").is_some());
        let index = slot(owner.unwrap_or(TypeId(0)), selector, u8::from(owner.is_some()));
        if !scan
            && self.owner.as_ptr() == Arc::as_ptr(module)
            && let Some(Some(hit)) = self.names.get(index)
            && hit.owner == owner
            && hit.selector == selector
        {
            return hit.target;
        }
        let name = module.get_string(selector).unwrap_or("");
        let target = match owner {
            Some(id) => module
                .get_type(id)
                .and_then(|ty| module.get_string(ty.name))
                .and_then(|ty| {
                    let member = VbcModule::last_segment(name);
                    module.find_function_by_name(&format!("{ty}.{member}"))
                }),
            None => module.find_function_by_name(name),
        };
        if scan {
            return target;
        }
        self.prepare(module);
        if self.names.is_empty() {
            self.names.resize(SLOTS, None);
        }
        self.names[index] = Some(NameAnswer { owner, selector, target });
        target
    }

    /// Record positive results only, after checking all candidate rows and
    /// confirming the chosen body requires no synthesized type arguments.
    fn record(&mut self, module: &Arc<VbcModule>, key: Key, target: FunctionId) {
        self.prepare(module);
        if self.slots.is_empty() {
            self.slots.resize(SLOTS, None);
        }
        self.slots[key.slot()] = Some((key, target));
    }

    /// Called after dynamic receiver resolution and witness validation.
    /// Only the selector result is reusable. Every call still enters a fresh
    /// frame and transfers its own values, witnesses and access grants.
    #[inline]
    pub(super) fn dispatch(
        &mut self,
        module: &Arc<VbcModule>,
        receiver: &TypeRef,
        selector: StringId,
        arity: u8,
        applied: Maybe<&TypeRef>,
        witnesses: &[TypeRef],
    ) -> BoundMethodResult {
        if let Some(key) = Key::new(receiver, selector, arity, applied, witnesses) {
            if let Some(target) = self.lookup(module, key) {
                return Ok(Some((target, Default::default())));
            }
            let found = self.resolve(module, receiver, selector, arity, applied, witnesses)?;
            if let Some((target, arguments)) = &found
                && arguments.is_empty()
            {
                self.record(module, key, *target);
            }
            return Ok(found);
        }

        let key = Application::new(receiver, selector, arity, applied, witnesses);
        if let Some(key) = key
            && self.owner.as_ptr() == Arc::as_ptr(module)
            && let Some(Some(hit)) = self.applications.get(key.slot())
            && hit.key == key
        {
            #[cfg(test)]
            {
                self.application_hits += 1;
            }
            return Ok(Some((hit.target, hit.arguments().collect())));
        }
        let found = self.resolve(module, receiver, selector, arity, applied, witnesses)?;
        if let Some(key) = key
            && let Some((target, arguments)) = &found
            && let Some(entry) = Specialization::new(key, *target, arguments)
        {
            self.prepare(module);
            if self.applications.is_empty() {
                self.applications.resize(SLOTS, None);
            }
            self.applications[key.slot()] = Some(entry);
        }
        Ok(found)
    }

    /// The selector names both the qualifier and member in this module. Cache
    /// only their unique declaration for this exact nominal step. The actual
    /// implementation and all type arguments are resolved on every call.
    fn resolve(
        &mut self,
        module: &Arc<VbcModule>,
        receiver: &TypeRef,
        selector: StringId,
        arity: u8,
        applied: Maybe<&TypeRef>,
        witnesses: &[TypeRef],
    ) -> BoundMethodResult {
        module.bound_protocol_method(
            receiver,
            selector,
            arity,
            applied,
            witnesses,
            &mut |head, qualifier, name, static_only| {
                let index = slot(head, selector, u8::from(static_only));
                if self.owner.as_ptr() == Arc::as_ptr(module)
                    && let Some(Some(member)) = self.members.get(index)
                    && member.head == head
                    && member.selector == selector
                    && member.static_only == static_only
                {
                    #[cfg(test)]
                    {
                        self.owner_hits += 1;
                    }
                    return Ok(Some((member.protocol, member.parameterized)));
                }
                #[cfg(test)]
                {
                    self.owner_scans += 1;
                }
                let selected = module.protocol_member_owner(head, qualifier, name, static_only)?;
                if let Some((protocol, parameterized)) = selected {
                    self.prepare(module);
                    if self.members.is_empty() {
                        self.members.resize(SLOTS, None);
                    }
                    self.members[index] = Some(Member {
                        head,
                        selector,
                        protocol,
                        static_only,
                        parameterized,
                    });
                }
                Ok(selected)
            },
        )
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/bound_cache.rs"]
mod tests;
