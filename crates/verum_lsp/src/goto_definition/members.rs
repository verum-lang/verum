//! A member is looked up on one proved receiver. Do not collapse a qualified
//! type or a type parameter onto an equally named local type.
use super::{Lookup, Target, checked_range, contains};
use crate::document::extract_type_base_name;
use tower_lsp::lsp_types::Range;
use verum_ast::{
    Expr, ExprKind, ImplDecl, Item, ItemKind, Module, PathSegment, Type, TypeDeclBody, TypeKind,
    decl::{ImplItemKind, ImplKind, ProtocolItem, ProtocolItemKind},
};
use verum_common::{List, Text, span_utils::lsp::lsp_position_to_offset};

// Path's Display uses "::", whereas the source registry keys use dots.
pub(super) fn path_name(segments: &[PathSegment]) -> Text {
    let mut value = Text::new();
    for segment in segments {
        if !value.is_empty() && !value.ends_with(".") {
            value.push('.');
        }
        value.push_str(match segment {
            PathSegment::Name(id) => id.as_str(),
            PathSegment::Cog => "cog",
            PathSegment::Super => "super",
            PathSegment::Relative => ".",
            PathSegment::SelfValue => "self",
        });
    }
    value
}

fn inferred_owner(mut ty: &verum_types::Type) -> Option<Text> {
    use verum_types::Type as T;
    loop {
        ty = match ty {
            T::Named { path, .. } => return Some(path_name(&path.segments)),
            T::CheckedReference { inner, .. }
            | T::UnsafeReference { inner, .. }
            | T::Reference { inner, .. }
            | T::Ownership { inner, .. }
            | T::Pointer { inner, .. }
            | T::VolatilePointer { inner, .. } => inner,
            T::Refined { base, .. } => base,
            _ => return extract_type_base_name(ty),
        }
    }
}

pub(super) fn declared_owner(mut ty: &Type) -> Option<Text> {
    loop {
        ty = match &ty.kind {
            TypeKind::Generic { base, .. } | TypeKind::Refined { base, .. } => base,
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. }
            | TypeKind::Pointer { inner, .. }
            | TypeKind::Ownership { inner, .. }
            | TypeKind::VolatilePointer { inner, .. } => inner,
            TypeKind::Path(path)
                if matches!(path.segments.as_slice(), [PathSegment::SelfValue]) =>
            {
                return Some("Self".into());
            }
            TypeKind::Path(path) => return Some(path_name(&path.segments)),
            other => return other.primitive_name().map(Text::from),
        };
    }
}

fn impl_owner(decl: &ImplDecl) -> Option<Text> {
    match &decl.kind {
        ImplKind::Inherent(ty) | ImplKind::Protocol { for_type: ty, .. } => declared_owner(ty),
    }
}

fn protocol_member(
    target: &mut Target,
    entries: &[ProtocolItem],
    name: &str,
    instance: bool,
    call: bool,
) {
    for entry in entries {
        let id = match &entry.kind {
            ProtocolItemKind::Function { decl, .. } if decl.is_method() == instance => &decl.name,
            ProtocolItemKind::Const { name, .. } | ProtocolItemKind::Type { name, .. }
                if !instance && !call =>
            {
                name
            }
            _ => continue,
        };
        if id.as_str() == name {
            target.add(id.span);
        }
    }
}

/// Contract expressions are not children in the general statement visitor.
pub(super) fn contract_at(item: &Item, offset: u32) -> Option<&Expr> {
    let func = match &item.kind {
        ItemKind::Function(func) => func,
        ItemKind::Impl(decl) => decl.items.iter().find_map(|entry| match &entry.kind {
            ImplItemKind::Function(func) if contains(func.span, offset) => Some(func),
            _ => None,
        })?,
        _ => return None,
    };
    func.requires
        .iter()
        .chain(func.ensures.iter())
        .find(|expr| contains(expr.span, offset))
}

/// Use the original owner token, including when a mount changed its spelling.
/// An implementation in a different source cannot be inferred from this file.
pub(crate) fn member_in_source(
    module: &Module,
    source: &str,
    owner_range: Range,
    name: &str,
    instance: bool,
    call: bool,
) -> Option<Range> {
    let offset = lsp_position_to_offset(owner_range.start, source)?;
    let owner = module
        .items
        .iter()
        .filter_map(|item| item.kind.type_or_protocol_name())
        .find(|id| {
            id.span.start as usize == offset
                && checked_range(source, id.as_str(), id.span) == Some(owner_range)
        })?;
    let Target::Local(span) = declared_member(module, owner.as_str(), name, instance, call) else {
        return None;
    };
    checked_range(source, name, span)
}

/// The same owner and member rules apply to live documents and archived
/// source. Keep evidence of collisions rather than selecting the first impl.
fn declared_member(module: &Module, owner: &str, name: &str, instance: bool, call: bool) -> Target {
    let mut owner = Text::from(owner);
    for _ in 0..64 {
        let mut target = Target::Missing;
        let mut alias = None;
        let mut local = false;
        for item in &module.items {
            match &item.kind {
                ItemKind::Type(ty) if ty.name.as_str() == owner.as_str() => {
                    if local {
                        return Target::Ambiguous;
                    }
                    local = true;
                    match &ty.body {
                        TypeDeclBody::Record(fields) if instance && !call => {
                            for field in fields.iter().filter(|f| f.name.as_str() == name) {
                                target.add(field.name.span);
                            }
                        }
                        TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants)
                            if !instance =>
                        {
                            for variant in variants.iter().filter(|v| v.name.as_str() == name) {
                                target.add(variant.name.span);
                            }
                        }
                        TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body) => {
                            protocol_member(&mut target, &body.items, name, instance, call);
                        }
                        TypeDeclBody::Alias(ty) => alias = declared_owner(ty),
                        _ => {}
                    }
                }
                ItemKind::Protocol(protocol) if protocol.name.as_str() == owner.as_str() => {
                    if local {
                        return Target::Ambiguous;
                    }
                    local = true;
                    protocol_member(&mut target, &protocol.items, name, instance, call);
                }
                ItemKind::Impl(decl)
                    if (call || !instance)
                        && impl_owner(decl).as_deref() == Some(owner.as_str()) =>
                {
                    for entry in &decl.items {
                        let id = match &entry.kind {
                            ImplItemKind::Function(func) if func.is_method() == instance => {
                                &func.name
                            }
                            ImplItemKind::Const { name, .. } | ImplItemKind::Type { name, .. }
                                if !instance && !call =>
                            {
                                name
                            }
                            _ => continue,
                        };
                        if id.as_str() == name {
                            target.add(id.span);
                        }
                    }
                }
                _ => {}
            }
        }
        if !matches!(target, Target::Missing) {
            return target;
        }
        // Only transparent aliases inherit members. A cycle cannot create one.
        match alias {
            Some(underlying) => owner = underlying,
            None if local => return Target::Ambiguous,
            None => {
                return Target::Member {
                    owner,
                    instance,
                    call,
                };
            }
        }
    }
    Target::Ambiguous
}

enum Receiver {
    Value(Text),
    Prefix(Text),
    Unknown,
}

impl Lookup<'_> {
    pub(super) fn implementation(&mut self, decl: &ImplDecl) {
        self.self_owner = impl_owner(decl);
        self.generics(&decl.generics);
        if let ImplKind::Protocol { protocol, .. } = &decl.kind {
            self.path(protocol, true);
        }
        for item in &decl.items {
            match &item.kind {
                ImplItemKind::Const { name, .. } | ImplItemKind::Type { name, .. } => {
                    self.declare(name)
                }
                _ => {}
            }
        }
    }

    pub(super) fn static_member(&self, owner: &str, name: &str, call: bool) -> Target {
        if self.generics.get_borrowed(owner).is_some() {
            return Target::Ambiguous;
        }
        let owner = if owner == "Self" {
            self.self_owner.as_deref().unwrap_or(owner)
        } else {
            owner
        };
        declared_member(self.module, owner, name, false, call)
    }

    pub(super) fn field(&self, owner: &str, name: &str) -> Target {
        self.instance_member(owner, name, false)
    }

    fn instance_member(&self, owner: &str, name: &str, call: bool) -> Target {
        if self.generics.get_borrowed(owner).is_some() {
            return Target::Ambiguous;
        }
        let owner = if owner == "Self" {
            self.self_owner.as_deref().unwrap_or(owner)
        } else {
            owner
        };
        declared_member(self.module, owner, name, true, call)
    }

    // A dotted chain may be a fully qualified declaration or a value.
    // Preserve the complete prefix for the registry, never a guessed suffix.
    fn external_prefix(&self, mut receiver: &Expr) -> Option<Text> {
        let mut fields = List::new();
        while let ExprKind::Field { expr, field } = &receiver.kind {
            fields.push(field.as_str());
            receiver = expr;
        }
        let ExprKind::Path(path) = &receiver.kind else {
            return None;
        };
        if let Some(id) = path.as_ident() {
            if id.as_str() == "Self" || !matches!(self.name(id.as_str(), false), Target::Missing) {
                return None;
            }
        } else if matches!(path.segments.first(), Some(PathSegment::SelfValue)) {
            return None;
        }
        let mut prefix = path_name(&path.segments);
        while let Some(name) = fields.pop() {
            prefix.push('.');
            prefix.push_str(name);
        }
        Some(prefix)
    }

    fn inferred_receiver(&self, ty: &verum_types::Type) -> Option<Text> {
        let owner = inferred_owner(ty)?;
        // The checker qualifies a named result even inside its defining module.
        // Only a verified local owner may lose its prefix. An unrelated module
        // can declare the same short name and field with a different type.
        if let Some((module, name)) = owner.rsplit_once('.')
            && self.document.project_module_path.as_deref() == Some(module)
        {
            return Some(name.into());
        }
        Some(owner)
    }

    fn receiver(&self, mut receiver: &Expr) -> Receiver {
        while let ExprKind::Paren(inner) = &receiver.kind {
            receiver = inner;
        }
        if let ExprKind::Path(path) = &receiver.kind {
            let root = match path.segments.as_slice() {
                [PathSegment::SelfValue] => "self",
                [PathSegment::Name(id)] => id.as_str(),
                _ => {
                    return self
                        .external_prefix(receiver)
                        .map_or(Receiver::Unknown, Receiver::Prefix);
                }
            };
            if let Some(binding) = self.values.get_borrowed(root) {
                let Some(binding) = binding else {
                    return Receiver::Unknown;
                };
                let owner = binding.owner.clone().or_else(|| {
                    self.document
                        .local_bindings
                        .iter()
                        .find(|local| {
                            local.name.as_str() == root
                                && local.def_span.start <= binding.name.start
                                && binding.name.end <= local.def_span.end
                        })
                        .and_then(|local| self.inferred_receiver(&local.ty))
                });
                return owner.map_or(Receiver::Unknown, Receiver::Value);
            }
            for item in &self.module.items {
                let ty = match &item.kind {
                    ItemKind::Const(decl) if decl.name.as_str() == root => &decl.ty,
                    ItemKind::Static(decl) if decl.name.as_str() == root => &decl.ty,
                    _ => continue,
                };
                if matches!(self.top(root, false), Target::Ambiguous) {
                    return Receiver::Unknown;
                }
                return declared_owner(ty).map_or(Receiver::Unknown, Receiver::Value);
            }
            return Receiver::Prefix(root.into());
        }
        if let Some(prefix) = self.external_prefix(receiver) {
            return Receiver::Prefix(prefix);
        }
        // Inner tokens of a chained receiver may have a different type.
        // Only type evidence attached to the complete expression is valid.
        let owner = self
            .document
            .expr_types
            .iter()
            .find(|(span, _)| *span == receiver.span)
            .and_then(|(_, ty)| self.inferred_receiver(ty));
        owner.map_or(Receiver::Unknown, Receiver::Value)
    }

    pub(super) fn member(&self, receiver: &Expr, name: &str, call: bool) -> Target {
        match self.receiver(receiver) {
            Receiver::Value(owner) => self.instance_member(&owner, name, call),
            Receiver::Prefix(prefix) => self.static_member(&prefix, name, call),
            Receiver::Unknown => Target::Ambiguous,
        }
    }

    // A bare constructor belongs to the scrutinee type, not the union of
    // all variants in this file. Only an actual value proves that owner.
    pub(super) fn constructor(&self, subject: &Expr, name: &str) -> Target {
        match self.receiver(subject) {
            Receiver::Value(owner) => self.static_member(&owner, name, false),
            _ => self.name(name, false),
        }
    }
}
