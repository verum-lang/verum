use crate::{
    FunctionDecl, FunctionParamKind, Type, TypeDecl, TypeDeclBody, TypeKind,
    decl::VariantData,
    ty::{GenericParam, GenericParamKind},
    visitor::{Visitor, walk_type},
};
use std::{borrow::Borrow, hash::Hash, ops::Deref, sync::OnceLock};
use verum_common::{List, Map, OrderedMap, Set, Text};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
enum Position {
    #[default]
    Supplies,
    Receives,
    ReadWrite,
}

impl Position {
    fn argument(self) -> Self {
        match self {
            Self::Supplies => Self::Receives,
            Self::Receives => Self::Supplies,
            Self::ReadWrite => Self::ReadWrite,
        }
    }
}

#[derive(Debug, Default)]
struct Shape<const PATHS: bool = true> {
    pure: bool,
    paths: Set<(Text, Position)>,
    scratch: List<Text>,
    position: Position,
    depth: usize,
    nodes: usize,
    exceeded: bool,
}

impl<const PATHS: bool> Visitor for Shape<PATHS> {
    fn visit_type(&mut self, ty: &Type) {
        if self.pure || self.exceeded {
            return;
        }
        self.nodes += 1;
        if self.nodes > 65_536 || self.depth >= 128 {
            self.exceeded = true;
            return;
        }
        let position = self.position;
        self.depth += 1;
        match &ty.kind {
            TypeKind::PureCallable(inner) => {
                self.pure = position != Position::Receives;
                if !self.pure {
                    self.visit_type(inner);
                }
            }
            TypeKind::Function {
                params,
                return_type,
                ..
            }
            | TypeKind::Rank2Function {
                params,
                return_type,
                ..
            } => {
                self.position = position.argument();
                for parameter in params {
                    self.visit_type(parameter);
                }
                self.position = position;
                self.visit_type(return_type);
            }
            TypeKind::Reference {
                mutable: true,
                inner,
            }
            | TypeKind::CheckedReference {
                mutable: true,
                inner,
            }
            | TypeKind::UnsafeReference {
                mutable: true,
                inner,
            }
            | TypeKind::Pointer {
                mutable: true,
                inner,
            }
            | TypeKind::VolatilePointer {
                mutable: true,
                inner,
            } => {
                self.position = Position::ReadWrite;
                self.visit_type(inner);
            }
            TypeKind::Generic { base, args } => {
                self.visit_type(base);
                // A nominal may retain, call or mutate its type argument.
                // An incoming aggregate can therefore supply values to the
                // callbacks it carries, including a callback stored in a field.
                self.position = Position::ReadWrite;
                for arg in args {
                    match arg {
                        crate::ty::GenericArg::Type(ty) => self.visit_type(ty),
                        crate::ty::GenericArg::Binding(binding) => self.visit_type(&binding.ty),
                        _ => {}
                    }
                }
            }
            TypeKind::Path(_) if !PATHS => {}
            TypeKind::Path(path) => {
                let mut name = self.scratch.pop().unwrap_or_default();
                path.write_source(|part| name.push_str(part));
                self.paths.insert((name, position));
            }
            _ => walk_type(self, ty),
        }
        self.depth -= 1;
        self.position = position;
    }

    // Terms in refinements, array lengths and indices do not become stored values.
    fn visit_expr(&mut self, _: &crate::Expr) {}
}

impl<const PATHS: bool> Shape<PATHS> {
    fn remove_parameters(&mut self, parameters: &[GenericParam]) {
        for parameter in parameters {
            if let GenericParamKind::Type { name, .. } = &parameter.kind {
                self.remove_parameter(&name.name);
            }
        }
    }

    fn remove_parameter(&mut self, name: &str) {
        self.paths.retain(|(path, _)| {
            !path
                .as_str()
                .strip_prefix(name)
                .is_some_and(|tail| tail.is_empty() || tail.starts_with('.'))
        });
    }

    fn boundary(function: &FunctionDecl) -> Self {
        let mut shape = Self::default();
        shape.visit_boundary(function);
        shape
    }

    fn visit_boundary(&mut self, function: &FunctionDecl) {
        if let Some(result) = &function.return_type {
            self.visit_type(result);
        }
        self.position = Position::Receives;
        for parameter in &function.params {
            match &parameter.kind {
                FunctionParamKind::Regular { ty, .. } => self.visit_type(ty),
                _ if !PATHS => {}
                kind => {
                    let position = match kind {
                        FunctionParamKind::SelfRefMut
                        | FunctionParamKind::SelfRefCheckedMut
                        | FunctionParamKind::SelfRefUnsafeMut
                        | FunctionParamKind::SelfOwnMut => Position::ReadWrite,
                        _ => Position::Receives,
                    };
                    let mut name = self.scratch.pop().unwrap_or_default();
                    name.push_str("Self");
                    self.paths.insert((name, position));
                }
            }
        }
        if PATHS {
            self.remove_parameters(&function.generics);
        }
    }

    fn stored(declaration: &TypeDecl, position: Position) -> Self {
        let mut shape = Self {
            position,
            ..Self::default()
        };
        match &declaration.body {
            TypeDeclBody::Alias(ty)
            | TypeDeclBody::Newtype(ty)
            | TypeDeclBody::Quotient { base: ty, .. } => shape.visit_type(ty),
            TypeDeclBody::Tuple(fields) | TypeDeclBody::SigmaTuple(fields) => {
                for field in fields {
                    shape.visit_type(field);
                }
            }
            TypeDeclBody::Record(fields) => {
                for field in fields {
                    shape.visit_type(&field.ty);
                }
            }
            TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants) => {
                for variant in variants {
                    match &variant.data {
                        Some(VariantData::Tuple(fields)) => {
                            for field in fields {
                                shape.visit_type(field);
                            }
                        }
                        Some(VariantData::Record(fields)) => {
                            for field in fields {
                                shape.visit_type(&field.ty);
                            }
                        }
                        None => {}
                    }
                }
            }
            TypeDeclBody::Unit | TypeDeclBody::Protocol(_) | TypeDeclBody::Coinductive(_) => {}
        }
        shape.remove_parameters(&declaration.generics);
        shape
    }
}

pub(super) fn explicit_pure_result(function: &FunctionDecl) -> bool {
    // The explicit evidence check observes only purity and traversal limits.
    // Keep visiting every nested type, without spelling nominal paths that
    // are resolved independently by the caller's declaration catalog.
    let shape = Shape::<false>::boundary(function);
    shape.pure || shape.exceeded
}

pub fn can_supply_nominal_pure_output(function: &FunctionDecl) -> bool {
    !Shape::<true>::boundary(function).paths.is_empty()
}

enum Edge<Scope, K, S> {
    Leaf,
    MissingProvider,
    Stored(Scope, K, S),
}

/// This state belongs to one traversal at a time. A catalog can lend the
/// storage to successive declarations, never the previous visit decisions.
#[derive(Debug)]
struct Traversal<Scope, K, S> {
    boundary: Shape,
    pending: List<(Scope, S)>,
    visited: Set<(K, Position)>,
    scope: Text,
}

impl<Scope, K: Eq + Hash, S> Traversal<Scope, K, S> {
    fn new() -> Self {
        Self {
            boundary: Shape::default(),
            pending: List::new(),
            visited: Set::new(),
            scope: Text::new(),
        }
    }

    fn reset(&mut self) {
        // Hash table iteration / clearing is capacity sensitive. Do not
        // charge a rare wide declaration to every subsequent small one.
        if self.visited.capacity() > 128
            || self.boundary.paths.capacity() > 128
            || self.pending.capacity() > 128
            || self.scope.capacity() > 1024
        {
            *self = Self::new();
            return;
        }
        self.pending.clear();
        self.visited.clear();
        self.scope.clear();
        let Shape { paths, scratch, .. } = &mut self.boundary;
        for (mut name, _) in paths.drain() {
            if name.capacity() <= 256 && scratch.len() < 32 {
                name.clear();
                scratch.push(name);
            }
        }
        self.boundary = Shape {
            paths: std::mem::take(paths),
            scratch: std::mem::take(scratch),
            ..Shape::default()
        };
    }
}

/// Traverse only data representations. Visiting a nominal once per direction
/// closes recursive records while keeping callback arguments contravariant.
fn follows_pure_value<S: Borrow<Shape>, K: Eq + Hash, Scope: AsRef<str>>(
    traversal: &mut Traversal<Scope, K, S>,
    function: &FunctionDecl,
    owner: &str,
    mut expand: impl FnMut(&Text, &Text, Position) -> Edge<Scope, K, S>,
    require_resolved: bool,
) -> bool {
    traversal.reset();
    let Traversal {
        boundary,
        pending,
        visited,
        scope,
    } = traversal;
    boundary.visit_boundary(function);
    if boundary.paths.is_empty() {
        return boundary.pure || boundary.exceeded;
    }
    scope.push_str(owner);
    let mut current: Option<S> = None;
    let mut nodes = 0;
    loop {
        // Shape storage can be shared. Visits and the full cost of every
        // expanded shape still belong to this one callable check.
        let shape = current.as_ref().map_or(&*boundary, Borrow::borrow);
        nodes += shape.nodes;
        if shape.pure || shape.exceeded || nodes > 65_536 || visited.len() > 4096 {
            return true;
        }
        for (name, position) in &shape.paths {
            let position = *position;
            match expand(scope, name, position) {
                Edge::Stored(declaring_scope, key, next) => {
                    if visited.insert((key, position)) {
                        pending.push((declaring_scope, next));
                    }
                }
                Edge::MissingProvider => return true,
                // Local binders, receiver projections and intrinsic leaves do
                // not introduce a nominal declaration. An explicitly foreign
                // carrier still needs its provider when it supplies a value.
                Edge::Leaf
                    if require_resolved
                        && position != Position::Receives
                        && name.contains(".")
                        && !name.starts_with("Self.") =>
                {
                    return true;
                }
                Edge::Leaf => {}
            }
        }
        let Some(next) = pending.pop() else {
            return false;
        };
        scope.clear();
        scope.push_str(next.0.as_ref());
        current = Some(next.1);
    }
}

/// The producer can inspect declarations in its source registry. An opaque
/// dependency is covered by the body's completed check when it cannot be
/// inspected yet. A scalar-only local record needs no additional receipt.
pub fn source_supplies_pure_value<D: Deref<Target = TypeDecl>>(
    function: &FunctionDecl,
    scope: &str,
    mut find: impl FnMut(&str, &str) -> Option<(D, Text)>,
) -> bool {
    follows_pure_value(
        &mut Traversal::new(),
        function,
        scope,
        |scope, name, position| {
            let Some((declaration, owner)) = find(scope, name) else {
                return Edge::Leaf;
            };
            let key = verum_common::qualified_name::qualify_module_name(
                &owner,
                declaration.name.as_str(),
            );
            Edge::Stored(owner, key, Shape::stored(&declaration, position))
        },
        true,
    )
}

// A representation depends on its declaration and direction only. The
// owning catalog bounds the lifetime and number of entries. Replacing a
// declaration drops its cells. No path resolution, receiver or verdict is
// cached. Building a shape visits local syntax and never resolves a nominal,
// so even mutually recursive types cannot re-enter a cell.
#[derive(Debug)]
struct Representation<T> {
    data: T,
    shapes: [OnceLock<Box<Shape>>; 3],
}

impl<T> Representation<T> {
    fn new(data: T) -> Self {
        Self {
            data,
            shapes: Default::default(),
        }
    }

    fn shape(&self, position: Position, build: impl FnOnce(&T) -> Shape) -> &Shape {
        let cell = &self.shapes[position as usize];
        cell.get_or_init(|| Box::new(build(&self.data)))
    }
}

fn declaring_scope(key: &Text) -> &str {
    key.rsplit_once('.').map_or("", |(scope, _)| scope)
}

type Storage = (List<Type>, List<Text>, bool);

/// Resolve an archive's stored values in the scope of each declaring module.
#[derive(Debug)]
pub struct NominalPureOutputs<'a> {
    declarations: Map<Text, Representation<&'a TypeDecl>>,
    archived_storage: Map<Text, Representation<Storage>>,
    bindings: &'a OrderedMap<Text, OrderedMap<Text, Option<Text>>>,
    complete_catalog: bool,
}

impl<'a> NominalPureOutputs<'a> {
    pub fn new(
        bindings: &'a OrderedMap<Text, OrderedMap<Text, Option<Text>>>,
        complete_catalog: bool,
    ) -> Self {
        Self {
            declarations: Map::new(),
            archived_storage: Map::new(),
            bindings,
            complete_catalog,
        }
    }

    pub fn add(&mut self, key: Text, declaration: &'a TypeDecl) {
        self.declarations
            .insert(key, Representation::new(declaration));
    }

    /// Earlier aliases and sums retain their storage in ABI field declarations.
    /// Keep their original lexical scope when following an indirect reference.
    pub fn add_archived_storage(
        &mut self,
        key: Text,
        fields: List<Type>,
        parameters: List<Text>,
        complete: bool,
    ) {
        self.archived_storage
            .insert(key, Representation::new((fields, parameters, complete)));
    }

    pub fn check(
        &self,
        owner: &str,
        function: &FunctionDecl,
        receiver: Option<&str>,
        protocol: bool,
    ) -> super::Result<()> {
        self.checks().check_with_receiver(
            owner,
            function,
            || receiver.map(|name| ("", name)),
            protocol,
        )
    }

    /// Borrow this exact catalog for a sequence of independent checks.
    /// Dropping the session releases scratch and permits catalog edits.
    pub fn checks(&self) -> NominalChecks<'_> {
        NominalChecks {
            catalog: self,
            traversal: Traversal::new(),
            qualified: Text::new(),
        }
    }
}

/// Per-pass verifier. The immutable catalog owns all pending shapes and keys.
#[derive(Debug)]
pub struct NominalChecks<'a> {
    catalog: &'a NominalPureOutputs<'a>,
    traversal: Traversal<&'a str, &'a Text, &'a Shape>,
    qualified: Text,
}

impl NominalChecks<'_> {
    /// Resolve the receiver only when following an actual `Self` path.
    /// The callback lends (declaring module, descriptor name). A caller
    /// with an already qualified key can pass the anonymous root.
    pub fn check_with_receiver<'r>(
        &mut self,
        owner: &str,
        function: &FunctionDecl,
        receiver: impl Fn() -> Option<(&'r str, &'r str)>,
        protocol: bool,
    ) -> super::Result<()> {
        use super::{PureWriteEvidence, pure_write_evidence};
        if let Some(receipt) = pure_write_evidence(function) {
            if receipt != PureWriteEvidence::Protocol || protocol {
                return Ok(());
            }
        }
        let catalog = self.catalog;
        let qualified = &mut self.qualified;
        if qualified.capacity() > 1024 {
            *qualified = Text::new();
        }
        let required = follows_pure_value(
            &mut self.traversal,
            function,
            owner,
            |scope, name, position| {
                let binding = catalog
                    .bindings
                    .get(scope)
                    .and_then(|names| names.get(name));
                let key = match (name.as_str(), binding) {
                    ("Self", _) => {
                        let Some((owner, name)) = receiver() else {
                            return Edge::Leaf;
                        };
                        verum_common::qualified_name::qualify_module_name_into(
                            owner, name, qualified,
                        );
                        &*qualified
                    }
                    (_, Some(Some(key))) => key,
                    (_, Some(None)) => return Edge::Leaf,
                    _ if name.contains(".") => name,
                    _ => {
                        verum_common::qualified_name::qualify_module_name_into(
                            scope, name, qualified,
                        );
                        &*qualified
                    }
                };
                // Borrow only immutable catalog keys. Lookups still use the
                // current scope, receiver and direction for every edge.
                if let Some((key, storage)) = catalog.archived_storage.get_key_value(key) {
                    let shape = storage.shape(position, |(fields, parameters, complete)| {
                        let mut shape = Shape {
                            position,
                            exceeded: !complete,
                            ..Shape::default()
                        };
                        for field in fields {
                            shape.visit_type(field);
                        }
                        for name in parameters {
                            shape.remove_parameter(name);
                        }
                        shape
                    });
                    return Edge::Stored(declaring_scope(key), key, shape);
                }
                let (key, declaration) = match catalog.declarations.get_key_value(key) {
                    Some(row) => row,
                    None if catalog.complete_catalog
                        && position != Position::Receives
                        && binding.is_some()
                        && key
                            .rsplit_once('.')
                            .is_some_and(|(module, _)| module != scope) =>
                    {
                        return Edge::MissingProvider;
                    }
                    None => return Edge::Leaf,
                };
                let shape = declaration.shape(position, |ty| Shape::stored(ty, position));
                Edge::Stored(declaring_scope(key), key, shape)
            },
            catalog.complete_catalog,
        );
        if required {
            return Err(format!(
                "{} lacks checked pure output evidence; rebuild from its declaring source",
                function.name.name
            )
            .into());
        }
        Ok(())
    }
}
