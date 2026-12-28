//! A bounded, immutable source authority for an implementation's declaration.
//! Equality and hashing use its canonical encoding; no unhashable AST field is
//! omitted from identity. Decoding remains typed and validated before replay.
use crate::decl::{ImplDecl, ImplItemKind, ImplKind};
use serde::{Deserialize, Deserializer, Serialize, Serializer, ser::{Error as _, SerializeStruct}};
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};
use verum_common::{List, Map, Text};

const MAX_BYTES: usize = 1024 * 1024;
const MAX_DEPTH: usize = 128;

/// A structural product has no nominal declaration. Its method catalogue
/// groups headers by arity; the header still selects the complete receiver.
pub fn product_method_catalogue(arity: usize) -> Text {
    let mut name = Text::from("(");
    for index in 0..arity {
        if index > 0 { name.push_str(", "); }
        name.push('_');
    }
    if arity == 1 { name.push(','); }
    name.push(')');
    name
}

/// Function signatures share a method catalogue by arity. Only the retained
/// receiver declaration, including argument and result types, proves a match.
pub fn function_method_catalogue(arity: usize) -> Text {
    let mut name = Text::from("fn(");
    for index in 0..arity {
        if index > 0 { name.push_str(", "); }
        name.push('_');
    }
    name.push_str(") -> _");
    name
}

/// Accept only a canonical, anonymous catalogue key. A rendered function
/// type containing a real parameter or a result is never a catalogue.
pub fn function_method_arity(name: &str) -> Option<usize> {
    let params = name.strip_prefix("fn(")?.strip_suffix(") -> _")?;
    if params.is_empty() { return Some(0); }
    let mut arity = 0u16;
    for param in params.split(", ") {
        if param != "_" { return None; }
        arity = arity.checked_add(1)?;
    }
    Some(usize::from(arity))
}

pub fn product_method_arity(name: &str) -> Option<usize> {
    let parts = name.strip_prefix('(')?.strip_suffix(')')?;
    if parts == "_," { return Some(1); }
    let mut arity = 0;
    for part in parts.split(", ") {
        if part != "_" { return None; }
        arity += 1;
    }
    (arity >= 2).then_some(arity)
}

#[derive(Clone)]
pub struct AssociatedImplementationSource {
    /// The empty path is the explicitly selected anonymous source root. This
    /// required field is distinct from absent declaration ownership on the wire.
    origin_module: Text,
    /// Canonical depth-bounded bincode encoding of the validated `ImplDecl`
    /// (Schema v51 / M4A, T5584). Human-readable formats still emit/accept JSON.
    declaration: Arc<[u8]>,
    /// Rebuilt from the validated source on every decode.
    is_protocol: bool,
    uniform_head: Option<UniformImplementation>,
    open_receiver: Option<(usize, Text)>,
    blanket_receiver: Option<(usize, Text)>,
    borrowed_receiver: Option<(usize, bool, Text)>,
    /// Capture and explicit replay retain their checked tree. Standalone
    /// metadata members populate it only when a consumer requests the AST.
    parsed: Arc<OnceLock<Arc<ImplDecl>>>,
}

impl std::fmt::Debug for AssociatedImplementationSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AssociatedImplementationSource")
            .field("origin_module", &self.origin_module)
            .field("declaration_bytes", &self.declaration.len())
            .field("uniform_head", &self.uniform_head)
            .field("open_receiver", &self.open_receiver)
            .field("blanket_receiver", &self.blanket_receiver)
            .field("borrowed_receiver", &self.borrowed_receiver)
            .finish()
    }
}

impl PartialEq for AssociatedImplementationSource {
    fn eq(&self, other: &Self) -> bool {
        self.origin_module == other.origin_module
            && self.declaration == other.declaration
            && self.uniform_head == other.uniform_head
            && self.open_receiver == other.open_receiver
            && self.blanket_receiver == other.blanket_receiver
            && self.borrowed_receiver == other.borrowed_receiver
    }
}

impl Eq for AssociatedImplementationSource {}

impl Hash for AssociatedImplementationSource {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.origin_module.hash(state);
        self.declaration.hash(state);
        self.uniform_head.hash(state);
        self.open_receiver.hash(state);
        self.blanket_receiver.hash(state);
        self.borrowed_receiver.hash(state);
    }
}

/// A nominal head covering every receiver argument exactly once. Requirements
/// are in receiver-slot order, independent of implementation binder order.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct UniformImplementation {
    requirements: List<List<Text>>,
    members: List<Text>,
}

/// Check in one linear pass that a JSON payload's `{`/`[` nesting depth stays
/// within `serde_json`'s default recursion limit (`max_depth`, typically 128),
/// so writers can verify bounded-reader compatibility without reparsing the
/// just-serialized bytes into a throwaway AST (T5591).
pub fn json_nesting_depth_within(bytes: &[u8], max_depth: usize) -> bool {
    let mut depth: usize = 0;
    let mut in_string = false;
    let mut escaped = false;
    for &b in bytes {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'{' | b'[' => {
                depth += 1;
                if depth > max_depth {
                    return false;
                }
            }
            b'}' | b']' => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
    }
    true
}

fn parse_json(payload: &str) -> Result<ImplDecl, Text> {
    if payload.len() > MAX_BYTES {
        return Err("associated implementation source exceeds its byte budget".into());
    }
    // Leave serde_json's recursion limit enabled before allocating the AST.
    let declaration: ImplDecl = serde_json::from_str(payload).map_err(|error| {
        Text::from(format!("invalid associated implementation source: {error}"))
    })?;
    crate::source_signature::validate_source_associated_implementation(&declaration)?;
    Ok(declaration)
}

fn encode_binary(declaration: &ImplDecl) -> Result<Arc<[u8]>, Text> {
    let bytes = crate::bounded_bincode::encode_bounded(
        declaration,
        MAX_BYTES,
        MAX_DEPTH,
        "associated implementation source",
    )?;
    Ok(Arc::from(bytes))
}

// The binary envelope is flat. Borrow only ranges inside this row and give
// the same length error on hosts of different widths. Never reserve from the
// declared size or compute an unchecked offset plus length.
fn replay_field<'a>(input: &mut &'a [u8], field: &'static str) -> Result<&'a [u8], Text> {
    let (length, remaining) = input.split_first_chunk::<8>().ok_or_else(|| {
        Text::from(format!("source implementation {field} length is truncated"))
    })?;
    let (data, rest) = usize::try_from(u64::from_le_bytes(*length))
        .ok()
        .and_then(|n| remaining.split_at_checked(n))
        .ok_or_else(|| {
            Text::from(format!("source implementation {field} length exceeds remaining bytes"))
        })?;
    *input = rest;
    Ok(data)
}

fn decode_binary(payload: &[u8]) -> Result<ImplDecl, Text> {
    decode_validated(payload, crate::source_signature::validate_source_associated_implementation)
}

fn decode_validated(
    payload: &[u8],
    check: impl FnOnce(&ImplDecl) -> Result<(), Text>,
) -> Result<ImplDecl, Text> {
    let declaration: ImplDecl = crate::bounded_bincode::decode_bounded(
        payload,
        MAX_BYTES,
        MAX_DEPTH,
        "associated implementation source",
    )?;
    check(&declaration)?;
    Ok(declaration)
}

/// A universally applicable receiver is a declared type parameter with no
/// conditions anywhere on the implementation. Protocol arguments still unify
/// independently with the caller's selected application.
pub fn unconstrained_receiver(declaration: &ImplDecl) -> Option<(usize, &str)> {
    use crate::ty::{GenericParamKind, PathSegment, TypeKind};
    let ImplKind::Protocol { for_type, .. } = &declaration.kind else { return None; };
    let TypeKind::Path(path) = &for_type.kind else { return None; };
    let [PathSegment::Name(receiver)] = path.segments.as_slice() else { return None; };
    if declaration.specialize_attr.is_some()
        || declaration.generic_where_clause.iter().chain(&declaration.meta_where_clause)
            .any(|clause| !clause.predicates.is_empty())
    {
        return None;
    }
    let mut selected = None;
    let parameters = declaration.generics.iter().filter(|parameter|
        !matches!(parameter.kind, GenericParamKind::Lifetime { .. }));
    for (index, parameter) in parameters.enumerate() {
        let GenericParamKind::Type { name, bounds, .. } = &parameter.kind else { return None; };
        if !bounds.is_empty() { return None; }
        if name.name == receiver.name && selected.replace((index, name.as_str())).is_some() { return None; }
    }
    selected
}

/// A blanket receiver is a declared type parameter of the implementation's
/// protocol header, whether constrained by bounds/where-clauses or open.
/// Its slot ordinal matches `with_impl_parameter_scope`'s binder frame
/// (counting `Type`, `Meta`, and `Const` parameters in declaration order).
pub fn blanket_receiver(declaration: &ImplDecl) -> Option<(usize, &str)> {
    let ImplKind::Protocol { for_type, .. } = &declaration.kind else { return None; };
    parameter_receiver(declaration, for_type)
}

/// The binder slot, mutability, and canonical spelling of a reference to
/// exactly one declared type parameter. A nominal reference or a nested
/// reference is not this template, even if it mentions a parameter.
pub fn borrowed_receiver(declaration: &ImplDecl) -> Option<(usize, bool, Text)> {
    let ImplKind::Protocol { for_type, .. } = &declaration.kind else { return None; };
    let crate::ty::TypeKind::Reference { mutable, inner } = &for_type.kind else { return None; };
    let (slot, name) = parameter_receiver(declaration, inner)?;
    let prefix = if *mutable { "&mut " } else { "&" };
    Some((slot, *mutable, format!("{prefix}{name}").into()))
}

fn parameter_receiver<'a>(
    declaration: &'a ImplDecl,
    for_type: &crate::ty::Type,
) -> Option<(usize, &'a str)> {
    use crate::ty::{GenericParamKind, PathSegment, TypeKind};
    let TypeKind::Path(path) = &for_type.kind else { return None; };
    let [PathSegment::Name(receiver)] = path.segments.as_slice() else { return None; };
    let mut seen = verum_common::Set::new();
    let mut slot = 0usize;
    let mut selected = None;
    for parameter in &declaration.generics {
        let name = match &parameter.kind {
            GenericParamKind::Type { name, .. } => {
                if !seen.insert(name.name.as_str()) {
                    return None;
                }
                if name.name == receiver.name {
                    selected = Some((slot, name.as_str()));
                }
                name
            }
            GenericParamKind::Meta { name, .. } | GenericParamKind::Const { name, .. } => {
                if !seen.insert(name.name.as_str()) {
                    return None;
                }
                name
            }
            _ => continue,
        };
        let _ = name;
        slot += 1;
    }
    selected
}

/// Returns whether a where clause restricts selection of the implementation.
/// Receiver contracts are checked when invoking the selected method.
pub fn has_applicability_predicates(declaration: &ImplDecl) -> bool {
    use crate::ty::WherePredicateKind;
    declaration.generic_where_clause.iter().chain(&declaration.meta_where_clause)
        .flat_map(|clause| &clause.predicates)
        .any(|predicate| !matches!(predicate.kind,
            WherePredicateKind::ImplementationReceiverApplications(_)
                | WherePredicateKind::DelegatedReceiverResults(_)))
}

impl AssociatedImplementationSource {
    /// Capture the real implementation header and declarations, removing method
    /// bodies. Constants and proof obligations remain exact source; this is
    /// declaration evidence, not a conformance or proof certificate.
    pub fn new(origin_module: Text, declaration: &ImplDecl) -> Result<Self, Text> {
        let declaration = crate::source_signature::source_associated_implementation(declaration)?;
        Self::validate_origin(&origin_module)?;
        Self::from_validated(origin_module, declaration)
    }

    pub fn new_with_items(
        origin_module: Text,
        declaration: &ImplDecl,
        items: &[&crate::decl::ImplItem],
    ) -> Result<Self, Text> {
        let retained =
            crate::source_signature::source_associated_implementation_items(declaration, items)?;
        Self::validate_origin(&origin_module)?;
        Self::from_validated(origin_module, retained)
    }

    fn validate_origin(origin_module: &Text) -> Result<(), Text> {
        if origin_module.len() > MAX_BYTES {
            return Err("associated implementation source owner exceeds its byte budget".into());
        }
        if verum_common::qualified_name::has_empty_module_segment(origin_module) {
            return Err("associated implementation source has a malformed module owner".into());
        }
        Ok(())
    }

    fn from_parts(
        origin_module: Text,
        declaration: &ImplDecl,
        payload: Arc<[u8]>,
    ) -> Self {
        Self {
            origin_module,
            declaration: payload,
            is_protocol: matches!(&declaration.kind, ImplKind::Protocol { .. }),
            uniform_head: Self::uniform_head(declaration),
            open_receiver: unconstrained_receiver(declaration).map(|(index, name)| (index, name.into())),
            blanket_receiver: blanket_receiver(declaration).map(|(index, name)| (index, name.into())),
            borrowed_receiver: borrowed_receiver(declaration),
            parsed: Arc::new(OnceLock::new()),
        }
    }

    /// Both source capture and parse_json validate the retained declaration.
    /// VBC inspects it immediately for version and pure-write evidence. Keep
    /// the checked tree alongside the canonical bytes used for identity.
    fn from_validated(origin_module: Text, declaration: ImplDecl) -> Result<Self, Text> {
        let payload = encode_binary(&declaration)?;
        Ok(Self::retain(origin_module, declaration, payload))
    }

    fn retain(origin_module: Text, declaration: ImplDecl, payload: Arc<[u8]>) -> Self {
        let source = Self::from_parts(origin_module, &declaration, payload);
        let _ = source.parsed.set(Arc::new(declaration));
        source
    }

    /// Borrow the exact replay envelope, including both fixed-width
    /// little-endian lengths. Validate before exposing any fragment so a
    /// writer can commit the entire record without a staging buffer.
    pub fn with_replay_parts<R>(
        &self,
        emit: impl FnOnce(usize, [&[u8]; 4]) -> R,
    ) -> Result<R, Text> {
        let owner = self.origin_module.as_bytes();
        let len = owner.len().checked_add(self.declaration.len())
            .and_then(|n| n.checked_add(16))
            .filter(|&n| n <= MAX_BYTES)
            .ok_or_else(|| Text::from("source implementation exceeds byte budget"))?;
        crate::source_signature::validate_replay_implementation(self.declaration_ref()?)?;
        let owner_len = (owner.len() as u64).to_le_bytes();
        let declaration_len = (self.declaration.len() as u64).to_le_bytes();
        Ok(emit(
            len,
            [&owner_len, owner, &declaration_len, &self.declaration],
        ))
    }

    /// Return an independently owned replay envelope, preserving the
    /// validated declaration bytes without re-encoding the tree.
    pub fn encode_for_replay(&self) -> Result<List<u8>, Text> {
        self.with_replay_parts(|len, parts| {
            let mut bytes = List::with_capacity(len);
            for part in parts {
                bytes.extend_from_slice(part);
            }
            bytes
        })
    }

    fn replay_parts(bytes: &[u8]) -> Result<(&[u8], &[u8]), Text> {
        if bytes.len() > MAX_BYTES {
            return Err("source implementation exceeds byte budget".into());
        }
        let mut remaining = bytes;
        let owner = replay_field(&mut remaining, "owner")?;
        let payload = replay_field(&mut remaining, "declaration")?;
        if !remaining.is_empty() {
            return Err("source implementation has trailing bytes".into());
        }
        if payload.is_empty() {
            return Err("source implementation declaration is empty".into());
        }
        Ok((owner, payload))
    }

    /// Compare both fields of the exact replay envelope, without cloning
    /// or re-encoding the tree. Equality alone does not establish validity.
    pub fn matches_replay(&self, bytes: &[u8]) -> bool {
        Self::replay_parts(bytes).is_ok_and(|(owner, declaration)| {
            owner == self.origin_module.as_bytes() && declaration == self.declaration.as_ref()
        })
    }

    /// Read an implementation whose checked AST the consuming verifier
    /// needs immediately. Ordinary metadata deserialization remains lazy.
    pub fn decode_for_replay(bytes: &[u8]) -> Result<Self, Text> {
        let (owner, payload) = Self::replay_parts(bytes)?;
        let owner = Text::from(std::str::from_utf8(owner)
            .map_err(|_| Text::from("source implementation owner is not UTF-8"))?);
        Self::validate_origin(&owner)?;
        let declaration = decode_validated(payload, crate::source_signature::validate_replay_implementation)?;
        Ok(Self::retain(owner, declaration, Arc::from(payload)))
    }

    /// Read the declaration's role without materializing a lazy archive tree.
    /// Specialized and constrained protocol heads need not be uniform.
    pub fn is_protocol(&self) -> bool {
        self.is_protocol
    }

    /// The receiver's ordinal and name in the implementation's type telescope
    /// when universally applicable without conditions.
    pub fn unconstrained_receiver(&self) -> Option<(usize, &str)> {
        self.open_receiver.as_ref().map(|(index, name)| (*index, name.as_str()))
    }

    /// The receiver's ordinal and name in the implementation's type telescope
    /// for any blanket protocol implementation (unconstrained or constrained).
    pub fn blanket_receiver(&self) -> Option<(usize, &str)> {
        self.blanket_receiver.as_ref().map(|(index, name)| (*index, name.as_str()))
    }

    /// Recomputed from the checked declaration on deserialization.
    pub fn borrowed_receiver(&self) -> Option<(usize, bool, &str)> {
        self.borrowed_receiver.as_ref().map(|(slot, mutable, key)| (*slot, *mutable, key.as_str()))
    }

    pub fn origin_module(&self) -> &str {
        self.origin_module.as_str()
    }

    fn shared_declaration(&self) -> Result<&Arc<ImplDecl>, Text> {
        if let Some(cached) = self.parsed.get() {
            return Ok(cached);
        }
        let parsed = Arc::new(decode_binary(&self.declaration)?);
        let _ = self.parsed.set(parsed);
        Ok(self.parsed.get().expect("initialized above"))
    }

    /// Borrow the checked declaration shared across all clones of this source.
    pub fn declaration_ref(&self) -> Result<&ImplDecl, Text> {
        self.shared_declaration().map(Arc::as_ref)
    }

    /// Share the same checked declaration without cloning the tree.
    pub fn declaration_arc(&self) -> Result<Arc<ImplDecl>, Text> {
        self.shared_declaration().map(Arc::clone)
    }

    pub fn declaration(&self) -> Result<ImplDecl, Text> {
        self.declaration_ref().map(Clone::clone)
    }

    /// The owner-scoped runtime table can use a plain assignment without
    /// reopening the source AST at each element of a generic iterator.
    pub fn has_unconditional_member(&self, name: &str) -> bool {
        self.uniform_member_requirements(name).is_some_and(|bounds| bounds.iter().all(List::is_empty))
    }

    /// A specialization, a non-nominal bound or a where-clause requires stronger evidence.
    pub fn uniform_requirements(&self) -> Option<&[List<Text>]> {
        Some(&self.uniform_head.as_ref()?.requirements)
    }

    pub fn uniform_member_requirements(&self, name: &str) -> Option<&[List<Text>]> {
        let head = self.uniform_head.as_ref()?;
        head.members.binary_search_by(|member| member.as_str().cmp(name)).ok()?;
        Some(&head.requirements)
    }

    fn uniform_head(declaration: &ImplDecl) -> Option<UniformImplementation> {
        use crate::ty::{GenericParamKind, PathSegment, TypeBoundKind, TypeKind};
        let ImplKind::Protocol { protocol_args, for_type, .. } = &declaration.kind else { return None; };
        if !protocol_args.is_empty() || declaration.specialize_attr.is_some()
            || has_applicability_predicates(declaration)
        { return None; }
        let mut parameters = Map::new();
        for parameter in &declaration.generics {
            match &parameter.kind {
                GenericParamKind::Type { name, bounds, .. } => {
                    let mut required = List::new();
                    for bound in bounds {
                        let TypeBoundKind::Protocol(path) = &bound.kind else { return None; };
                        let parts = path.segments.iter().map(|segment| match segment {
                            PathSegment::Name(id) => Some(id.as_str()), _ => None,
                        }).collect::<Option<Vec<_>>>()?;
                        if parts.is_empty() { return None; }
                        required.push(Text::from(parts.join(".")));
                    }
                    if parameters.insert(name.name.clone(), required).is_some() { return None; }
                }
                GenericParamKind::Lifetime { .. } => {}
                _ => return None,
            }
        }
        // The receiver must cover every argument of the nominal owner.
        // A repeated parameter or a concrete specialization covers only part.
        let mut requirements = List::new();
        match &for_type.kind {
            TypeKind::Path(_) if parameters.is_empty() => {}
            TypeKind::Generic { base, args } if matches!(base.kind, TypeKind::Path(_)) => {
                for argument in args {
                    let argument = argument.type_for_declared_slot()?;
                    let TypeKind::Path(path) = argument.kind else { return None; };
                    let [PathSegment::Name(name)] = path.segments.as_slice() else { return None; };
                    requirements.push(parameters.remove(&name.name)?);
                }
                if !parameters.is_empty() { return None; }
            }
            _ => return None,
        }
        let mut plain = Map::new();
        for item in &declaration.items {
            if let ImplItemKind::Type { name, type_params, .. } = &item.kind {
                plain.entry(name.name.clone()).and_modify(|unique| *unique = false)
                    .or_insert(type_params.is_empty());
            }
        }
        let mut members: List<_> = plain.into_iter().filter_map(|(name, unique)| unique.then_some(name)).collect();
        members.sort();
        Some(UniformImplementation { requirements, members })
    }
}

impl Serialize for AssociatedImplementationSource {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if serializer.is_human_readable() {
            let decl = self.declaration_ref().map_err(S::Error::custom)?;
            let json = serde_json::to_string(decl).map_err(S::Error::custom)?;
            if json.len() > MAX_BYTES {
                return Err(S::Error::custom(
                    "associated implementation source exceeds its byte budget",
                ));
            }
            if !json_nesting_depth_within(json.as_bytes(), MAX_DEPTH) {
                return Err(S::Error::custom(
                    "invalid associated implementation source: recursion limit exceeded",
                ));
            }
            let mut st = serializer.serialize_struct("AssociatedImplementationSource", 2)?;
            st.serialize_field("origin_module", &self.origin_module)?;
            st.serialize_field("declaration", &json)?;
            return st.end();
        }
        let mut st = serializer.serialize_struct("AssociatedImplementationSource", 2)?;
        st.serialize_field("origin_module", &self.origin_module)?;
        st.serialize_field("declaration", self.declaration.as_ref())?;
        st.end()
    }
}

impl<'de> Deserialize<'de> for AssociatedImplementationSource {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        if deserializer.is_human_readable() {
            #[derive(Deserialize)]
            struct JsonPayload {
                origin_module: Text,
                declaration: Text,
            }
            let JsonPayload {
                origin_module,
                declaration,
            } = JsonPayload::deserialize(deserializer)?;
            Self::validate_origin(&origin_module).map_err(serde::de::Error::custom)?;
            let parsed = parse_json(declaration.as_str()).map_err(serde::de::Error::custom)?;
            // Canonical binary encoding normalizes any whitespace/key-order
            // differences without re-serializing or re-parsing JSON.
            return Self::from_validated(origin_module, parsed).map_err(serde::de::Error::custom);
        }

        #[derive(Deserialize)]
        struct BinPayload {
            origin_module: Text,
            declaration: Vec<u8>,
        }
        let BinPayload {
            origin_module,
            declaration,
        } = BinPayload::deserialize(deserializer)?;
        Self::validate_origin(&origin_module).map_err(serde::de::Error::custom)?;
        let parsed = decode_binary(&declaration).map_err(serde::de::Error::custom)?;
        // Leave the AST cache lazy on decode so uninspected archive entries do
        // not retain AST memory unless queried.
        Ok(Self::from_parts(origin_module, &parsed, Arc::from(declaration)))
    }
}

#[cfg(test)]
#[path = "../tests/source_implementation/retention.rs"]
mod tests;
