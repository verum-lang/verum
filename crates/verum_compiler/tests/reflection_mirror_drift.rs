//! Check the source reflection inventory, exhaustive enum discriminants and
//! the records used by both metaprogramming and derive expansion. A struct
//! literal plus exhaustive destructure checks each Rust shape. The declared
//! order is read from source too, since Rust permits reordered initializers.

use verum_ast::Span;
use verum_ast::ty::Type;
use verum_common::{List, Maybe, Text};
use verum_compiler::derives as derive_side;
use verum_compiler::meta::reflection as meta_refl;

// =========================================================================
// Section 0 — canonical stdlib inventory
// (extracted by hand from core/meta/reflection.vr at test-authoring time;
//  test group 1 re-derives these from the file and asserts equality)
// =========================================================================

const STDLIB_TYPE_KIND_VARIANTS: &[&str] = &[
    "Struct",
    "Enum",
    "Newtype",
    "Unit",
    "Protocol",
    "Tuple",
    "Array",
    "Slice",
    "Reference",
    "Pointer",
    "Function",
    "TypeParam",
    "Associated",
    "Primitive",
    "Never",
    "Infer",
    "Unknown",
];

const STDLIB_PRIMITIVE_TYPE_VARIANTS: &[&str] = &[
    "Bool", "Char", "Int8", "Int16", "Int32", "Int64", "Int", "UInt8", "UInt16", "UInt32",
    "UInt64", "ISize", "USize", "Float32", "Float64", "Text", "Unit",
];

const STDLIB_VISIBILITY_VARIANTS: &[&str] = &["Public", "Private", "Crate", "Super", "In"];

const STDLIB_SELF_KIND_VARIANTS: &[&str] = &["Value", "Ref", "RefMut"];

const STDLIB_METHOD_SOURCE_VARIANTS: &[&str] = &["Inherent", "Protocol", "Derived", "Generated"];

const STDLIB_VARIANT_KIND_VARIANTS: &[&str] = &["Unit", "Tuple", "Struct"];

const STDLIB_GENERIC_PARAM_KIND_VARIANTS: &[&str] = &["Type", "Lifetime", "Const"];

const STDLIB_FIELD_INFO_FIELDS: &[&str] = &[
    "name",
    "index",
    "type_name",
    "type_kind",
    "visibility",
    "is_mutable",
    "attributes",
    "doc",
    "span",
];

const STDLIB_VARIANT_INFO_FIELDS: &[&str] = &[
    "name",
    "index",
    "kind",
    "fields",
    "attributes",
    "doc",
    "span",
];

const STDLIB_GENERIC_PARAM_FIELDS: &[&str] =
    &["name", "index", "kind", "bounds", "default", "span"];

const STDLIB_PROTOCOL_INFO_FIELDS: &[&str] = &[
    "name",
    "path",
    "generics",
    "super_protocols",
    "associated_types",
    "required_methods",
    "provided_methods",
    "attributes",
    "doc",
    "span",
];

const STDLIB_ASSOCIATED_TYPE_INFO_FIELDS: &[&str] = &["name", "bounds", "default", "doc", "span"];

const STDLIB_FUNCTION_INFO_FIELDS: &[&str] = &[
    "name",
    "path",
    "generics",
    "params",
    "return_type",
    "return_kind",
    "is_async",
    "is_const",
    "is_unsafe",
    "is_pure",
    "is_meta",
    "contexts",
    "attributes",
    "doc",
    "visibility",
    "span",
];

const STDLIB_PARAM_INFO_FIELDS: &[&str] = &[
    "name",
    "index",
    "type_name",
    "type_kind",
    "is_mut",
    "is_self_param",
    "self_kind",
    "default",
    "attributes",
    "span",
];

const STDLIB_TRAIT_BOUND_FIELDS: &[&str] = &[
    "protocol_name",
    "protocol_path",
    "type_args",
    "associated_types",
    "is_negative",
    "is_maybe",
    "span",
];

const STDLIB_LIFETIME_PARAM_FIELDS: &[&str] = &[
    "name",
    "index",
    "bounds",
    "is_static",
    "is_anonymous",
    "span",
];

const STDLIB_OWNERSHIP_INFO_FIELDS: &[&str] = &[
    "is_copy",
    "is_clone",
    "is_send",
    "is_sync",
    "has_drop",
    "needs_drop",
    "is_unpin",
    "has_interior_mutability",
    "blocking_fields",
];

const STDLIB_FIELD_OFFSET_FIELDS: &[&str] = &["name", "offset", "size", "align", "padding_before"];

const STDLIB_METHOD_RESOLUTION_FIELDS: &[&str] = &[
    "function",
    "source",
    "providing_protocol",
    "is_default_impl",
];

// =========================================================================
const SYNC_NOTE: &str = "Keep core/meta/reflection.vr, meta/reflection, the derive projections and the source conformance suite in sync.";

fn drift_msg(mirror: &str, item: &str, detail: &str) -> String {
    format!("DRIFT DETECTED: {mirror} `{item}` drifted — {detail}. {SYNC_NOTE}")
}

fn to_owned_vec(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}

// Section 1 — pin the stdlib surface by parsing core/meta/reflection.vr
// =========================================================================

fn read_reflection_vr() -> String {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../core/meta/reflection.vr");
    std::fs::read_to_string(&path).unwrap_or_else(|e| {
        panic!(
            "cannot read stdlib reflection source {}: {e}. {SYNC_NOTE}",
            path.display()
        )
    })
}

fn strip_line_comment(line: &str) -> &str {
    match line.find("//") {
        Some(i) => &line[..i],
        None => line,
    }
}

/// Extract the variant names of a stdlib sum type:
/// `public type <name> is | A | B(T) | C;` (newlines/doc-comments allowed).
fn extract_vr_variants(src: &str, type_name: &str) -> Vec<String> {
    let marker = format!("public type {type_name} is");
    let start = src.find(&marker).unwrap_or_else(|| {
        panic!(
            "core/meta/reflection.vr no longer declares `{marker}` — \
                 the stdlib reflection surface was renamed or removed. {SYNC_NOTE}"
        )
    }) + marker.len();
    let mut body = String::new();
    for line in src[start..].lines() {
        let code = strip_line_comment(line);
        if let Some(semi) = code.find(';') {
            body.push_str(&code[..semi]);
            break;
        }
        body.push_str(code);
        body.push(' ');
    }
    body.split('|')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| {
            let end = s
                .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(s.len());
            s[..end].to_string()
        })
        .filter(|s| !s.is_empty())
        .collect()
}

/// Extract the field names of a stdlib record type:
/// `public type <name> is { a: T, b: U, ... };`
fn extract_vr_fields(src: &str, type_name: &str) -> Vec<String> {
    let marker = format!("public type {type_name} is {{");
    let start = src.find(&marker).unwrap_or_else(|| {
        panic!(
            "core/meta/reflection.vr no longer declares record `{type_name}` \
                 (marker `{marker}` not found). {SYNC_NOTE}"
        )
    }) + marker.len();
    let mut depth: i32 = 1;
    let mut fields = Vec::new();
    for line in src[start..].lines() {
        let code = strip_line_comment(line).trim();
        if depth == 1
            && let Some(colon) = code.find(':')
        {
            let name = code[..colon].trim();
            if !name.is_empty()
                && name.chars().all(|c| c.is_alphanumeric() || c == '_')
                && !name.starts_with(|c: char| c.is_ascii_digit())
            {
                fields.push(name.to_string());
            }
        }
        for ch in code.chars() {
            match ch {
                '{' => depth += 1,
                '}' => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                return fields;
            }
        }
    }
    panic!("unterminated record body for `{type_name}` in core/meta/reflection.vr. {SYNC_NOTE}")
}

fn assert_stdlib_surface(kind: &str, name: &str, parsed: Vec<String>, pinned: &[&str]) {
    assert_eq!(
        parsed,
        to_owned_vec(pinned),
        "{}",
        drift_msg(
            "stdlib core/meta/reflection.vr",
            name,
            &format!(
                "its {kind} list no longer equals the inventory pinned in this test \
                 (pinned from reflection.vr on 2026-07-06). If the stdlib change is \
                 intentional, update BOTH Rust mirrors and then this inventory"
            ),
        )
    );
}

/// Test 1a: the stdlib enum surfaces are exactly the pinned inventory.
#[test]
fn stdlib_reflection_vr_enum_variants_pinned() {
    let src = read_reflection_vr();
    assert_stdlib_surface(
        "variant",
        "TypeKind",
        extract_vr_variants(&src, "TypeKind"),
        STDLIB_TYPE_KIND_VARIANTS,
    );
    assert_stdlib_surface(
        "variant",
        "PrimitiveType",
        extract_vr_variants(&src, "PrimitiveType"),
        STDLIB_PRIMITIVE_TYPE_VARIANTS,
    );
    assert_stdlib_surface(
        "variant",
        "Visibility",
        extract_vr_variants(&src, "Visibility"),
        STDLIB_VISIBILITY_VARIANTS,
    );
    assert_stdlib_surface(
        "variant",
        "SelfKind",
        extract_vr_variants(&src, "SelfKind"),
        STDLIB_SELF_KIND_VARIANTS,
    );
    assert_stdlib_surface(
        "variant",
        "MethodSource",
        extract_vr_variants(&src, "MethodSource"),
        STDLIB_METHOD_SOURCE_VARIANTS,
    );
    assert_stdlib_surface(
        "variant",
        "VariantKind",
        extract_vr_variants(&src, "VariantKind"),
        STDLIB_VARIANT_KIND_VARIANTS,
    );
    assert_stdlib_surface(
        "variant",
        "GenericParamKind",
        extract_vr_variants(&src, "GenericParamKind"),
        STDLIB_GENERIC_PARAM_KIND_VARIANTS,
    );
}

/// Test 1b: the stdlib record surfaces are exactly the pinned inventory.
#[test]
fn stdlib_reflection_vr_record_fields_pinned() {
    let src = read_reflection_vr();
    assert_stdlib_surface(
        "field",
        "FieldInfo",
        extract_vr_fields(&src, "FieldInfo"),
        STDLIB_FIELD_INFO_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "VariantInfo",
        extract_vr_fields(&src, "VariantInfo"),
        STDLIB_VARIANT_INFO_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "GenericParam",
        extract_vr_fields(&src, "GenericParam"),
        STDLIB_GENERIC_PARAM_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "ProtocolInfo",
        extract_vr_fields(&src, "ProtocolInfo"),
        STDLIB_PROTOCOL_INFO_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "AssociatedTypeInfo",
        extract_vr_fields(&src, "AssociatedTypeInfo"),
        STDLIB_ASSOCIATED_TYPE_INFO_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "FunctionInfo",
        extract_vr_fields(&src, "FunctionInfo"),
        STDLIB_FUNCTION_INFO_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "ParamInfo",
        extract_vr_fields(&src, "ParamInfo"),
        STDLIB_PARAM_INFO_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "TraitBound",
        extract_vr_fields(&src, "TraitBound"),
        STDLIB_TRAIT_BOUND_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "LifetimeParam",
        extract_vr_fields(&src, "LifetimeParam"),
        STDLIB_LIFETIME_PARAM_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "OwnershipInfo",
        extract_vr_fields(&src, "OwnershipInfo"),
        STDLIB_OWNERSHIP_INFO_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "FieldOffset",
        extract_vr_fields(&src, "FieldOffset"),
        STDLIB_FIELD_OFFSET_FIELDS,
    );
    assert_stdlib_surface(
        "field",
        "MethodResolution",
        extract_vr_fields(&src, "MethodResolution"),
        STDLIB_METHOD_RESOLUTION_FIELDS,
    );
}

// =========================================================================
// Section 2 — meta-runtime mirror pins
// (crates/verum_compiler/src/meta/reflection/)
// =========================================================================

// ---- enum compile pins: exhaustive match, NO wildcard arm. Adding a
// ---- variant to the Rust enum makes the match non-exhaustive (build
// ---- breaks); removing one makes the arm unresolvable (build breaks).

fn meta_type_kind_name(k: meta_refl::TypeKind) -> &'static str {
    use meta_refl::TypeKind as K;
    match k {
        K::Struct => "Struct",
        K::Enum => "Enum",
        K::Newtype => "Newtype",
        K::Unit => "Unit",
        K::Protocol => "Protocol",
        K::Tuple => "Tuple",
        K::Array => "Array",
        K::Slice => "Slice",
        K::Reference => "Reference",
        K::Pointer => "Pointer",
        K::Function => "Function",
        K::TypeParam => "TypeParam",
        K::Associated => "Associated",
        K::Primitive => "Primitive",
        K::Never => "Never",
        K::Infer => "Infer",
        K::Unknown => "Unknown",
    }
}

const META_TYPE_KIND_ALL: [meta_refl::TypeKind; 17] = [
    meta_refl::TypeKind::Struct,
    meta_refl::TypeKind::Enum,
    meta_refl::TypeKind::Newtype,
    meta_refl::TypeKind::Unit,
    meta_refl::TypeKind::Protocol,
    meta_refl::TypeKind::Tuple,
    meta_refl::TypeKind::Array,
    meta_refl::TypeKind::Slice,
    meta_refl::TypeKind::Reference,
    meta_refl::TypeKind::Pointer,
    meta_refl::TypeKind::Function,
    meta_refl::TypeKind::TypeParam,
    meta_refl::TypeKind::Associated,
    meta_refl::TypeKind::Primitive,
    meta_refl::TypeKind::Never,
    meta_refl::TypeKind::Infer,
    meta_refl::TypeKind::Unknown,
];

fn meta_primitive_type_name(p: meta_refl::PrimitiveType) -> &'static str {
    use meta_refl::PrimitiveType as P;
    match p {
        P::Bool => "Bool",
        P::Char => "Char",
        P::Int8 => "Int8",
        P::Int16 => "Int16",
        P::Int32 => "Int32",
        P::Int64 => "Int64",
        P::Int => "Int",
        P::UInt8 => "UInt8",
        P::UInt16 => "UInt16",
        P::UInt32 => "UInt32",
        P::UInt64 => "UInt64",
        P::ISize => "ISize",
        P::USize => "USize",
        P::Float32 => "Float32",
        P::Float64 => "Float64",
        P::Text => "Text",
        P::Unit => "Unit",
    }
}

const META_PRIMITIVE_TYPE_ALL: [meta_refl::PrimitiveType; 17] = [
    meta_refl::PrimitiveType::Bool,
    meta_refl::PrimitiveType::Char,
    meta_refl::PrimitiveType::Int8,
    meta_refl::PrimitiveType::Int16,
    meta_refl::PrimitiveType::Int32,
    meta_refl::PrimitiveType::Int64,
    meta_refl::PrimitiveType::Int,
    meta_refl::PrimitiveType::UInt8,
    meta_refl::PrimitiveType::UInt16,
    meta_refl::PrimitiveType::UInt32,
    meta_refl::PrimitiveType::UInt64,
    meta_refl::PrimitiveType::ISize,
    meta_refl::PrimitiveType::USize,
    meta_refl::PrimitiveType::Float32,
    meta_refl::PrimitiveType::Float64,
    meta_refl::PrimitiveType::Text,
    meta_refl::PrimitiveType::Unit,
];

fn meta_visibility_name(v: &meta_refl::Visibility) -> &'static str {
    use meta_refl::Visibility as V;
    match v {
        V::Public => "Public",
        V::Private => "Private",
        V::Crate => "Crate",
        V::Super => "Super",
        V::In(_) => "In",
    }
}

fn meta_self_kind_name(s: meta_refl::SelfKind) -> &'static str {
    use meta_refl::SelfKind as S;
    match s {
        S::Value => "Value",
        S::Ref => "Ref",
        S::RefMut => "RefMut",
    }
}

const META_SELF_KIND_ALL: [meta_refl::SelfKind; 3] = [
    meta_refl::SelfKind::Value,
    meta_refl::SelfKind::Ref,
    meta_refl::SelfKind::RefMut,
];

fn meta_method_source_name(m: meta_refl::MethodSource) -> &'static str {
    use meta_refl::MethodSource as M;
    match m {
        M::Inherent => "Inherent",
        M::Protocol => "Protocol",
        M::Derived => "Derived",
        M::Generated => "Generated",
    }
}

const META_METHOD_SOURCE_ALL: [meta_refl::MethodSource; 4] = [
    meta_refl::MethodSource::Inherent,
    meta_refl::MethodSource::Protocol,
    meta_refl::MethodSource::Derived,
    meta_refl::MethodSource::Generated,
];

fn meta_variant_kind_name(v: meta_refl::VariantKind) -> &'static str {
    use meta_refl::VariantKind as V;
    match v {
        V::Unit => "Unit",
        V::Tuple => "Tuple",
        V::Struct => "Struct",
    }
}

const META_VARIANT_KIND_ALL: [meta_refl::VariantKind; 3] = [
    meta_refl::VariantKind::Unit,
    meta_refl::VariantKind::Tuple,
    meta_refl::VariantKind::Struct,
];

fn meta_generic_param_kind_name(g: meta_refl::GenericParamKind) -> &'static str {
    use meta_refl::GenericParamKind as G;
    match g {
        G::Type => "Type",
        G::Lifetime => "Lifetime",
        G::Const => "Const",
    }
}

const META_GENERIC_PARAM_KIND_ALL: [meta_refl::GenericParamKind; 3] = [
    meta_refl::GenericParamKind::Type,
    meta_refl::GenericParamKind::Lifetime,
    meta_refl::GenericParamKind::Const,
];

/// Meta-runtime enums that match stdlib exactly today. Order-sensitive:
/// the repr(u8) discriminants feed to_meta_value(), so order IS surface.
#[test]
fn meta_mirror_enums_match_stdlib() {
    let prim: Vec<&str> = META_PRIMITIVE_TYPE_ALL
        .iter()
        .map(|p| meta_primitive_type_name(*p))
        .collect();
    assert_eq!(
        prim,
        STDLIB_PRIMITIVE_TYPE_VARIANTS,
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/primitive_type.rs)",
            "PrimitiveType",
            "variant list no longer equals core/meta/reflection.vr PrimitiveType",
        )
    );
    for (i, p) in META_PRIMITIVE_TYPE_ALL.iter().enumerate() {
        assert_eq!(
            *p as u8,
            i as u8,
            "{}",
            drift_msg(
                "meta-runtime mirror (meta/reflection/primitive_type.rs)",
                "PrimitiveType",
                "discriminant order no longer matches core/meta/reflection.vr declaration order",
            )
        );
    }

    let vis_all = [
        meta_refl::Visibility::Public,
        meta_refl::Visibility::Private,
        meta_refl::Visibility::Crate,
        meta_refl::Visibility::Super,
        meta_refl::Visibility::In(Text::from("path")),
    ];
    let vis: Vec<&str> = vis_all.iter().map(meta_visibility_name).collect();
    assert_eq!(
        vis,
        STDLIB_VISIBILITY_VARIANTS,
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/type_kind.rs)",
            "Visibility",
            "variant list no longer equals core/meta/reflection.vr Visibility",
        )
    );

    let selfk: Vec<&str> = META_SELF_KIND_ALL
        .iter()
        .map(|s| meta_self_kind_name(*s))
        .collect();
    assert_eq!(
        selfk,
        STDLIB_SELF_KIND_VARIANTS,
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/param_info.rs)",
            "SelfKind",
            "variant list no longer equals core/meta/reflection.vr SelfKind",
        )
    );

    let src: Vec<&str> = META_METHOD_SOURCE_ALL
        .iter()
        .map(|m| meta_method_source_name(*m))
        .collect();
    assert_eq!(
        src,
        STDLIB_METHOD_SOURCE_VARIANTS,
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/method_resolution.rs)",
            "MethodSource",
            "variant list no longer equals core/meta/reflection.vr MethodSource",
        )
    );

    let vk: Vec<&str> = META_VARIANT_KIND_ALL
        .iter()
        .map(|v| meta_variant_kind_name(*v))
        .collect();
    assert_eq!(
        vk,
        STDLIB_VARIANT_KIND_VARIANTS,
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/type_kind.rs)",
            "VariantKind",
            "variant list no longer equals core/meta/reflection.vr VariantKind",
        )
    );

    let gpk: Vec<&str> = META_GENERIC_PARAM_KIND_ALL
        .iter()
        .map(|g| meta_generic_param_kind_name(*g))
        .collect();
    assert_eq!(
        gpk,
        STDLIB_GENERIC_PARAM_KIND_VARIANTS,
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/generic_param.rs)",
            "GenericParamKind",
            "variant list no longer equals core/meta/reflection.vr GenericParamKind",
        )
    );
}

#[test]
fn meta_mirror_type_kind_discriminants() {
    for (i, k) in META_TYPE_KIND_ALL.iter().enumerate() {
        assert_eq!(
            *k as u8,
            i as u8,
            "{}",
            drift_msg(
                "meta-runtime mirror (meta/reflection/type_kind.rs)",
                "TypeKind",
                "discriminant order changed",
            )
        );
    }
}

#[test]
fn meta_mirror_type_kind_matches_stdlib_strict() {
    let names: Vec<&str> = META_TYPE_KIND_ALL
        .iter()
        .map(|k| meta_type_kind_name(*k))
        .collect();
    assert_eq!(
        names,
        STDLIB_TYPE_KIND_VARIANTS,
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/type_kind.rs)",
            "TypeKind",
            "variant list does not equal core/meta/reflection.vr TypeKind",
        )
    );
}

// ---- struct compile pins. Each builder names EVERY field in a struct
// ---- literal: a field ADDED to the mirror -> E0063 "missing field";
// ---- a field REMOVED/RENAMED -> E0560 "no field named". The paired
// ---- `..`-less destructuring in the test doubles the pin.

fn build_meta_field_info() -> meta_refl::FieldInfo {
    meta_refl::FieldInfo {
        name: Text::from("x"),
        index: 0,
        type_name: Text::from("Int"),
        type_kind: meta_refl::TypeKind::Primitive,
        visibility: meta_refl::Visibility::Public,
        is_mutable: false,
        attributes: List::<verum_ast::Attribute>::new(),
        doc: Maybe::None,
        span: Span::default(),
    }
}

fn build_meta_variant_info() -> meta_refl::VariantInfo {
    meta_refl::VariantInfo {
        name: Text::from("Some"),
        index: 0,
        kind: meta_refl::VariantKind::Tuple,
        fields: List::new(),
        attributes: List::<verum_ast::Attribute>::new(),
        doc: Maybe::None,
        span: Span::default(),
    }
}

fn build_meta_generic_param() -> meta_refl::GenericParam {
    meta_refl::GenericParam {
        name: Text::from("T"),
        index: 0,
        kind: meta_refl::GenericParamKind::Type,
        bounds: List::new(),
        default: Maybe::None,
        span: Span::default(),
    }
}

fn build_meta_lifetime_param() -> meta_refl::LifetimeParam {
    meta_refl::LifetimeParam {
        name: Text::from("a"),
        index: 0,
        bounds: List::new(),
        is_static: false,
        is_anonymous: false,
        span: Span::default(),
    }
}

fn build_meta_param_info() -> meta_refl::ParamInfo {
    meta_refl::ParamInfo {
        name: Text::from("p"),
        index: 0,
        type_name: Text::from("Int"),
        type_kind: meta_refl::TypeKind::Primitive,
        is_mut: false,
        is_self_param: false,
        self_kind: Maybe::None,
        default: Maybe::None,
        attributes: List::<verum_ast::Attribute>::new(),
        span: Span::default(),
    }
}

fn build_meta_function_info() -> meta_refl::FunctionInfo {
    meta_refl::FunctionInfo {
        name: Text::from("f"),
        path: Text::from("m.f"),
        generics: List::new(),
        params: List::new(),
        return_type: Text::from("Int"),
        return_kind: meta_refl::TypeKind::Primitive,
        is_async: false,
        is_const: false,
        is_unsafe: false,
        is_pure: false,
        is_meta: false,
        contexts: List::new(),
        attributes: List::<verum_ast::Attribute>::new(),
        doc: Maybe::None,
        visibility: meta_refl::Visibility::Public,
        span: Span::default(),
    }
}

fn build_meta_protocol_info() -> meta_refl::ProtocolInfo {
    meta_refl::ProtocolInfo {
        name: Text::from("P"),
        path: Text::from("m.P"),
        generics: List::new(),
        super_protocols: List::new(),
        associated_types: List::new(),
        required_methods: List::new(),
        provided_methods: List::new(),
        attributes: List::<verum_ast::Attribute>::new(),
        doc: Maybe::None,
        span: Span::default(),
    }
}

fn build_meta_associated_type_info() -> meta_refl::AssociatedTypeInfo {
    meta_refl::AssociatedTypeInfo {
        name: Text::from("Item"),
        bounds: List::new(),
        default: Maybe::None,
        doc: Maybe::None,
        span: Span::default(),
    }
}

fn build_meta_trait_bound() -> meta_refl::TraitBound {
    meta_refl::TraitBound {
        protocol_name: Text::from("Clone"),
        protocol_path: Text::from("core.Clone"),
        type_args: List::new(),
        associated_types: List::new(),
        is_negative: false,
        is_maybe: false,
        span: Span::default(),
    }
}

fn build_meta_ownership_info() -> meta_refl::OwnershipInfo {
    meta_refl::OwnershipInfo {
        is_copy: false,
        is_clone: true,
        is_send: true,
        is_sync: true,
        has_drop: false,
        needs_drop: false,
        is_unpin: true,
        has_interior_mutability: false,
        blocking_fields: List::new(),
    }
}

fn build_meta_field_offset() -> meta_refl::FieldOffset {
    meta_refl::FieldOffset {
        name: Text::from("x"),
        offset: 0,
        size: 8,
        align: 8,
        padding_before: 0,
    }
}

fn build_meta_method_resolution() -> meta_refl::MethodResolution {
    meta_refl::MethodResolution {
        function: build_meta_function_info(),
        source: meta_refl::MethodSource::Inherent,
        providing_protocol: Maybe::None,
        is_default_impl: false,
    }
}

fn build_meta_type_info() -> meta_refl::TypeInfo {
    meta_refl::TypeInfo {
        name: Text::from("T"),
        kind: meta_refl::TypeKind::Struct,
        generics: List::new(),
        doc: Maybe::None,
        attributes: List::new(),
        implements: List::new(),
        fields: List::new(),
        variants: List::new(),
        methods: List::new(),
    }
}

// Bind the tested field inventory to the very same identifiers that Rust
// checks for exhaustiveness. No independently maintained "mirror" lists.
macro_rules! fields {
    ($module:ident, $name:ident, $value:expr, $($field:ident),+ $(,)?) => {{
        let $module::$name { $($field),+ } = $value;
        let _ = ($($field),+);
        &[$(stringify!($field)),+] as &[&str]
    }};
}

#[test]
fn meta_mirror_records_match_stdlib_strict() {
    let source = read_reflection_vr();
    macro_rules! check {
        ($file:literal, $record:ident, $builder:ident, $($field:ident),+ $(,)?) => {{
            let names = fields!(meta_refl, $record, $builder(), $($field),+);
            let name = stringify!($record);
            assert_eq!(extract_vr_fields(&source, name), names, "{name}");
            let implementation = include_str!(concat!("../src/meta/reflection/", $file, ".rs"));
            let (_, declaration) = implementation.split_once(concat!("pub struct ", stringify!($record))).unwrap();
            let fields: List<_> = declaration.split_once('}').unwrap().0.lines()
                .filter_map(|line| line.trim().strip_prefix("pub ")?.split_once(':').map(|(name, _)| name))
                .collect();
            assert_eq!(fields.as_slice(), names, "Rust field order for {name}");
        }};
    }
    check!(
        "field_info",
        FieldInfo,
        build_meta_field_info,
        name,
        index,
        type_name,
        type_kind,
        visibility,
        is_mutable,
        attributes,
        doc,
        span
    );
    check!(
        "variant_info",
        VariantInfo,
        build_meta_variant_info,
        name,
        index,
        kind,
        fields,
        attributes,
        doc,
        span
    );
    check!(
        "generic_param",
        GenericParam,
        build_meta_generic_param,
        name,
        index,
        kind,
        bounds,
        default,
        span
    );
    check!(
        "generic_param",
        LifetimeParam,
        build_meta_lifetime_param,
        name,
        index,
        bounds,
        is_static,
        is_anonymous,
        span
    );
    check!(
        "param_info",
        ParamInfo,
        build_meta_param_info,
        name,
        index,
        type_name,
        type_kind,
        is_mut,
        is_self_param,
        self_kind,
        default,
        attributes,
        span
    );
    check!(
        "function_info",
        FunctionInfo,
        build_meta_function_info,
        name,
        path,
        generics,
        params,
        return_type,
        return_kind,
        is_async,
        is_const,
        is_unsafe,
        is_pure,
        is_meta,
        contexts,
        attributes,
        doc,
        visibility,
        span
    );
    check!(
        "protocol_info",
        ProtocolInfo,
        build_meta_protocol_info,
        name,
        path,
        generics,
        super_protocols,
        associated_types,
        required_methods,
        provided_methods,
        attributes,
        doc,
        span
    );
    check!(
        "protocol_info",
        AssociatedTypeInfo,
        build_meta_associated_type_info,
        name,
        bounds,
        default,
        doc,
        span
    );
    check!(
        "trait_bound",
        TraitBound,
        build_meta_trait_bound,
        protocol_name,
        protocol_path,
        type_args,
        associated_types,
        is_negative,
        is_maybe,
        span
    );
    check!(
        "ownership_info",
        OwnershipInfo,
        build_meta_ownership_info,
        is_copy,
        is_clone,
        is_send,
        is_sync,
        has_drop,
        needs_drop,
        is_unpin,
        has_interior_mutability,
        blocking_fields
    );
    check!(
        "field_info",
        FieldOffset,
        build_meta_field_offset,
        name,
        offset,
        size,
        align,
        padding_before
    );
    check!(
        "method_resolution",
        MethodResolution,
        build_meta_method_resolution,
        function,
        source,
        providing_protocol,
        is_default_impl
    );
}

#[test]
fn meta_mirror_record_construction() {
    let span = Span::new(4, 7, verum_ast::FileId::new(3));
    let field = meta_refl::FieldInfo::new("n".into(), Type::int(span), 0)
        .with_attribute("serialize".into());
    assert_eq!(field.type_name.as_str(), "Int");
    assert_eq!(field.type_kind, meta_refl::TypeKind::Primitive);
    assert_eq!(field.span, span);
    assert_eq!(field.attributes[0].span, span);
    assert!(field.has_attribute("serialize"));
    assert!(!field.has_attribute("other"));
    let names = fields!(
        meta_refl,
        TypeInfo,
        build_meta_type_info(),
        name,
        kind,
        generics,
        doc,
        attributes,
        implements,
        fields,
        variants,
        methods
    );
    assert_eq!(names.len(), 9);
}

#[test]
fn meta_mirror_visibility_keyword() {
    use meta_refl::Visibility::*;
    for (visibility, expected) in [
        (Public, Some("public")),
        (Private, None),
        (Crate, Some("public(crate)")),
        (Super, Some("public(super)")),
        (In("other".into()), Some("public(in other)")),
    ] {
        assert_eq!(visibility.keyword().as_deref(), expected);
    }
}

#[test]
fn meta_mirror_visibility_keyword_in_matches_stdlib_strict() {
    let v = meta_refl::Visibility::In(Text::from("crate.mod"));
    assert_eq!(
        v.keyword().as_deref(),
        Some("public(in crate.mod)"),
        "{}",
        drift_msg(
            "meta-runtime mirror (meta/reflection/type_kind.rs)",
            "Visibility::keyword(In)",
            "does not implement the stdlib Some(\"public(in {path})\") behavior",
        )
    );
}

fn build_derive_type_info() -> derive_side::TypeInfo {
    let span = Span::default();
    derive_side::TypeInfo {
        name: Text::from("T"),
        generics: List::new(),
        fields: List::new(),
        variants: List::new(),
        is_enum: false,
        is_newtype: false,
        is_refinement: false,
        span,
    }
}

#[test]
fn derive_mirror_codegen_payload() {
    let names = fields!(
        derive_side,
        TypeInfo,
        build_derive_type_info(),
        name,
        generics,
        fields,
        variants,
        is_enum,
        is_newtype,
        is_refinement,
        span
    );
    assert_eq!(names.len(), 8);
    let span = Span::new(3, 9, verum_ast::FileId::new(8));
    let field = derive_side::DeriveField::from_record_field(&source_field(span), 2);
    assert!(!field.is_required());
    let derive_side::DeriveField {
        info,
        ty,
        is_positional,
        default_value,
    } = field;
    assert_eq!(ty, Type::int(span));
    assert!(!is_positional);
    assert_eq!(default_value, source_field(span).default_value);
    assert_eq!(info.index, 2);
}

fn source_field(span: Span) -> verum_ast::decl::RecordField {
    let mut field = verum_ast::decl::RecordField::new(
        verum_ast::Visibility::PublicSuper,
        verum_ast::ty::Ident::new("item", span),
        Type::int(span),
        span,
    );
    field.default_value = Some(derive_side::int_lit(7, span));
    field.attributes.push(verum_ast::Attribute::new(
        "doc".into(),
        Some(List::from_iter([derive_side::string_lit("payload", span)])),
        span,
    ));
    field
}

#[test]
fn derive_mirror_field_info_matches_stdlib_strict() {
    let span = Span::new(11, 32, verum_ast::FileId::new(1));
    let record = source_field(span);
    let field = derive_side::DeriveField::from_record_field(&record, 2);
    let expected = derive_side::FieldInfo {
        name: "item".into(),
        index: 2,
        type_name: "Int".into(),
        type_kind: meta_refl::TypeKind::Primitive,
        visibility: verum_ast::Visibility::PublicSuper,
        is_mutable: false,
        attributes: record.attributes.clone(),
        doc: Some("payload".into()),
        span,
    };
    assert_eq!(field.info, expected);
    let names = fields!(
        derive_side,
        FieldInfo,
        field.info,
        name,
        index,
        type_name,
        type_kind,
        visibility,
        is_mutable,
        attributes,
        doc,
        span
    );
    assert_eq!(names, STDLIB_FIELD_INFO_FIELDS);
}

#[test]
fn derive_mirror_variant_info_matches_stdlib_strict() {
    use meta_refl::VariantKind;
    use verum_ast::decl::{Variant, VariantData};
    let span = Span::new(41, 55, verum_ast::FileId::new(1));
    let record = source_field(span);
    for (data, expected) in [
        (None, VariantKind::Unit),
        (Some(VariantData::Tuple(List::new())), VariantKind::Tuple),
        (Some(VariantData::Record(List::new())), VariantKind::Struct),
        (
            Some(VariantData::Tuple(List::from_iter([Type::int(span)]))),
            VariantKind::Tuple,
        ),
        (
            Some(VariantData::Record(List::from_iter([record.clone()]))),
            VariantKind::Struct,
        ),
    ] {
        let variant = Variant::with_attributes(
            verum_ast::ty::Ident::new("V", span),
            data,
            record.attributes.clone(),
            span,
        );
        let info = derive_side::VariantInfo::from_variant(&variant, 4);
        assert_eq!(info.kind, expected);
        assert_eq!(info.is_unit(), expected == VariantKind::Unit);
        assert_eq!(info.is_tuple(), expected == VariantKind::Tuple);
        assert_eq!(info.attributes, variant.attributes);
        assert_eq!(info.doc.as_deref(), Some("payload"));
        assert_eq!(info.span, span);
        assert_eq!(info.index, 4);
        if let Some(field) = info.fields.first() {
            assert_eq!(field.is_positional, expected == VariantKind::Tuple);
            assert_eq!(field.ty, record.ty);
        }
        let names = fields!(
            derive_side,
            VariantInfo,
            info,
            name,
            index,
            kind,
            fields,
            attributes,
            doc,
            span
        );
        assert_eq!(names, STDLIB_VARIANT_INFO_FIELDS);
    }
}
