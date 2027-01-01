//! Expr → SMT-LIB2 Translator.
//!
//! Translates Verum AST expressions into SMT-LIB2 string form
//! suitable for injection into Z3 via `Solver::from_string`. This
//! is the missing piece that connects the refinement-reflection
//! registry to real user-function definitions: once a function's
//! body is translated here, the registry axiom becomes a genuine
//! unfolding rule rather than a placeholder.
//!
//! ## Supported expression shapes
//!
//! | Verum AST | SMT-LIB2 |
//! |---|---|
//! | `42` (Int literal) | `42` |
//! | `true` / `false` | `true` / `false` |
//! | `x` (variable) | `x` |
//! | `a + b` | `(+ a b)` |
//! | `a - b` | `(- a b)` |
//! | `a * b` | `(* a b)` |
//! | `a / b` | `(div a b)` |
//! | `a % b` | `(mod a b)` |
//! | `a == b` | `(= a b)` |
//! | `a != b` | `(not (= a b))` |
//! | `a < b` | `(< a b)` |
//! | `a <= b` | `(<= a b)` |
//! | `a > b` | `(> a b)` |
//! | `a >= b` | `(>= a b)` |
//! | `a && b` | `(and a b)` |
//! | `a \|\| b` | `(or a b)` |
//! | `!a` | `(not a)` |
//! | `-a` | `(- a)` |
//! | `if c { t } else { e }` | `(ite c t e)` |
//! | `f(a, b)` | `(f a b)` |
//! | `(expr)` | recurse |
//!
//! Unsupported shapes return `Err` — the caller decides whether
//! to skip reflection or report a diagnostic.
//!
//! ## Soundness
//!
//! The translator is conservative: if it encounters an expression
//! it cannot represent in QF_LIA/QF_NIA (the integer-arithmetic
//! fragment Z3 handles well), it returns `Err` rather than
//! producing an incorrect axiom. This means some reflectable
//! functions won't be reflected — but no incorrect axiom will
//! ever be emitted.

use verum_common::Text;

use verum_ast::expr::{BinOp, Expr, ExprKind, UnOp};
use verum_ast::literal::LiteralKind;

/// Result of translating an expression to SMT-LIB2.
pub type SmtResult = Result<String, SmtTranslateError>;

/// Errors from the Expr→SMT-LIB translator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtTranslateError {
    /// Expression shape not supported in SMT-LIB2 translation.
    UnsupportedExpr { description: String },
    /// Binary operator not mapped to SMT-LIB2.
    UnsupportedOp { op: String },
}

impl std::fmt::Display for SmtTranslateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedExpr { description } => {
                write!(f, "cannot translate to SMT-LIB: {}", description)
            }
            Self::UnsupportedOp { op } => {
                write!(f, "unsupported operator for SMT-LIB: {}", op)
            }
        }
    }
}

impl std::error::Error for SmtTranslateError {}

/// Signature of one member (protocol/impl method) for reflection.
#[derive(Debug, Clone)]
pub struct MemberSig {
    /// Sorts of the explicit arguments (self excluded).
    pub arg_sorts: Vec<String>,
    /// Sort of the return value.
    pub ret_sort: String,
    /// The return type's NAME when it is a named (opaque) type —
    /// this is what lets a chained call keep resolving members.
    pub ret_type_name: Option<String>,
}

/// Module-level type facts the member arms translate against.
///
/// The core translator is deliberately context-free; member access
/// (`w.field`, `p.cond()`) needs to know the receiver's TYPE to name
/// its projection symbol, so the reflection entry points thread this
/// env through. An empty env refuses every member expression — the
/// pre-env behaviour, byte for byte.
#[derive(Debug, Clone, Default)]
pub struct ReflectionTypeEnv {
    /// Value name (function parameter) → named type.
    pub bindings: std::collections::HashMap<String, String>,
    /// Record type → field → (sort, named type when opaque).
    pub record_fields:
        std::collections::HashMap<String, std::collections::HashMap<String, (String, Option<String>)>>,
    /// Type (record, protocol, impl target) → method → signature.
    pub methods: std::collections::HashMap<String, std::collections::HashMap<String, MemberSig>>,
    /// Sum type → its constructors, in declaration order, each with the
    /// SORTS of its payload positions.
    ///
    /// A nullary constructor has an empty payload list and needs no
    /// machinery beyond the constant it already is. One with a payload
    /// gets a discriminant predicate and one projection per position —
    /// see `solver_symbols::discriminant` / `::payload`.
    pub variants: std::collections::HashMap<String, Vec<(String, Vec<String>)>>,
    /// Newtype or tuple type → its positions, each with the SORT and
    /// the named type when that position is opaque.
    ///
    /// The positional counterpart of `record_fields`, and needed for
    /// the same reason: without it `a.0.bytes` cannot be resolved,
    /// because nothing names the type of `a.0`. A newtype over a record
    /// is how the showcase writes a digest — `type Narrow is (Hash<32>)`
    /// — so every claim about one stopped there.
    pub positional: std::collections::HashMap<String, Vec<(String, Option<String>)>>,
}

/// The reflection and proof-search encoders must agree on each projection.
pub fn record_layout(
    fields: &[verum_ast::decl::RecordField],
) -> std::collections::HashMap<String, (String, Option<String>)> {
    fields.iter().map(|field| {
        (field.name.as_str().to_owned(), type_to_sort_and_name(&field.ty))
    }).collect()
}

impl ReflectionTypeEnv {
    /// The checker excludes local collisions. Apply its exact spelling after
    /// ambient sibling discovery to shadow conflicting short names of any kind.
    pub fn bind_mounted_types(&mut self, mounted: &crate::source_words::MountedTypes<'_>) {
        for (name, decl) in mounted.iter() {
            self.variants.remove(name.as_str());
            self.record_fields.remove(name.as_str());
            self.positional.remove(name.as_str());
            if name != &decl.name.name {
                self.methods.remove(name.as_str());
            }
            if let verum_ast::TypeDeclBody::Record(fields) = &decl.body {
                self.record_fields.insert(name.as_str().to_owned(), record_layout(fields));
            } else if decl.visibility == verum_ast::Visibility::Public
                && let Some(finite) = crate::proof_search::FiniteVariant::from_declaration(decl)
            {
                // The selected declaration supplies both the pattern set and
                // proof-search coverage. Payload cases remain opaque here.
                let cases = finite.constructors().iter()
                    .map(|ctor| (ctor.as_str().to_owned(), Default::default()))
                    .collect();
                self.variants.insert(name.as_str().to_owned(), cases);
            }
        }
    }

    /// Harvest record fields and protocol/impl method signatures from
    /// a module — the same single-file scope the reflection scan
    /// itself walks.
    pub fn from_module(module: &verum_ast::Module) -> Self {
        let mut env = Self::default();
        env.absorb_types_from(module, true);
        env
    }

    /// Sibling membership cannot authorize constructors or exhaustive matches.
    pub fn absorb_sibling_members(&mut self, module: &verum_ast::Module) {
        self.absorb_types_from(module, false);
    }

    fn absorb_types_from(&mut self, module: &verum_ast::Module, local: bool) {
        use verum_ast::ItemKind;
        use verum_ast::decl::{ImplItemKind, ImplKind, ProtocolItemKind, TypeDeclBody};
        let mut env = &mut *self;

        let add_methods =
            |env: &mut Self, type_name: &str, funcs: &mut dyn Iterator<Item = &verum_ast::FunctionDecl>| {
                for fd in funcs {
                    let arg_sorts: Vec<String> = fd
                        .params
                        .iter()
                        .filter_map(|p| match &p.kind {
                            verum_ast::decl::FunctionParamKind::Regular { ty, .. } => {
                                Some(type_to_sort(ty))
                            }
                            _ => None,
                        })
                        .collect();
                    let (ret_sort, ret_type_name) = fd
                        .return_type
                        .as_ref()
                        .map(type_to_sort_and_name)
                        .unwrap_or_else(|| ("Bool".to_string(), None));
                    env.methods
                        .entry(type_name.to_string())
                        .or_default()
                        .insert(
                            fd.name.name.as_str().to_string(),
                            MemberSig {
                                arg_sorts,
                                ret_sort,
                                ret_type_name,
                            },
                        );
                }
            };

        for item in &module.items {
            match &item.kind {
                ItemKind::Type(td) => match &td.body {
                    TypeDeclBody::Variant(vs) if local => {
                        // First declarer wins — see `absorb_types_from`.
                        let name = td.name.name.as_str().to_string();
                        if env.variants.contains_key(&name) {
                            continue;
                        }
                        let ctors: Vec<(String, Vec<String>)> = vs
                            .iter()
                            .map(|v| {
                                let payload = match &v.data {
                                    verum_common::Maybe::Some(
                                        verum_ast::decl::VariantData::Tuple(tys),
                                    ) => tys.iter().map(type_to_sort).collect(),
                                    verum_common::Maybe::Some(
                                        verum_ast::decl::VariantData::Record(fs),
                                    ) => fs.iter().map(|f| type_to_sort(&f.ty)).collect(),
                                    verum_common::Maybe::None => Vec::new(),
                                };
                                (v.name.name.as_str().to_string(), payload)
                            })
                            .collect();
                        env.variants.insert(name, ctors);
                    }
                    TypeDeclBody::Record(fields) => {
                        // First declarer wins — see `absorb_types_from`.
                        let name = td.name.name.as_str().to_string();
                        env.record_fields.entry(name).or_insert_with(|| record_layout(fields));
                    }
                    TypeDeclBody::Protocol(p) => {
                        let mut fns = p.items.iter().filter_map(|it| match &it.kind {
                            ProtocolItemKind::Function { decl, .. } => Some(decl),
                            _ => None,
                        });
                        add_methods(&mut env, td.name.name.as_str(), &mut fns);
                    }
                    // A newtype is a tuple of one. Recording both here
                    // is what lets `a.0` be given a type, and without a
                    // type its own `.bytes` cannot be resolved either.
                    TypeDeclBody::Newtype(ty) => {
                        let name = td.name.name.as_str().to_string();
                        env.positional
                            .entry(name)
                            .or_insert_with(|| vec![type_to_sort_and_name(ty)]);
                    }
                    TypeDeclBody::Tuple(tys) => {
                        let name = td.name.name.as_str().to_string();
                        env.positional.entry(name).or_insert_with(|| {
                            tys.iter().map(type_to_sort_and_name).collect()
                        });
                    }
                    _ => {}
                },
                ItemKind::Protocol(p) => {
                    let mut fns = p.items.iter().filter_map(|it| match &it.kind {
                        ProtocolItemKind::Function { decl, .. } => Some(decl),
                        _ => None,
                    });
                    add_methods(&mut env, p.name.name.as_str(), &mut fns);
                }
                ItemKind::Impl(imp) => {
                    let target = match &imp.kind {
                        ImplKind::Inherent(ty) => type_to_sort_and_name(ty).1,
                        ImplKind::Protocol { for_type, .. } => type_to_sort_and_name(for_type).1,
                    };
                    if let Some(target) = target {
                        let mut fns = imp.items.iter().filter_map(|it| match &it.kind {
                            ImplItemKind::Function(fd) => Some(fd),
                            _ => None,
                        });
                        add_methods(&mut env, target.as_str(), &mut fns);
                    }
                }
                _ => {}
            }
        }
    }
}

/// The named type of a member-bearing expression, resolved through
/// the env: a parameter carries its declared type; a field carries
/// the record's field type; a method call carries its return type.
fn member_type_name(expr: &Expr, env: &ReflectionTypeEnv) -> Option<String> {
    match &expr.kind {
        ExprKind::Path(p) => {
            let id = p.as_ident()?;
            env.bindings.get(id.as_str()).cloned()
        }
        ExprKind::Field { expr: obj, field } => {
            let t = member_type_name(obj, env)?;
            env.record_fields
                .get(&t)?
                .get(field.name.as_str())?
                .1
                .clone()
        }
        ExprKind::MethodCall {
            receiver, method, ..
        } => {
            let t = member_type_name(receiver, env)?;
            env.methods
                .get(&t)?
                .get(method.name.as_str())?
                .ret_type_name
                .clone()
        }
        ExprKind::TupleIndex { expr: obj, index } => {
            let t = member_type_name(obj, env)?;
            env.positional.get(&t)?.get(*index as usize)?.1.clone()
        }
        ExprKind::Paren(inner) => member_type_name(inner, env),
        _ => None,
    }
}

/// The SORT of a member-bearing expression, by the same walk as
/// [`member_type_name`].
///
/// Needed because a symbol that carries its argument's sort in its NAME
/// — `solver_symbols::index` does, so that one name never carries two
/// signatures — can only be spelled identically by both translators if
/// both compute the same sort. The goal side reads it off the Z3 value;
/// this reads it off the declared type, and the two agree because both
/// go through `type_to_sort_and_name`.
fn member_sort(expr: &Expr, env: &ReflectionTypeEnv) -> Option<String> {
    match &expr.kind {
        ExprKind::Path(p) => {
            let id = p.as_ident()?;
            env.bindings
                .get(id.as_str())
                .map(|t| crate::solver_symbols::opaque_sort(t))
        }
        ExprKind::Field { expr: obj, field } => {
            let t = member_type_name(obj, env)?;
            Some(env.record_fields.get(&t)?.get(field.name.as_str())?.0.clone())
        }
        ExprKind::TupleIndex { expr: obj, index } => {
            let t = member_type_name(obj, env)?;
            Some(env.positional.get(&t)?.get(*index as usize)?.0.clone())
        }
        ExprKind::Paren(inner) => member_sort(inner, env),
        _ => None,
    }
}

/// Build one arm of a `match` whose pattern carries a PAYLOAD.
///
/// Answers `(condition, body)`. The condition is a discriminant
/// predicate over the scrutinee; the body is the arm translated with
/// each bound name replaced by a projection of that scrutinee.
///
/// Declines — and so declines the whole reflection — when it cannot
/// name the scrutinee's TYPE, when that type's constructors are not
/// known, when the constructor named is not one of them, or when the
/// pattern binds anything but plain identifiers. A partial answer here
/// would be a body that is not the function's.
fn payload_arm(
    scrut: &Expr,
    scrut_smt: &str,
    path: &verum_ast::ty::Path,
    data: &verum_ast::pattern::VariantPatternData,
    body: &Expr,
    env: &ReflectionTypeEnv,
    aux: &mut std::collections::BTreeSet<String>,
) -> Result<(String, String), SmtTranslateError> {
    use verum_ast::pattern::PatternKind;

    let decline = |what: &str| SmtTranslateError::UnsupportedExpr {
        description: what.to_string(),
    };

    // The caller has checked the qualified constructor against the
    // scrutinee type. A path's spelling cannot supply missing type facts.
    let Some(verum_ast::PathSegment::Name(name)) = path.segments.last() else {
        return Err(decline("variant pattern with no constructor name"));
    };
    let ctor = name.as_str();
    let scrut_type = member_type_name(scrut, env)
        .ok_or_else(|| decline("payload match on a scrutinee of unknown type"))?;

    let ctors = env
        .variants
        .get(&scrut_type)
        .ok_or_else(|| decline("payload match on a type with no known constructors"))?;
    let payload_sorts = ctors
        .iter()
        .find(|(name, _)| name == ctor)
        .map(|(_, sorts)| sorts.clone())
        .ok_or_else(|| decline("payload match on an unknown constructor"))?;

    // The bound names, in order.
    // Named fields can appear in any order. The registry records only
    // positional sorts, so no record-to-position mapping is available
    // when a field is bound to an identifier. When every field pattern
    // is a wildcard (e.g. `OqClosed { closing_reference: _ }`), zero
    // payload bindings are extracted and only the constructor
    // discriminant is needed.
    let scrut_sort = crate::solver_symbols::opaque_sort(&scrut_type);
    note_sort(aux, &scrut_sort);

    let mut substituted = body.clone();
    match data {
        verum_ast::pattern::VariantPatternData::Tuple(bound) => {
            if bound.len() != payload_sorts.len() {
                return Err(decline("payload pattern with the wrong number of bindings"));
            }
            // Each binding becomes a projection application, substituted into
            // the arm's body before translation.
            let mut projections = verum_common::Map::new();
            for (i, pat) in bound.iter().enumerate() {
                let name = match &pat.kind {
                    PatternKind::Ident { name, by_ref: false, mutable: false, subpattern: None } => {
                        if projections.contains_key(&name.as_str()) {
                            return Err(decline("duplicate match payload binding"));
                        }
                        name.as_str()
                    }
                    PatternKind::Wildcard => continue,
                    _ => return Err(decline("payload pattern binding a non-identifier")),
                };
                let proj = crate::solver_symbols::payload(&scrut_type, ctor, i);
                note_decl(
                    aux,
                    format!("(declare-fun {} ({}) {})", proj, scrut_sort, payload_sorts[i]),
                );
                note_sort(aux, &payload_sorts[i]);
                projections.insert(name, Text::from(format!("({proj} {scrut_smt})")));
            }
            if !projections.is_empty() {
                substitute_projections(&mut substituted, &projections)?;
            }
        }
        verum_ast::pattern::VariantPatternData::Record { fields, .. } => {
            let all_wildcards = fields.iter().all(|fp| {
                fp.pattern
                    .as_ref()
                    .is_some_and(|p| matches!(p.kind, PatternKind::Wildcard))
            });
            if !all_wildcards {
                return Err(decline("record payload requires a checked field mapping"));
            }
        }
    }

    let disc = crate::solver_symbols::discriminant(&scrut_type, ctor);
    note_decl(aux, format!("(declare-fun {} ({}) Bool)", disc, scrut_sort));
    note_variant_discriminant_facts(&scrut_type, ctors, &scrut_sort, aux);

    let body_smt = expr_to_smtlib_env(&substituted, env, aux)?;
    Ok((format!("({} {})", disc, scrut_smt), body_smt))
}

/// Declare every constructor's discriminant for a type and say what
/// they mean, once.
///
/// Three facts, and each is needed by a different kind of claim:
///
///   * EXHAUSTIVE — some constructor holds. Without it the solver may
///     pick a value that is none of them.
///   * DISJOINT — no two hold together. This is what makes "it is an
///     `Err`, so it is not an `Ok`" available, which is the whole of an
///     `accepts exactly when` claim.
///   * for a NULLARY constructor, the discriminant is exactly equality
///     with its constant, so the two spellings of the same test —
///     `(= k path_K.A)` from a nullary arm and `(Verum!is!K!A k)` from
///     a payload one — agree in a match that mixes them.
///
/// Emitted for the whole TYPE rather than the one constructor in hand,
/// because disjointness is a statement about pairs and a partial
/// version of it is worse than none.
fn note_variant_discriminant_facts(
    type_name: &str,
    ctors: &[(String, Vec<String>)],
    sort: &str,
    aux: &mut std::collections::BTreeSet<String>,
) {
    if ctors.is_empty() {
        return;
    }
    let disc_of = |c: &str| crate::solver_symbols::discriminant(type_name, c);
    for (name, _) in ctors {
        note_decl(aux, format!("(declare-fun {} ({}) Bool)", disc_of(name), sort));
    }

    let applied: Vec<String> = ctors
        .iter()
        .map(|(n, _)| format!("({} x)", disc_of(n)))
        .collect();
    if applied.len() == 1 {
        note_decl(
            aux,
            format!("(assert (forall ((x {})) {}))", sort, applied[0]),
        );
    } else {
        note_decl(
            aux,
            format!(
                "(assert (forall ((x {})) (or {})))",
                sort,
                applied.join(" ")
            ),
        );
        for i in 0..ctors.len() {
            for j in (i + 1)..ctors.len() {
                note_decl(
                    aux,
                    format!(
                        "(assert (forall ((x {})) (not (and {} {}))))",
                        sort, applied[i], applied[j]
                    ),
                );
            }
        }
    }

    for (name, payload) in ctors {
        if payload.is_empty() {
            note_decl(
                aux,
                format!(
                    "(assert (forall ((x {})) (= ({} x) (= x path_{}.{}))))",
                    sort,
                    disc_of(name),
                    type_name,
                    name
                ),
            );
        }
    }
}

/// Substitute the whole tuple simultaneously. Skipping a nested binding
/// would expose the outer parameter again, so decline any unmodelled scope.
fn substitute_projections(
    expr: &mut Expr,
    projections: &verum_common::Map<&str, Text>,
) -> Result<(), SmtTranslateError> {
    use verum_ast::visit_mut::{binder_name, each_child_expr_and_item_mut};
    let mut pending = verum_common::List::new();
    pending.push(expr);
    while let Some(node) = pending.pop() {
        match &node.kind {
            ExprKind::Path(path) => {
                if let [verum_ast::PathSegment::Name(name)] = path.segments.as_slice()
                    && let Some(symbol) = projections.get(&name.as_str())
                {
                    node.kind = ExprKind::Path(verum_ast::ty::Path::single(verum_ast::Ident::new(
                        format!("{RAW_SMT_PREFIX}{symbol}").as_str(),
                        node.span,
                    )));
                }
                continue;
            }
            ExprKind::Block(block) if block.stmts.is_empty() => {}
            ExprKind::If { condition, then_branch, .. }
                if then_branch.stmts.is_empty()
                    && matches!(condition.conditions.as_slice(), [verum_ast::expr::ConditionKind::Expr(_)]) => {}
            kind => {
                if let Some(scope) = binder_name(kind) {
                    return Err(SmtTranslateError::UnsupportedExpr {
                        description: format!("nested {scope} in match payload requires lexical scope"),
                    });
                }
            }
        }
        each_child_expr_and_item_mut(node, &mut |child| pending.push(child), &mut |_| {});
    }
    Ok(())
}

/// Prefix marking an identifier that is really a raw SMT-LIB term.
/// Chosen so no Verum identifier can collide with it.
const RAW_SMT_PREFIX: &str = "\u{0}smt:";

/// Note an auxiliary declaration; `Verum!`-prefixed sorts get their
/// `declare-sort` alongside. BTreeSet keeps emission deterministic.
fn note_decl(aux: &mut std::collections::BTreeSet<String>, decl: String) {
    aux.insert(decl);
}

fn note_sort(aux: &mut std::collections::BTreeSet<String>, sort: &str) {
    if sort.starts_with("Verum!") {
        // NOTE: lexicographically "(declare-fun" < "(declare-sort",
        // so raw BTreeSet order would emit uses before declarations —
        // the registry's block renderer partitions sorts first.
        aux.insert(format!("(declare-sort {} 0)", sort));
    }
}

/// Translate a Verum AST expression into an SMT-LIB2 string.
///
/// Context-free wrapper: member expressions (field access, method
/// calls) need [`ReflectionTypeEnv`] facts and are refused here.
pub fn expr_to_smtlib(expr: &Expr) -> SmtResult {
    let env = ReflectionTypeEnv::default();
    let mut aux = std::collections::BTreeSet::new();
    expr_to_smtlib_env(expr, &env, &mut aux)
}

/// Translate with module type facts; auxiliary `declare-sort` /
/// `declare-fun` lines for projection symbols accumulate in `aux`.
pub fn expr_to_smtlib_env(
    expr: &Expr,
    env: &ReflectionTypeEnv,
    aux: &mut std::collections::BTreeSet<String>,
) -> SmtResult {
    match &expr.kind {
        ExprKind::Literal(lit) => literal_to_smtlib(lit),

        ExprKind::Path(path) => path_to_smtlib(path),

        ExprKind::Binary { op, left, right } => {
            let l = expr_to_smtlib_env(left, env, aux)?;
            let r = expr_to_smtlib_env(right, env, aux)?;
            // BITWISE ops are not one operator name, so they cannot go
            // through `binop_to_smtlib` — they are an int2bv / bv2int
            // round trip, the same 64-bit one the goal translator
            // performs (T0956). Taught to the goal side only, they left
            // the reflection renderer answering "unsupported operator
            // for SMT-LIB" for exactly the bodies the goal side had just
            // learned to read.
            //
            // The conversion back is SIGNED, and that is not a detail:
            // the unsigned reading would make `(-1) & (-1)` equal to
            // 2^64-1, which is false, and a definition that says so
            // would let the solver prove it. `bv2nat` is the standard
            // unsigned conversion, so the sign is restored by testing
            // the top bit — which is what the goal side's
            // `to_int(signed = true)` does.
            if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) {
                let bv = match op {
                    BinOp::BitAnd => "bvand",
                    BinOp::BitOr => "bvor",
                    _ => "bvxor",
                };
                return Ok(format!(
                    "(let ((Verum!bv ({} ((_ int2bv 64) {}) ((_ int2bv 64) {})))) \
                     (ite (= ((_ extract 63 63) Verum!bv) #b1) \
                     (- (bv2nat Verum!bv) 18446744073709551616) \
                     (bv2nat Verum!bv)))",
                    bv, l, r
                ));
            }
            let smt_op = binop_to_smtlib(*op)?;
            match op {
                BinOp::Ne => Ok(format!("(not (= {} {}))", l, r)),
                _ => Ok(format!("({} {} {})", smt_op, l, r)),
            }
        }

        ExprKind::Unary { op, expr: inner } => {
            let inner_smt = expr_to_smtlib_env(inner, env, aux)?;
            match op {
                UnOp::Not => Ok(format!("(not {})", inner_smt)),
                UnOp::Neg => Ok(format!("(- {})", inner_smt)),
                _ => Err(SmtTranslateError::UnsupportedOp {
                    op: format!("{:?}", op),
                }),
            }
        }

        ExprKind::Paren(inner) => expr_to_smtlib_env(inner, env, aux),

        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            let cond_smt = if let [verum_ast::expr::ConditionKind::Expr(e)] =
                condition.conditions.as_slice()
                && then_branch.stmts.is_empty()
            {
                expr_to_smtlib_env(e, env, aux)?
            } else {
                return Err(SmtTranslateError::UnsupportedExpr {
                    description: "if requires a single expression condition and a pure tail".to_string(),
                });
            };

            // Then branch: Block with optional tail expression.
            let then_smt = if let verum_common::Maybe::Some(tail) = &then_branch.expr {
                expr_to_smtlib_env(tail, env, aux)?
            } else {
                return Err(SmtTranslateError::UnsupportedExpr {
                    description: "if-then branch without tail expression".to_string(),
                });
            };

            // Else branch
            let else_smt = if let verum_common::Maybe::Some(eb) = else_branch {
                expr_to_smtlib_env(eb, env, aux)?
            } else {
                return Err(SmtTranslateError::UnsupportedExpr {
                    description: "if without else branch".to_string(),
                });
            };

            Ok(format!("(ite {} {} {})", cond_smt, then_smt, else_smt))
        }

        ExprKind::Call { func, args, .. } => {
            // Higher-order calls through a function-typed formal parameter
            // (e.g. `tactic_fn(state)`) cannot be emitted as first-order
            // SMT-LIB applications `(tactic_fn state)`: in SMT-LIB a bound
            // variable of sort `Verum!Function` is not a function symbol.
            if let ExprKind::Path(p) = &func.kind
                && let Some(id) = p.as_ident()
                && env.bindings.contains_key(id.as_str())
            {
                return Err(SmtTranslateError::UnsupportedExpr {
                    description: format!("higher-order parameter call `{}`", id.as_str()),
                });
            }
            // Function spelling alone does not confer built-in semantics.
            // Keep calls intact so declared signatures and reflected bodies
            // determine their meaning in the proof engine.
            let func_name = expr_to_smtlib_env(func, env, aux)?;
            let mut parts = vec![func_name];
            for a in args.iter() {
                parts.push(expr_to_smtlib_env(a, env, aux)?);
            }
            if parts.len() == 1 {
                Ok(format!("({})", parts[0]))
            } else {
                Ok(format!("({})", parts.join(" ")))
            }
        }

        ExprKind::Block(block) => {
            // A block with a single tail expression and no statements
            // translates to just the tail expression.
            if block.stmts.is_empty() {
                if let verum_common::Maybe::Some(tail) = &block.expr {
                    return expr_to_smtlib_env(tail, env, aux);
                }
            }
            Err(SmtTranslateError::UnsupportedExpr {
                description: "block with statements".to_string(),
            })
        }

        ExprKind::Tuple(elements) if elements.len() == 1 => expr_to_smtlib_env(&elements[0], env, aux),

        // Enum-dispatch reflection: `match k { K.A => e1, K.B => e2 }` over a
        // variant scrutinee becomes a right-to-left `ite` chain, each arm
        // guarded by `(= k path_K.A)` — byte-identical to the trusted Z3-AST
        // translator (`translate.rs`) and the variant-disjointness axioms, so
        // the reflected body and the goal name the same solver constant.
        //
        // A reflected body becomes an axiom. Never translate an arm body
        // with a binding resolved as a same-named function parameter.
        ExprKind::Match { expr: scrut, arms } => {
            use verum_ast::{PathSegment, PatternKind};

            let decline = |reason: &str| SmtTranslateError::UnsupportedExpr {
                description: reason.to_string(),
            };
            let scrut_smt = expr_to_smtlib_env(scrut, env, aux)?;
            let owner = member_type_name(scrut, env);
            let variants = owner.as_ref().and_then(|name| env.variants.get(name));
            let mut covered = verum_common::Set::new();
            let mut has_default = false;
            let mut chain: Option<String> = None;
            for arm in arms.iter().rev() {
                if arm.guard.is_some() || arm.with_clause.is_some() {
                    return Err(decline("guarded or dependent match arm"));
                }
                let (path, data) = match &arm.pattern.kind {
                    PatternKind::Wildcard => {
                        has_default = true;
                        chain = Some(expr_to_smtlib_env(&arm.body, env, aux)?);
                        continue;
                    }
                    PatternKind::Ident { .. } => {
                        return Err(decline("match binding requires lexical scope"));
                    }
                    PatternKind::Variant { path, data } => (path, data.as_ref()),
                    PatternKind::Record { path, fields, rest: false } if fields.is_empty() => {
                        (path, None)
                    }
                    _ => return Err(decline("unsupported reflected match pattern")),
                };
                let [PathSegment::Name(scope), PathSegment::Name(ctor)] = path.segments.as_slice()
                else {
                    return Err(decline("match variant requires a qualified constructor"));
                };
                if owner.as_deref() != Some(scope.as_str()) {
                    return Err(decline("match variant does not belong to the scrutinee type"));
                }
                let (_, sorts) = variants
                    .and_then(|entries| entries.iter().find(|(name, _)| name == ctor.as_str()))
                    .ok_or_else(|| decline("unknown match constructor"))?;
                covered.insert(ctor.as_str());
                let (test, body) = match data {
                    Some(payload) if !sorts.is_empty() => {
                        payload_arm(scrut, &scrut_smt, path, payload, &arm.body, env, aux)?
                    }
                    None if sorts.is_empty() => (
                        format!("(= {} {})", scrut_smt, path_to_smtlib(path)?),
                        expr_to_smtlib_env(&arm.body, env, aux)?,
                    ),
                    _ => return Err(decline("match constructor payload mismatch")),
                };
                chain = Some(match chain {
                    Some(fallback) => format!("(ite {} {} {})", test, body, fallback),
                    None => body,
                });
            }
            if !has_default && !variants.is_some_and(|entries| {
                !entries.is_empty() && entries.iter().all(|(name, _)| covered.contains(&name.as_str()))
            }) {
                return Err(decline("reflected match is not known to be exhaustive"));
            }
            chain.ok_or_else(|| decline("match with no arms"))
        }

        // Record-field projection: `w.field` where `w`'s named type is
        // known to the env becomes an application of the projection
        // symbol `Verum!proj!<Type>!<field>`, declared alongside as an
        // uninterpreted function over the type's opaque sort. The
        // solver learns nothing about the field's VALUE — only that
        // the same receiver always projects to the same value, which
        // is exactly what lets a reflected field-conjunction body and
        // a hypothesis about the same receiver meet.
        ExprKind::Field { expr: obj, field } => {
            // TYPE-QUALIFIED first: `Held.None` is a variant CONSTANT
            // written in expression position, and the parser gives it
            // the same shape as a field access. It is not one — there
            // is no receiver whose type could be looked up, which is
            // why this used to decline with "field access on a value
            // whose named type is unknown: .None", and why a guard
            // comparing a variant against its own constant was
            // unreflectable while the same comparison inside a `match`
            // arm worked (that arm builds the constant from the
            // PATTERN's path and never reaches here). Same constant,
            // same spelling, one authority (T0906).
            if let ExprKind::Path(p) = &obj.kind
                && let Some(type_ident) = p.as_ident()
                && let Some(ctors) = env.variants.get(type_ident.as_str())
                && ctors.iter().any(|(n, _)| n == field.name.as_str())
            {
                return Ok(format!("path_{}.{}", type_ident.as_str(), field.name.as_str()));
            }
            let tn = member_type_name(obj, env).ok_or_else(|| SmtTranslateError::UnsupportedExpr {
                description: format!(
                    "field access on a value whose named type is unknown to reflection: .{}",
                    field.name.as_str()
                ),
            })?;
            let (fsort, _) = env
                .record_fields
                .get(&tn)
                .and_then(|m| m.get(field.name.as_str()))
                .cloned()
                .ok_or_else(|| SmtTranslateError::UnsupportedExpr {
                    description: format!("unknown field {}.{}", tn, field.name.as_str()),
                })?;
            let recv = expr_to_smtlib_env(obj, env, aux)?;
            let tsort = crate::solver_symbols::opaque_sort(&tn);
            note_sort(aux, &tsort);
            note_sort(aux, &fsort);
            let proj = crate::solver_symbols::projection(&tn, field.name.as_str());
            note_decl(
                aux,
                format!("(declare-fun {} ({}) {})", proj, tsort, fsort),
            );
            Ok(format!("({} {})", proj, recv))
        }

        // A cast is the identity here, and matches what the goal side
        // does (`translate.rs`: `Cast { expr, .. } => translate_expr(expr)`).
        // Both sides model every integer type as one `Int`, so widening
        // — which is every cast a verified body has been observed to
        // contain, `Byte as Int` above all — changes nothing. A
        // NARROWING cast is not the identity and this does not model it;
        // that limit is the goal side's too, and lifting it needs the
        // operand's width, which neither translator holds (T0956, T0961).
        ExprKind::Cast { expr: inner, .. } => expr_to_smtlib_env(inner, env, aux),

        // `a.0` — a positional projection, spelled with the same symbol
        // the goal side applies. Same device as a named field, and the
        // shape a newtype's payload takes: the showcase's hash
        // comparison reads `a.0.bytes[i]`, so without this arm its
        // reflected body could not be rendered at all even after the
        // fold had unrolled the loop that produced it (T0965).
        ExprKind::TupleIndex { expr: obj, index } => {
            let tn = member_type_name(obj, env).ok_or_else(|| {
                SmtTranslateError::UnsupportedExpr {
                    description: format!(
                        "positional access on a value whose named type is unknown to \
                         reflection: .{}",
                        index
                    ),
                }
            })?;
            let recv = expr_to_smtlib_env(obj, env, aux)?;
            let tsort = crate::solver_symbols::opaque_sort(&tn);
            note_sort(aux, &tsort);
            // The position's OWN sort. Declaring every projection as
            // Int-returning made a newtype over a record produce an
            // ill-sorted application — a record projection applied to
            // an integer — and Z3 answers that by rejecting the whole
            // block, so every reflected definition in the module goes
            // quiet at once (T0965).
            let psort = env
                .positional
                .get(&tn)
                .and_then(|ps| ps.get(*index as usize))
                .map(|(s, _)| s.clone())
                .unwrap_or_else(|| "Int".to_string());
            note_sort(aux, &psort);
            let proj = crate::solver_symbols::tuple_projection(&tsort, *index as usize);
            note_decl(
                aux,
                format!("(declare-fun {} ({}) {})", proj, tsort, psort),
            );
            Ok(format!("({} {})", proj, recv))
        }

        // Reading one element: `xs[i]`, as an application of the same
        // uninterpreted symbol the goal side emits.
        //
        // This arm did not exist, and neither did the goal side's — so a
        // reflected body containing an index was declined here while the
        // goal containing one failed to translate there. Both are the
        // same missing rule, and writing it on one side only would have
        // been worse than writing neither: a definition that spells the
        // read differently from the goal can never reach it, which is
        // exactly the drift `solver_symbols` exists to prevent (T0962).
        ExprKind::Index { expr: base, index } => {
            let b = expr_to_smtlib_env(base, env, aux)?;
            let i = expr_to_smtlib_env(index, env, aux)?;
            // The base's SORT is part of the symbol's name, so this
            // side has to compute the SAME sort the goal side reads off
            // the Z3 value — otherwise the two spell different symbols
            // and the definition never reaches the goal, which is the
            // failure mode `solver_symbols` exists to prevent. `Int` is
            // the fallback for a base whose type this side cannot name;
            // a plain identifier standing for an integer is exactly
            // that case (T0962, T0965).
            let base_sort =
                member_sort(base, env).unwrap_or_else(|| "Int".to_string());
            note_sort(aux, &base_sort);
            let sym = crate::solver_symbols::index(&base_sort);
            note_decl(
                aux,
                format!("(declare-fun {} ({} Int) Int)", sym, base_sort),
            );
            Ok(format!("({} {} {})", sym, b, i))
        }

        // Protocol/impl method call: `p.cond()` (chains included —
        // the receiver's type is resolved through method return
        // types) becomes `(Verum!method!<Type>!<name> recv args…)`,
        // an uninterpreted function of the receiver and arguments.
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let tn = member_type_name(receiver, env).ok_or_else(|| {
                SmtTranslateError::UnsupportedExpr {
                    description: format!(
                        "method call on a value whose named type is unknown to reflection: .{}()",
                        method.name.as_str()
                    ),
                }
            })?;
            let sig = env
                .methods
                .get(&tn)
                .and_then(|m| m.get(method.name.as_str()))
                .cloned()
                .ok_or_else(|| SmtTranslateError::UnsupportedExpr {
                    description: format!("unknown method {}.{}()", tn, method.name.as_str()),
                })?;
            if sig.arg_sorts.len() != args.len() {
                return Err(SmtTranslateError::UnsupportedExpr {
                    description: format!(
                        "method {}.{}() arity mismatch: declared {}, called with {}",
                        tn,
                        method.name.as_str(),
                        sig.arg_sorts.len(),
                        args.len()
                    ),
                });
            }
            let recv = expr_to_smtlib_env(receiver, env, aux)?;
            let tsort = crate::solver_symbols::opaque_sort(&tn);
            note_sort(aux, &tsort);
            note_sort(aux, &sig.ret_sort);
            for s in &sig.arg_sorts {
                note_sort(aux, s);
            }
            let m = crate::solver_symbols::method(&tn, method.name.as_str());
            let mut decl_args = vec![tsort];
            decl_args.extend(sig.arg_sorts.iter().cloned());
            note_decl(
                aux,
                format!(
                    "(declare-fun {} ({}) {})",
                    m,
                    decl_args.join(" "),
                    sig.ret_sort
                ),
            );
            let mut parts = vec![m, recv];
            for a in args.iter() {
                parts.push(expr_to_smtlib_env(a, env, aux)?);
            }
            Ok(format!("({})", parts.join(" ")))
        }

        // NAME the form. This used to answer
        // `format!("{:?}", std::mem::discriminant(&expr.kind))`, which
        // prints `Discriminant(13)` — a number that identifies the
        // variant to nobody, changes whenever the enum is reordered,
        // and cannot be grepped for. Measured cost: a reflected body
        // declined with `Discriminant(13)` and the only way to learn
        // which construct it meant was to bisect the source by hand.
        //
        // `{:?}` on the kind leads with the variant's NAME, so a
        // truncated debug rendering says "Cast { … " or "TupleIndex {
        // … " and the reader is done. Truncated because the tail is the
        // entire subtree, and a decline reason that is thirty kilobytes
        // long is unreadable in a different way.
        _ => {
            let rendered = format!("{:?}", expr.kind);
            let name: String = rendered
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .next()
                .unwrap_or("")
                .to_string();
            Err(SmtTranslateError::UnsupportedExpr {
                description: format!(
                    "no SMT-LIB rule for `{}`: {}",
                    name,
                    rendered.chars().take(120).collect::<String>()
                ),
            })
        }
    }
}

fn literal_to_smtlib(lit: &verum_ast::literal::Literal) -> SmtResult {
    match &lit.kind {
        LiteralKind::Int(n) => {
            // Match the goal-side translator before formatting the axiom.
            // The high half of an explicit U128 is stored in signed bits.
            let (upper, value) = crate::translate::integer_order_key(n);
            if upper {
                Ok(u128::from_be_bytes(value.to_be_bytes()).to_string())
            } else if value < 0 && matches!(&n.suffix, Some(verum_ast::literal::IntSuffix::I128)) {
                // A signed leaf is an application of unary minus in SMT-LIB.
                // The registry would reject "-1" as an undeclared name.
                // Do not promote ambiguous legacy leaves to usable axioms.
                Ok(format!("(- {})", value.unsigned_abs()))
            } else {
                Ok(value.to_string())
            }
        }
        LiteralKind::Bool(b) => Ok(if *b { "true" } else { "false" }.to_string()),
        LiteralKind::Float(f) => Ok(format!("{}", f.value)),
        _ => Err(SmtTranslateError::UnsupportedExpr {
            description: "non-numeric/bool literal".to_string(),
        }),
    }
}

fn binop_to_smtlib(op: BinOp) -> Result<&'static str, SmtTranslateError> {
    match op {
        BinOp::Add => Ok("+"),
        BinOp::Sub => Ok("-"),
        BinOp::Mul => Ok("*"),
        BinOp::Div => Ok("div"),
        BinOp::Rem => Ok("mod"),
        BinOp::Eq => Ok("="),
        BinOp::Ne => Ok("="), // handled specially above
        BinOp::Lt => Ok("<"),
        BinOp::Le => Ok("<="),
        BinOp::Gt => Ok(">"),
        BinOp::Ge => Ok(">="),
        BinOp::And => Ok("and"),
        BinOp::Or => Ok("or"),
        BinOp::Imply => Ok("=>"),
        _ => Err(SmtTranslateError::UnsupportedOp {
            op: format!("{:?}", op),
        }),
    }
}

/// Infer the SMT-LIB sort name from a Verum AST type.
///
/// Mirrors `translate.rs::create_var` family-by-family — the two
/// translators MUST spell the same sort for the same type, or a
/// reflected `(declare-fun P (S) Bool)` and the goal-side application
/// of `P` to a variable of that type name conflicting symbols and Z3
/// treats them as distinct uninterpreted functions. The old body
/// substituted `Int` for anything it did not know — the exact sibling
/// defect the `create_var` opaque arm names in its comment: over a
/// list-shaped `Int`, `xs.len() > 0` becomes arithmetic that means
/// nothing and the solver can then "prove" it. A named type the
/// translator does not model is opaque UNDER ITS OWN NAME
/// (`Verum!<Name>`, byte-identical to `create_var`), never a scalar.
pub fn type_to_sort(ty: &verum_ast::ty::Type) -> String {
    type_to_sort_and_name(ty).0
}

/// [`type_to_sort`] plus the NAMED-type identity when the sort is an
/// opaque `Verum!<Name>` — the name is what member translation keys
/// record-field and protocol-method lookups by.
pub fn type_to_sort_and_name(ty: &verum_ast::ty::Type) -> (String, Option<String>) {
    use verum_ast::ty::TypeKind;
    match &ty.kind {
        TypeKind::Int => ("Int".to_string(), None),
        TypeKind::Bool => ("Bool".to_string(), None),
        TypeKind::Float => ("Real".to_string(), None),
        TypeKind::Text => ("String".to_string(), None),
        // Refinement and reference wrappers translate as their base:
        // a `&T` parameter carries T's facts, and `Int{ it > 0 }` is
        // an Int with an assumption, not a new sort.
        TypeKind::Refined { base, .. } => type_to_sort_and_name(base),
        // A generic INSTANTIATION is named by what it instantiates.
        // `Hash<32>` is a `Generic { base: Path(Hash), args }` and had
        // no arm, so it fell to the catch-all and lost its name — and a
        // value with no type name has no resolvable members, which is
        // where `a.0.bytes` stopped even once `a.0` had a position to
        // read.
        //
        // `Hash<32>` and `Hash<64>` therefore share `Verum!Hash`, which
        // is what `opaque_sort` already assumes — two values of one
        // type share a sort — and is right for member resolution: both
        // have a `bytes`, and nothing here reasons about the width,
        // which lives in the field's own type (T0965).
        TypeKind::Generic { base, .. } => type_to_sort_and_name(base),
        // ALL THREE reference tiers, not one. `&T`, `&checked T` and
        // `&unsafe T` are three AST variants of one idea — a value of
        // T reached through a reference — and only `Reference` was
        // listed here, so a `&checked` parameter fell to the catch-all
        // and lost its referent's NAME. Everything downstream then
        // stopped: a field access on it could not be resolved
        // ("field access on a value whose named type is unknown to
        // reflection"), so the body did not render, so the definition
        // never reached the goal that needed it.
        //
        // Measured on the showcase, which writes `&checked`
        // everywhere: `p.bytes[0] == p.bytes[0]` on a `&checked`
        // record declined, while the same on a plain `&` did not. The
        // tier is a performance choice about how the reference is
        // CHECKED at runtime; it says nothing about what the value IS,
        // and a translator that treats it as a different type is
        // reading the wrong thing (T0965).
        TypeKind::Reference { inner, .. }
        | TypeKind::CheckedReference { inner, .. }
        | TypeKind::UnsafeReference { inner, .. } => type_to_sort_and_name(inner),
        TypeKind::Path(path) => {
            let Some(ident) = path.as_ident() else {
                return ("Verum!Path".to_string(), None);
            };
            let tn = ident.as_str();
            if verum_common::well_known_types::type_names::is_integer_type(tn) {
                return ("Int".to_string(), None);
            }
            if verum_common::well_known_types::type_names::is_float_type(tn) {
                return ("Real".to_string(), None);
            }
            match tn {
                "Bool" | "bool" => ("Bool".to_string(), None),
                "Text" | "String" | "str" => ("String".to_string(), None),
                other => (
                    crate::solver_symbols::opaque_sort(other),
                    Some(other.to_string()),
                ),
            }
        }
        // Everything else is opaque under its SHAPE tag — the same
        // authority (`translate::type_kind_tag`) the Z3-AST side's
        // catch-all consults, so both spell the same sort.
        other => (
            crate::solver_symbols::opaque_sort(crate::translate::type_kind_tag(other)),
            None,
        ),
    }
}

/// Translate a path to its SMT-LIB symbol. A single `Name` segment is the
/// bare identifier (`xs`); a 2+-segment variant path `K.A` becomes the
/// canonical `path_K.A` constant — byte-identical to the Z3-AST translator
/// (`translate.rs::translate_expr`, `format!("path_{}", segs.join("."))`) and
/// to `variant_disjointness_axioms`, so a reflected body and the goal it feeds
/// name the *same* Int solver constant. (Dots are legal SMT-LIB symbol chars.)
fn path_to_smtlib(path: &verum_ast::ty::Path) -> SmtResult {
    let mut names: Vec<&str> = Vec::new();
    for seg in path.segments.iter() {
        match seg {
            verum_ast::ty::PathSegment::Name(ident) => names.push(ident.name.as_str()),
            _ => {
                return Err(SmtTranslateError::UnsupportedExpr {
                    description: "non-name path segment".to_string(),
                })
            }
        }
    }
    match names.len() {
        0 => Err(SmtTranslateError::UnsupportedExpr {
            description: "empty path".to_string(),
        }),
        // A marker planted by `substitute_ident_with_symbol`: the name
        // IS an SMT-LIB term already. Nothing a Verum source can spell
        // reaches this arm — the prefix contains a NUL.
        1 if names[0].starts_with(RAW_SMT_PREFIX) => {
            Ok(names[0][RAW_SMT_PREFIX.len()..].to_string())
        }
        1 => Ok(names[0].to_string()),
        _ => Ok(format!("path_{}", names.join("."))),
    }
}

/// Extract parameter names from a function's parameter list.
/// Returns `(name, sort)` pairs suitable for `ReflectedFunction`.
/// The sort a reflected function returns.
///
/// The RETURN type gets the same rule as the parameters: `T` in
/// `fn ident<T>(x: T) -> T` is the caller's type, not an opaque one
/// this module declares. Fixing only the parameter side left
/// `theorem t(n: Int): ident(n) == n` failing, because the definition
/// still returned `Verum!T` where the goal wanted Int — half a
/// signature agreeing is still two functions (T0980).
pub fn return_sort_of(func: &verum_ast::FunctionDecl) -> String {
    let own_type_params: std::collections::HashSet<&str> = func
        .generics
        .iter()
        .filter_map(|g| match &g.kind {
            verum_ast::ty::GenericParamKind::Type { name, .. } => Some(name.name.as_str()),
            _ => None,
        })
        .collect();
    func.return_type
        .as_ref()
        .map(|t| {
            if is_own_type_parameter(t, &own_type_params) {
                "Int".to_string()
            } else {
                type_to_sort(t)
            }
        })
        .unwrap_or_else(|| "Int".to_string())
}

pub fn extract_params(func: &verum_ast::FunctionDecl) -> Vec<(String, String)> {
    // The function's OWN type parameters. A parameter typed `T` where
    // `T` is one of them is not a value of some opaque type the module
    // declares — it is a HOLE the caller fills, and the sort it gets
    // must be the sort the CALL SITE gets, or the definition axiom
    // describes a different function than the goal mentions.
    //
    // Measured (T0980), `VERUM_DUMP_SMT_DIR` on
    // `fn always_true<T>(_x: T) -> Bool { true }` +
    // `theorem t: always_true(42) == true`:
    //
    //     (declare-fun always_true (Verum!T) Bool)   <- the definition
    //     (declare-fun always_true (Int) Bool)       <- the goal's call
    //     (assert (forall ((_x Verum!T)) (= (always_true _x) true)))
    //     (assert (not (= (always_true 42) true)))
    //
    // Two declarations of one name: Z3 reads them as two functions, and
    // the axiom never touches the goal. Drop the `<T>` and the same
    // theorem discharges in 10ms. The goal side already spells such a
    // parameter with the ordinary default (`declared_sort_of` in
    // `verify_cmd`), so agreeing with it is what makes the axiom reach
    // the goal — the divergence was between two renderers of one
    // signature, not a missing capability.
    let type_params: std::collections::HashSet<&str> = func
        .generics
        .iter()
        .filter_map(|g| match &g.kind {
            verum_ast::ty::GenericParamKind::Type { name, .. } => Some(name.name.as_str()),
            _ => None,
        })
        .collect();
    let mut out = Vec::new();
    for p in func.params.iter() {
        if let verum_ast::decl::FunctionParamKind::Regular { pattern, ty, .. } = &p.kind {
            let name = match &pattern.kind {
                verum_ast::pattern::PatternKind::Ident { name, .. } => {
                    name.name.as_str().to_string()
                }
                _ => continue,
            };
            let sort = if is_own_type_parameter(ty, &type_params) {
                "Int".to_string()
            } else {
                type_to_sort(ty)
            };
            out.push((name, sort));
        }
    }
    out
}

/// Whether `ty` is a bare reference to one of the enclosing function's
/// own type parameters — `T` in `fn f<T>(x: T)`, through any number of
/// reference tiers.
fn is_own_type_parameter(
    ty: &verum_ast::ty::Type,
    type_params: &std::collections::HashSet<&str>,
) -> bool {
    use verum_ast::ty::TypeKind;
    match &ty.kind {
        TypeKind::Reference { inner, .. }
        | TypeKind::CheckedReference { inner, .. }
        | TypeKind::UnsafeReference { inner, .. } => is_own_type_parameter(inner, type_params),
        TypeKind::Path(path) => path
            .as_ident()
            .map(|id| type_params.contains(id.as_str()))
            .unwrap_or(false),
        _ => false,
    }
}

/// Try to translate a function declaration into a `ReflectedFunction`.
/// Returns `None` if the function can't be reflected (impure,
/// non-total, or body can't be translated to SMT-LIB).
///
/// Context-free wrapper over [`try_reflect_function_with_env`]:
/// member expressions in the body (field access, method calls) are
/// refused without an env.
/// Fold a straight-line body into ONE expression.
///
/// Two statement shapes are carried, and both are shapes people
/// actually write when a predicate stops fitting on a line:
///
///   * a `let` binding — `let m = n; m == n` becomes `n == n`;
///   * an EARLY-RETURN GUARD — `if c { return e; } tail` becomes
///     `if c { e } else { tail }`, which the translator already renders
///     as an `ite`.
///
/// The guard shape is what a comparison chain looks like:
///
/// ```text
/// if a.major != b.major { return a.major < b.major; }
/// if a.minor != b.minor { return a.minor < b.minor; }
/// a.patch < b.patch
/// ```
///
/// Returns `None` — declining the whole reflection — for anything else:
/// a statement that is neither, a destructuring or otherwise
/// non-identifier pattern, a `let` with no initialiser, an `if` with an
/// `else` or with anything but a single `return` inside, or a chain
/// long enough that substitution would blow the term up.
///
/// Declining is the point. A PARTIAL fold would hand the solver a body
/// that is not the function's, and a proof about the wrong body is
/// worse than no proof.
///
/// ORDER is load-bearing. A guard is substituted with the bindings seen
/// BEFORE it and not with any that follow, because a `let` after a
/// guard is only reached when that guard did not fire — which is
/// exactly the else-branch the guard becomes.
/// The single expression a straight-line block computes, or `None` when
/// the block does something this substitution model does not represent.
///
/// Public because two places need the SAME answer to "what does this body
/// compute": reflection, which unfolds a call at another site, and the
/// verifier's own result binding, which ties `result` to the body. They
/// used to answer separately — reflection by folding, the result binding
/// by asserting each `let` into the solver and ignoring assignments — and
/// the second one then argued against its own postcondition with the
/// function's initial values.
pub fn fold_block_to_expr(
    stmts: &[verum_ast::stmt::Stmt],
    tail: &Expr,
) -> Option<Expr> {
    fold_let_bindings(stmts, tail)
}

fn fold_let_bindings(
    stmts: &[verum_ast::stmt::Stmt],
    tail: &Expr,
) -> Option<Expr> {
    // Bounded by COST, not by line count. Each substitution can
    // duplicate its bound expression once per use, so a long chain
    // multiplies; and an unrolled loop spends the same budget many
    // times over from three lines of source. Counting statements
    // PROCESSED rather than statements written is what lets a 32-round
    // loop through while still refusing a body that doubles its term
    // on every step.
    //
    // 256 covers both hash widths the showcase uses — 32 rounds of two
    // statements, and 64 of the same — with room over.
    let mut budget: usize = 256;
    // The SECOND budget, in the unit that actually grows (T1081).  The
    // default is picked from measurement, not taste: see
    // `expr_size_capped`.  `VERUM_FOLD_TERM_BUDGET` overrides it so the
    // ceiling can be measured against a corpus rather than argued about.
    let mut size_budget: usize = std::env::var("VERUM_FOLD_TERM_BUDGET")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(200_000);

    let mut bindings: Vec<(String, Expr)> = Vec::with_capacity(stmts.len());
    let mut guards: Vec<(Expr, Expr)> = Vec::new();
    fold_stmts(
        stmts,
        &mut bindings,
        &mut guards,
        &mut budget,
        &mut size_budget,
    )?;

    let mut folded = apply_bindings(tail, &bindings);
    // Innermost guard last: the FIRST guard written is the outermost
    // test, so wrapping runs in reverse.
    for (cond, value) in guards.iter().rev() {
        folded = Expr::new(
            ExprKind::If {
                condition: verum_common::Heap::new(verum_ast::expr::IfCondition {
                    conditions: std::iter::once(verum_ast::expr::ConditionKind::Expr(
                        cond.clone(),
                    ))
                    .collect(),
                    span: cond.span,
                }),
                then_branch: verum_ast::expr::Block::new(
                    verum_common::List::new(),
                    verum_common::Maybe::Some(verum_common::Heap::new(value.clone())),
                    value.span,
                ),
                else_branch: verum_common::Maybe::Some(verum_common::Heap::new(folded)),
            },
            cond.span,
        );
    }
    Some(folded)
}

/// Node count of an expression, abandoned once it passes `cap`.
///
/// TERM SIZE IS THE QUANTITY THAT BLOWS UP (T1081).  `fold_let_bindings`
/// already had a budget, denominated in STATEMENTS PROCESSED, whose own
/// comment claimed it refuses "a body that doubles its term on every
/// step".  It cannot: twenty statements are twenty against a budget of
/// 256 whether the term they build has forty nodes or a million.
/// Measured — a chain of `let a_i = a_{i-1} + a_{i-1}`:
///
/// ```text
/// bindings   peak RSS      wall
///   8          534 MB      0.32 s
///  12          534 MB      0.34 s
///  16          855 MB      0.48 s
///  20         6028 MB      6.30 s
/// ```
///
/// Doubling per binding, exactly as the substitution predicts, and
/// `core/database/sqlite/native/builtins/math_fns.vr` — 343 lines —
/// reached the 24 GB ceiling and was never checked at all.  A guard has
/// to be denominated in the unit that grows.
fn expr_size_capped(e: &Expr, cap: usize) -> usize {
    struct Counter {
        n: usize,
        cap: usize,
    }
    impl verum_ast::visitor::Visitor for Counter {
        fn visit_expr(&mut self, expr: &Expr) {
            if self.n > self.cap {
                return;
            }
            self.n += 1;
            verum_ast::visitor::walk_expr(self, expr);
        }
    }
    use verum_ast::visitor::Visitor as _;
    let mut c = Counter { n: 0, cap };
    c.visit_expr(e);
    c.n
}

/// Charge a folded initialiser's size to the shared term budget.
///
/// Returns `None` — "this function cannot be reflected" — when the
/// budget is spent.  Declining to reflect is the safe outcome: the
/// verifier proves less, never something false.
fn charge_term_size(e: &Expr, size_budget: &mut usize) -> Option<()> {
    let n = expr_size_capped(e, *size_budget);
    if n > *size_budget {
        if std::env::var("VERUM_TRACE_FOLDSIZE").is_ok() {
            eprintln!("[foldsize] REFUSED: one binding is >{} nodes", *size_budget);
        }
        return None;
    }
    *size_budget -= n;
    Some(())
}

/// Substitute every binding seen so far into `e`.
fn apply_bindings(e: &Expr, bs: &[(String, Expr)]) -> Expr {
    let mut out = e.clone();
    for (bound, replacement) in bs {
        out = substitute_ident_with_expr(&out, bound, replacement);
    }
    out
}

/// Run one statement list through the fold, threading the bindings, the
/// early-return guards and the cost budget.
///
/// Separate from [`fold_let_bindings`] so a loop body can be run through
/// it AGAIN — unrolling is just the same statements folded once per
/// round, which is the whole reason this is a function.
fn fold_stmts(
    stmts: &[verum_ast::stmt::Stmt],
    bindings: &mut Vec<(String, Expr)>,
    guards: &mut Vec<(Expr, Expr)>,
    budget: &mut usize,
    size_budget: &mut usize,
) -> Option<()> {
    use verum_ast::stmt::StmtKind;
    let apply = |e: &Expr, bs: &[(String, Expr)]| -> Expr { apply_bindings(e, bs) };

    for stmt in stmts {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        match &stmt.kind {
            StmtKind::Let { pattern, value, .. } => {
                let verum_ast::pattern::PatternKind::Ident { name, .. } = &pattern.kind else {
                    return None;
                };
                let verum_common::Maybe::Some(init) = value else {
                    return None;
                };
                // Substitute the bindings already seen INTO this
                // initialiser, so `let a = n; let b = a + 1; b` folds to
                // `n + 1` rather than leaving a dangling `a`.
                let init = apply(init, &bindings);
                charge_term_size(&init, size_budget)?;
                bindings.push((name.name.as_str().to_string(), init));
            }
            StmtKind::Expr { expr, .. } => {
                // An assignment to a local is a REBINDING, and folding it as
                // one is what lets an imperative body be reflected at all.
                //
                // `let mut acc = 0; acc = acc + 1; acc` means the same thing
                // as `let acc0 = 0; let acc1 = acc0 + 1; acc1`, and the fold
                // already knows how to inline the second form. Resolving the
                // right-hand side against the CURRENT bindings before
                // replacing the old one is what makes that equivalence hold:
                // the stored value closes over the state the assignment saw,
                // so a later `acc` reads the new value and the one inside
                // `acc + 1` still reads the old.
                //
                // Without this the whole function was declined — "body has a
                // statement that is neither a `let` nor an early return" —
                // and a declined body reflects as nothing, so its
                // postcondition had nothing to be proved against. Measured:
                // `{ let mut acc = 0; acc = 1; acc }` with
                // `ensures result == 1` did not verify, while the same
                // function written with an immutable binding did. Every
                // undischarged loop obligation in the registry showcase is
                // downstream of this, the loops being a symptom.
                if let ExprKind::Binary { op, left, right } = &expr.kind
                    && op.is_assignment()
                    && let ExprKind::Path(path) = &left.kind
                    && let Some(ident) = path.as_ident()
                {
                    let name = ident.name.as_str().to_string();
                    // Only a variable this fold introduced. A write to
                    // anything else — a field, an index, a captured
                    // binding — is a state change the substitution model
                    // does not represent, and guessing is how a reflection
                    // starts describing a different function.
                    if !bindings.iter().any(|(b, _)| b == &name) {
                        return None;
                    }
                    // Compound forms carry the read implicitly: `acc += e`
                    // is `acc = acc + e`. Only the plain form is folded
                    // here; the rest decline rather than be approximated.
                    let value_expr = match op {
                        verum_ast::expr::BinOp::Assign => right.as_ref().clone(),
                        _ => return None,
                    };
                    let resolved = apply(&value_expr, &bindings);
                    // The REBINDING site grows too, and it is the one an
                    // unrolled loop drives: `acc = acc + f(i)` stores acc's
                    // full expansion once per round, so a 64-round loop
                    // written in three lines pays O(rounds^2) nodes.  The
                    // statement budget cannot see that either (T1081).
                    charge_term_size(&resolved, size_budget)?;
                    for b in bindings.iter_mut() {
                        if b.0 == name {
                            b.1 = resolved.clone();
                        }
                    }
                    continue;
                }
                // A `while` whose trip count is decided by the values
                // the fold already holds is UNROLLED: the loop body is
                // the same statements, folded once per round.
                //
                // The condition is evaluated by constant folding
                // against the current bindings, not by matching the
                // loop's SHAPE. A shape rule ("find `i < K` and a `+1`
                // step") sees `while i < 4` and misses `while i > 0`
                // with `i = i - 2` and `while i != 32`; constant
                // folding covers all of them with one rule, and stops
                // by itself the moment the condition stops being
                // constant.
                //
                // Everything a loop body does is already foldable —
                // assignment (T0954), the bitwise operators (T0956),
                // reading an element (T0962) — which is what makes
                // this the last layer rather than the first. The
                // earlier attempt unrolled at the
                // weakest-precondition level instead and measured
                // completely inert: a function's postcondition is
                // discharged by binding `result` to the FOLDED body,
                // so the fold is where a loop has to disappear.
                if let ExprKind::While {
                    condition, body, ..
                } = &expr.kind
                {
                    loop {
                        if *budget == 0 {
                            return None;
                        }
                        match const_eval_bool(&apply(condition, bindings)) {
                            Some(true) => {
                                *budget -= 1;
                                fold_stmts(
                                    &body.stmts,
                                    bindings,
                                    guards,
                                    budget,
                                    size_budget,
                                )?;
                            }
                            Some(false) => break,
                            // Not a constant trip count. Declining is
                            // the honest answer: a loop the fold cannot
                            // finish is a loop whose result it does not
                            // know, and guessing one is how a
                            // reflection starts describing a different
                            // function.
                            None => return None,
                        }
                    }
                    continue;
                }
                let (cond, value) = early_return_guard(expr)?;
                guards.push((apply(&cond, bindings), apply(&value, bindings)));
            }
            _ => return None,
        }
    }
    Some(())
}

/// The same ordered key as the SMT translator uses. Compare literal
/// magnitudes over the whole domain. Arithmetic is limited to checked
/// signed values, so an upper U128 cannot become a negative operand.
///
/// Deliberately total on failure: every arm that is not certain answers
/// `None`, so an unrolling driven by this stops rather than proceeding
/// on a guess.
fn const_eval_int(e: &Expr) -> Option<(bool, i128)> {
    use verum_ast::expr::BinOp;
    use verum_ast::literal::LiteralKind;
    let signed = |(upper, value): (bool, i128)| (!upper).then_some(value);
    match &e.kind {
        ExprKind::Literal(lit) => match &lit.kind {
            // In source, a leading minus is a unary expression. A legacy
            // untagged negative leaf cannot justify selecting a loop path.
            LiteralKind::Int(i) if i.value < 0 && i.suffix.is_none() => None,
            LiteralKind::Int(i) => Some(crate::translate::integer_order_key(i)),
            _ => None,
        },
        ExprKind::Paren(inner) => const_eval_int(inner),
        ExprKind::Unary {
            op: verum_ast::UnOp::Neg,
            expr: inner,
        } => signed(const_eval_int(inner)?)?
            .checked_neg()
            .map(|v| (false, v)),
        ExprKind::Binary { op, left, right } => {
            let l = signed(const_eval_int(left)?)?;
            let r = signed(const_eval_int(right)?)?;
            // The symbolic bitwise result is sign-extended from BV64.
            // Low bits commute with &, | and ^. The complete result
            // agrees iff the i128 result fits signed i64.
            let bitwise = |result: i128| i64::try_from(result).ok().map(i128::from);
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                // Source division truncates towards zero. SMT-LIB requires
                // a nonnegative remainder. Fold only on their common domain.
                BinOp::Div if l >= 0 || l.checked_rem(r)? == 0 => l.checked_div(r),
                BinOp::Rem => l.checked_rem(r).filter(|rem| *rem >= 0),
                BinOp::BitAnd => bitwise(l & r),
                BinOp::BitOr => bitwise(l | r),
                BinOp::BitXor => bitwise(l ^ r),
                _ => None,
            }
            .map(|v| (false, v))
        }
        _ => None,
    }
}

/// The truth of an expression when it is CONSTANT, and nothing
/// otherwise. Comparisons over [`const_eval_int`], plus the
/// propositional connectives so a compound loop condition folds too.
fn const_eval_bool(e: &Expr) -> Option<bool> {
    use verum_ast::expr::BinOp;
    use verum_ast::literal::LiteralKind;
    match &e.kind {
        ExprKind::Literal(lit) => match &lit.kind {
            LiteralKind::Bool(b) => Some(*b),
            _ => None,
        },
        ExprKind::Paren(inner) => const_eval_bool(inner),
        ExprKind::Unary {
            op: verum_ast::UnOp::Not,
            expr: inner,
        } => const_eval_bool(inner).map(|v| !v),
        ExprKind::Binary { op, left, right } => {
            if let (Some(l), Some(r)) = (const_eval_int(left), const_eval_int(right)) {
                return match op {
                    BinOp::Lt => Some(l < r),
                    BinOp::Le => Some(l <= r),
                    BinOp::Gt => Some(l > r),
                    BinOp::Ge => Some(l >= r),
                    BinOp::Eq => Some(l == r),
                    BinOp::Ne => Some(l != r),
                    _ => None,
                };
            }
            match op {
                BinOp::And => match (const_eval_bool(left), const_eval_bool(right)) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                },
                BinOp::Or => match (const_eval_bool(left), const_eval_bool(right)) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                },
                BinOp::Eq => {
                    let l = const_eval_bool(left)?;
                    let r = const_eval_bool(right)?;
                    Some(l == r)
                }
                BinOp::Ne => {
                    let l = const_eval_bool(left)?;
                    let r = const_eval_bool(right)?;
                    Some(l != r)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// `if c { return e; }` — with no `else` and nothing else in the block
/// — as the pair `(c, e)`. `None` for any other expression.
///
/// Deliberately narrow. An `if` with an `else` is already an
/// expression the translator handles, and an `if` whose block does more
/// than return one value is not a guard: treating it as one would drop
/// whatever else it does.
fn early_return_guard(expr: &Expr) -> Option<(Expr, Expr)> {
    use verum_ast::stmt::StmtKind;
    let ExprKind::If {
        condition,
        then_branch,
        else_branch,
    } = &expr.kind
    else {
        return None;
    };
    if matches!(else_branch, verum_common::Maybe::Some(_)) {
        return None;
    }
    if condition.conditions.len() != 1 {
        return None;
    }
    let Some(verum_ast::expr::ConditionKind::Expr(cond)) = condition.conditions.first() else {
        return None;
    };

    // The returned value: either the block's tail, or its single
    // statement — both spellings of the same one-line block.
    let returned = match (&then_branch.expr, then_branch.stmts.len()) {
        (verum_common::Maybe::Some(tail), 0) => (**tail).clone(),
        (verum_common::Maybe::None, 1) => match &then_branch.stmts[0].kind {
            StmtKind::Expr { expr, .. } => expr.clone(),
            _ => return None,
        },
        _ => return None,
    };
    let ExprKind::Return(verum_common::Maybe::Some(value)) = &returned.kind else {
        return None;
    };
    Some((cond.clone(), (**value).clone()))
}

/// Replace every bare-path reference to `name` with `replacement`.
///
/// Structural and total: an expression kind this does not know is
/// returned unchanged, which is safe because an unsubstituted binding
/// then shows up as a free variable and the reflection's own
/// translation declines it — a miss becomes "not proved", never
/// "proved about something else".
/// Replace every free occurrence of `name` with `replacement`.
///
/// `pub` because a refinement carried by a record FIELD has to become a
/// hypothesis about `param.field`, not about a bare identifier, and the
/// only other substitution walker in the tree replaces an ident with an
/// ident (T0994). One walk with two callers beats a second walk.
pub fn substitute_ident_with_expr(expr: &Expr, name: &str, replacement: &Expr) -> Expr {
    let sub = |e: &Expr| substitute_ident_with_expr(e, name, replacement);
    let kind = match &expr.kind {
        ExprKind::Path(path) => {
            if path.segments.len() == 1 {
                match &path.segments[0] {
                    verum_ast::ty::PathSegment::Name(ident)
                        if ident.name.as_str() == name =>
                    {
                        return replacement.clone();
                    }
                    // A refinement's binder is often written `self`, and
                    // the parser keeps that as its own segment kind
                    // rather than a name — so a walker that matches only
                    // `Name` silently substitutes nothing.
                    verum_ast::ty::PathSegment::SelfValue if name == "self" => {
                        return replacement.clone();
                    }
                    _ => {}
                }
            }
            return expr.clone();
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: verum_common::Heap::new(sub(left)),
            right: verum_common::Heap::new(sub(right)),
        },
        ExprKind::Unary { op, expr: inner } => ExprKind::Unary {
            op: *op,
            expr: verum_common::Heap::new(sub(inner)),
        },
        ExprKind::Paren(inner) => ExprKind::Paren(verum_common::Heap::new(sub(inner))),
        ExprKind::Field { expr: base, field } => ExprKind::Field {
            expr: verum_common::Heap::new(sub(base)),
            field: field.clone(),
        },
        ExprKind::Call { func, args, type_args } => ExprKind::Call {
            func: verum_common::Heap::new(sub(func)),
            args: args.iter().map(&sub).collect(),
            type_args: type_args.clone(),
        },
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => ExprKind::MethodCall {
            receiver: verum_common::Heap::new(sub(receiver)),
            method: method.clone(),
            args: args.iter().map(&sub).collect(),
            type_args: type_args.clone(),
        },
        // Binder-free `if` (no `if let` conditions, and only descending into
        // statement-free branch blocks) cannot introduce or capture `name`.
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } if condition
            .conditions
            .iter()
            .all(|c| matches!(c, verum_ast::expr::ConditionKind::Expr(_))) =>
        {
            let new_conds = condition
                .conditions
                .iter()
                .map(|c| match c {
                    verum_ast::expr::ConditionKind::Expr(ce) => {
                        verum_ast::expr::ConditionKind::Expr(sub(ce))
                    }
                    other => other.clone(),
                })
                .collect();
            let mut new_cond = (**condition).clone();
            new_cond.conditions = new_conds;
            let mut new_then = then_branch.clone();
            if new_then.stmts.is_empty()
                && let verum_common::Maybe::Some(ref te) = new_then.expr
            {
                new_then.expr = verum_common::Maybe::Some(verum_common::Heap::new(sub(te)));
            }
            let new_else = else_branch
                .as_ref()
                .map(|eb| verum_common::Heap::new(sub(eb)));
            ExprKind::If {
                condition: verum_common::Heap::new(new_cond),
                then_branch: new_then,
                else_branch: new_else,
            }
        }
        // Statement-free block `{ expr }` introduces no bindings.
        ExprKind::Block(blk) if blk.stmts.is_empty() => {
            let mut new_blk = blk.clone();
            if let verum_common::Maybe::Some(ref te) = new_blk.expr {
                new_blk.expr = verum_common::Maybe::Some(verum_common::Heap::new(sub(te)));
            }
            ExprKind::Block(new_blk)
        }
        // Everything else is STRUCTURAL: rebuild the node with each
        // child substituted.
        //
        // This arm was `return expr.clone()`, which made substitution
        // stop dead at every variant not listed above — seven of the
        // seventy-three. An index, a positional access, a cast, an `if`
        // all blocked it, so a name survived inside `xs[i]`, and the
        // closure gate then dropped the whole entry for referencing a
        // symbol that is "neither a parameter nor another reflected
        // function". Measured: `equal_narrow`, whose loop the fold had
        // just unrolled, was skipped because the counter `i` was still
        // standing inside the array index that the unrolling was
        // supposed to have replaced.
        //
        // The identical defect was found and fixed in
        // `verum_types::refinement::substitute_in_expr`, and the
        // remedy is the same: walk the children through the authority
        // in `verum_ast` that already covers all 73 variants, so a
        // variant added later cannot quietly reintroduce the gap.
        //
        // A BINDER is refused rather than walked, for the reason that
        // arm spells out: descending blindly into a node that rebinds
        // the name captures it. This substitution has no scope rules of
        // its own, so refusing is the sound half (T0958, T0965).
        _ => {
            if verum_ast::visit_mut::introduces_bindings(&expr.kind) {
                return expr.clone();
            }
            let mut rebuilt = expr.clone();
            verum_ast::visit_mut::each_child_expr_mut(&mut rebuilt, &mut |child| {
                *child = substitute_ident_with_expr(child, name, replacement);
            });
            return rebuilt;
        }
    };
    let mut out = expr.clone();
    out.kind = kind;
    out
}

pub fn try_reflect_function(
    func: &verum_ast::FunctionDecl,
) -> Option<crate::refinement_reflection::ReflectedFunction> {
    try_reflect_function_with_env(func, &ReflectionTypeEnv::default())
}

/// [`try_reflect_function`] with module type facts: bodies over
/// record fields (`w.field`) and protocol/impl methods
/// (`p.cond_F_S().has_phi_X()`) reflect as applications of
/// uninterpreted projection symbols, whose `declare-sort` /
/// `declare-fun` lines travel with the entry as `aux_decls`.
pub fn try_reflect_function_with_env(
    func: &verum_ast::FunctionDecl,
    module_env: &ReflectionTypeEnv,
) -> Option<crate::refinement_reflection::ReflectedFunction> {
    // Gate: must have parameters (nullary functions are constants,
    // not interesting for reflection).
    let decline = |reason: &str| -> Option<crate::refinement_reflection::ReflectedFunction> {
        // Every decline says WHY, on the tracing channel.
        //
        // This used to answer a bare `None`, so the only way to learn
        // why a predicate was refused — and every claim about it
        // therefore unprovable — was to guess and re-measure. The
        // reason was computed and then thrown away.
        //
        // A note this comment used to get WRONG: a declined function
        // did NOT become "an uninterpreted symbol". It became an
        // UNDECLARED one, which is a different and worse thing — a
        // goal naming it fails on well-formedness, not on its merits.
        // Making that sentence true for the translatability class is
        // what `opaque` below does; this path remains the one where
        // nothing at all can be said (T0905).
        tracing::debug!(
            "reflection declined `{}`: {}",
            func.name.name.as_str(),
            reason
        );
        None
    };

    if func.params.is_empty() {
        return decline("nullary — a constant, not a definition to unfold");
    }

    // Gate: must not have context requirements (impure).
    if !func.contexts.is_empty() {
        return decline("declares contexts, so its result may depend on injected state");
    }

    // Gate: polymorphic functions whose return type is an unresolved bare type
    // parameter (e.g. `absurd<A>(v: Void) -> A { v }`) cannot be given a single
    // monomorphic SMT-LIB return sort without producing sort-mismatch axioms
    // (`Verum!Void` vs `Int`). Decline cleanly before signature emission.
    if !func.generics.is_empty() {
        let type_param_names: std::collections::HashSet<&str> = func
            .generics
            .iter()
            .filter_map(|gp| match &gp.kind {
                verum_ast::ty::GenericParamKind::Type { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        if let verum_common::Maybe::Some(ret_ty) = &func.return_type
            && let verum_ast::ty::TypeKind::Path(p) = &ret_ty.kind
            && let Some(id) = p.as_ident()
            && type_param_names.contains(id.as_str())
        {
            return decline("polymorphic bare type-parameter return sort");
        }
    }

    // Gate: must have a body.
    let body = match &func.body {
        verum_common::Maybe::Some(b) => b,
        verum_common::Maybe::None => return decline("no body"),
    };

    // ---- THE SIGNATURE IS COMPUTED BEFORE THE BODY GATES ----
    //
    // Two different things can go wrong with a candidate, and until
    // now both answered `None`:
    //
    //   DETERMINISM   the function may return different results for
    //                 the same arguments (contexts, effects). Nothing
    //                 true can be said about it.
    //   TRANSLATABILITY
    //                 the function is a perfectly good mathematical
    //                 function; this translator cannot express its
    //                 BODY (a loop, an unsupported operator).
    //
    // The second kind still supports one true statement — `f` is a
    // function, so `f(x) == f(x)` — and that statement is exactly
    // what `(declare-fun f (S…) S)` makes. Without it the name is
    // not merely un-unfoldable but UNDECLARED, and a goal mentioning
    // it fails on well-formedness rather than on its merits (T0905).
    //
    // Computing the signature here, rather than after the body
    // succeeds, is what lets the two classes diverge: an opaque
    // declaration needs the signature and nothing else.
    let params = extract_params(func);
    if params.is_empty() {
        return decline("no regular parameters");
    }
    let return_sort = return_sort_of(func);
    let sort_decls = |ps: &[(String, String)], rs: &str| -> std::collections::BTreeSet<String> {
        // Parameter sorts may themselves be opaque (`Verum!T`) — their
        // declare-sort lines must travel with the entry too, or the
        // block's own `(declare-fun f (Verum!T) Bool)` names an
        // undeclared sort.
        let mut s = std::collections::BTreeSet::new();
        for (_, ps) in ps {
            if ps.starts_with("Verum!") {
                s.insert(format!("(declare-sort {} 0)", ps));
            }
        }
        if rs.starts_with("Verum!") {
            s.insert(format!("(declare-sort {} 0)", rs));
        }
        s
    };

    // An opaque declaration ASSERTS DETERMINISM. That is a weaker
    // claim than the definitional axiom this function normally emits,
    // but it is not the empty claim, so it needs its own warrant.
    //
    // The warrant used is the DECLARED `pure` modifier, not the
    // absence of evidence to the contrary. Today the definitional
    // path has no purity gate at all — impure functions are filtered
    // only INCIDENTALLY, by their bodies failing to translate — and
    // moving a decline onto this path would remove exactly that
    // accident. So the opaque path carries the gate the definitional
    // path never had, and is strictly the more conservative of the
    // two.
    let opaque = |reason: &str| -> Option<crate::refinement_reflection::ReflectedFunction> {
        // `pure` IS ENFORCED, and that was measured rather than assumed
        // — this gate would rest on nothing otherwise. Three poles, one
        // per file because a refusal fails the whole compilation unit
        // and poles sharing one cannot be told apart:
        //
        //     `pure` + print()               REFUSED   E503
        //     `pure` + a `using [...]` call  REFUSED   E018
        //     genuinely pure                 ACCEPTED  0 errors
        //
        // A `pure` function that writes a module static is refused too:
        //
        //     error<E503>: pure function `ticking` has side effects:
        //                  Mutates, WritesExternal, ReadsExternal
        //
        // This carried a hand-written walker for exactly that case,
        // because `two_calls_to_one_impure_function_are_not_equal.vr`
        // (L0, red until T0982) says the property inferrer does not see
        // a `static mut` write as state. The walker was REMOVED once
        // E503 was measured: T0982's sentence is about what the
        // inferrer COMPUTES for a function declared plain `fn`, not
        // about what E503 checks on one declared `pure`. Two gates, one
        // word, and reading the first as evidence about the second is
        // how ninety lines of untestable duplicate got written.
        //
        // Recorded here rather than deleted silently, because "the
        // check was considered and is unnecessary" and "the check was
        // never thought of" look identical in a diff.
        let deterministic = func.is_pure
            && !func.is_async
            && !func.is_generator
            && func.extern_abi.is_none()
            && func.throws_clause.is_none();
        if !deterministic {
            tracing::debug!(
                "reflection declined `{}`: {} (and is not declared `pure`, so \
                 not even an opaque symbol can be declared for it)",
                func.name.name.as_str(),
                reason
            );
            return None;
        }
        tracing::debug!(
            "reflection declared `{}` OPAQUE: {} — signature only, no body axiom",
            func.name.name.as_str(),
            reason
        );
        Some(crate::refinement_reflection::ReflectedFunction {
            name: Text::from(func.name.name.as_str()),
            parameters: params.iter().map(|(n, _)| Text::from(n.as_str())).collect(),
            // The EMPTY body is the signal. `to_smtlib_decl` still
            // emits the declaration; `to_smtlib_axiom` emits nothing.
            requires_smtlib: verum_common::List::new(),
            body_smtlib: Text::from(""),
            return_sort: Text::from(return_sort.as_str()),
            parameter_sorts: params.iter().map(|(_, s)| Text::from(s.as_str())).collect(),
            aux_decls: sort_decls(&params, &return_sort)
                .into_iter()
                .map(Text::from)
                .collect(),
        })
    };

    // Gate: body must be a Block with a tail expression. STRAIGHT-LINE
    // `let` bindings are folded into that tail by substitution;
    // anything else in the statement list still declines.
    //
    // Refusing every body with a statement made `let m = n; m == n`
    // unprovable while `n == n` proved — the SAME claim, refused for
    // its shape. And naming an intermediate value is the first thing
    // anyone does when a predicate stops fitting on one line, so the
    // fragment excluded exactly the properties worth writing down.
    //
    // Substitution is sound here without further conditions because
    // reflection already refuses impure functions (the context gate
    // above), so a bound expression has no effects to duplicate or
    // reorder — only solver work, which is why the fold is bounded
    // below.
    let folded_tail: Expr;
    let tail_expr = match body {
        verum_ast::decl::FunctionBody::Block(block) => {
            let tail = match &block.expr {
                verum_common::Maybe::Some(e) => e,
                verum_common::Maybe::None => {
                    return opaque("block body with no tail expression");
                }
            };
            if block.stmts.is_empty() {
                tail
            } else {
                match fold_let_bindings(&block.stmts, tail) {
                    Some(f) => {
                        // The ACCEPT counterpart of `decline`, on the same
                        // channel. A decline says why; an accept has to say
                        // INTO WHAT, because the next failure mode after
                        // "declined everything" is "folded it wrongly", and
                        // that one is silent — the reflection succeeds and
                        // simply describes a different function.
                        tracing::debug!(
                            "reflection accepted `{}`: folded to {:?}",
                            func.name.name.as_str(),
                            f.kind
                        );
                        folded_tail = f;
                        &folded_tail
                    }
                    None => {
                        return opaque(
                            "body has a statement that is neither a `let`, an \
                             assignment to a local, nor an early-return guard",
                        );
                    }
                }
            }
        }
        verum_ast::decl::FunctionBody::Expr(e) => e,
        _ => return opaque("body is not a block or an expression"),
    };

    // Parameter bindings: names of NAMED-typed parameters feed the
    // member arms (a field access or method call is resolvable only
    // on a value whose type name the env knows).
    let mut env = module_env.clone();
    for p in func.params.iter() {
        if let verum_ast::decl::FunctionParamKind::Regular { pattern, ty, .. } = &p.kind {
            if let verum_ast::pattern::PatternKind::Ident { name, .. } = &pattern.kind {
                if let (_, Some(tn)) = type_to_sort_and_name(ty) {
                    env.bindings.insert(name.name.as_str().to_string(), tn);
                }
            }
        }
    }

    // Translate the body to SMT-LIB, collecting projection decls.
    let mut aux = std::collections::BTreeSet::new();
    let body_smtlib = match expr_to_smtlib_env(tail_expr, &env, &mut aux) {
        Ok(s) => s,
        Err(e) => return opaque(&format!("body does not translate: {}", e)),
    };

    // Retain the declared domain independently from the body. An importer
    // can still rename the declaration before the registry emits its axiom.
    let mut requires_smtlib = verum_common::List::with_capacity(func.requires.len());
    for requirement in &func.requires {
        let Ok(predicate) = expr_to_smtlib_env(requirement, &env, &mut aux) else {
            return opaque("cannot translate the full precondition");
        };
        requires_smtlib.push(Text::from(predicate));
    }

    aux.extend(sort_decls(&params, &return_sort));

    Some(crate::refinement_reflection::ReflectedFunction {
        name: Text::from(func.name.name.as_str()),
        parameters: params.iter().map(|(n, _)| Text::from(n.as_str())).collect(),
        requires_smtlib,
        body_smtlib: Text::from(body_smtlib),
        return_sort: Text::from(return_sort),
        parameter_sorts: params.iter().map(|(_, s)| Text::from(s.as_str())).collect(),
        aux_decls: aux.into_iter().map(Text::from).collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::expr::{Expr, ExprKind};
    use verum_ast::literal::Literal;
    use verum_ast::span::Span;
    use verum_ast::ty::{Ident, Path};

    fn sp() -> Span {
        Span::default()
    }

    fn int_expr(n: i128) -> Expr {
        Expr {
            kind: ExprKind::Literal(Literal::int(n, sp())),
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        }
    }

    fn bool_expr(b: bool) -> Expr {
        Expr {
            kind: ExprKind::Literal(Literal::new(verum_ast::literal::LiteralKind::Bool(b), sp())),
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        }
    }

    fn var_expr(name: &str) -> Expr {
        Expr {
            kind: ExprKind::Path(Path::single(Ident::new(name, sp()))),
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        }
    }

    fn binop(op: BinOp, l: Expr, r: Expr) -> Expr {
        Expr {
            kind: ExprKind::Binary {
                op,
                left: verum_common::Heap::new(l),
                right: verum_common::Heap::new(r),
            },
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        }
    }

    #[test]
    fn int_literal() {
        assert_eq!(expr_to_smtlib(&int_expr(42)).unwrap(), "42");
    }

    #[test]
    fn bool_literal() {
        assert_eq!(expr_to_smtlib(&bool_expr(true)).unwrap(), "true");
        assert_eq!(expr_to_smtlib(&bool_expr(false)).unwrap(), "false");
    }

    #[test]
    fn variable() {
        assert_eq!(expr_to_smtlib(&var_expr("x")).unwrap(), "x");
    }

    #[test]
    fn addition() {
        let e = binop(BinOp::Add, var_expr("a"), var_expr("b"));
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(+ a b)");
    }

    #[test]
    fn multiplication() {
        let e = binop(BinOp::Mul, int_expr(2), var_expr("n"));
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(* 2 n)");
    }

    #[test]
    fn not_equal() {
        let e = binop(BinOp::Ne, var_expr("a"), var_expr("b"));
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(not (= a b))");
    }

    #[test]
    fn comparison() {
        let e = binop(BinOp::Le, var_expr("x"), int_expr(10));
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(<= x 10)");
    }

    #[test]
    fn logical_and() {
        let e = binop(BinOp::And, bool_expr(true), var_expr("p"));
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(and true p)");
    }

    #[test]
    fn negation() {
        let e = Expr {
            kind: ExprKind::Unary {
                op: UnOp::Not,
                expr: verum_common::Heap::new(var_expr("b")),
            },
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        };
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(not b)");
    }

    #[test]
    fn arithmetic_negation() {
        let e = Expr {
            kind: ExprKind::Unary {
                op: UnOp::Neg,
                expr: verum_common::Heap::new(var_expr("x")),
            },
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        };
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(- x)");
    }

    #[test]
    fn nested_arithmetic() {
        // (a + b) * c
        let sum = binop(BinOp::Add, var_expr("a"), var_expr("b"));
        let product = binop(BinOp::Mul, sum, var_expr("c"));
        assert_eq!(expr_to_smtlib(&product).unwrap(), "(* (+ a b) c)");
    }

    #[test]
    fn function_call() {
        let e = Expr {
            kind: ExprKind::Call {
                func: verum_common::Heap::new(var_expr("f")),
                type_args: verum_common::List::new(),
                args: verum_common::List::from_iter([var_expr("x"), var_expr("y")]),
            },
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        };
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(f x y)");
    }

    #[test]
    fn paren_unwraps() {
        let e = Expr {
            kind: ExprKind::Paren(verum_common::Heap::new(var_expr("x"))),
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        };
        assert_eq!(expr_to_smtlib(&e).unwrap(), "x");
    }

    #[test]
    fn implication() {
        let e = binop(BinOp::Imply, var_expr("p"), var_expr("q"));
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(=> p q)");
    }

    #[test]
    fn division_and_modulo() {
        let d = binop(BinOp::Div, var_expr("a"), var_expr("b"));
        assert_eq!(expr_to_smtlib(&d).unwrap(), "(div a b)");
        let m = binop(BinOp::Rem, var_expr("a"), var_expr("b"));
        assert_eq!(expr_to_smtlib(&m).unwrap(), "(mod a b)");
    }

    // -------------------------------------------------------------
    // Source predicate names retain their declared function meaning
    // -------------------------------------------------------------

    fn call_expr(callee: &str, args: Vec<Expr>) -> Expr {
        Expr {
            kind: ExprKind::Call {
                func: verum_common::Heap::new(var_expr(callee)),
                type_args: verum_common::List::new(),
                args: args.into_iter().collect(),
            },
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
        resolved_call_target: None,
        }
    }

    #[test]
    fn source_emp_call_stays_a_function_call() {
        let e = call_expr("emp", vec![]);
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(emp)");
    }

    #[test]
    fn source_points_to_call_stays_a_function_call() {
        let e = call_expr("points_to", vec![var_expr("a"), var_expr("av")]);
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(points_to a av)");
    }

    #[test]
    fn nested_source_calls_keep_each_declaration_name() {
        // sep_conj(emp(), points_to(a, av))
        let inner = call_expr("points_to", vec![var_expr("a"), var_expr("av")]);
        let outer = call_expr("sep_conj", vec![call_expr("emp", vec![]), inner]);
        assert_eq!(
            expr_to_smtlib(&outer).unwrap(),
            "(sep_conj (emp) (points_to a av))",
        );
    }

    #[test]
    fn unrecognised_call_falls_back_to_opaque_translation() {
        // Generic user function — should still translate as opaque.
        let e = call_expr("user_function", vec![var_expr("arg")]);
        assert_eq!(expr_to_smtlib(&e).unwrap(), "(user_function arg)");
    }

    #[test]
    fn mixed_nested_calls_do_not_reinterpret_an_inner_name() {
        let outer = call_expr(
            "sep_conj",
            vec![call_expr("emp", vec![]), call_expr("user_function", vec![])],
        );
        assert_eq!(expr_to_smtlib(&outer).unwrap(), "(sep_conj (emp) (user_function))");
    }

    // ---- T0843: member-bearing bodies reflect as projection symbols ----

    fn field_expr(obj: Expr, field: &str) -> Expr {
        Expr {
            kind: ExprKind::Field {
                expr: verum_common::Heap::new(obj),
                field: Ident::new(field, sp()),
            },
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        }
    }

    fn method_call_expr(recv: Expr, method: &str, args: Vec<Expr>) -> Expr {
        Expr {
            kind: ExprKind::MethodCall {
                receiver: verum_common::Heap::new(recv),
                method: Ident::new(method, sp()),
                type_args: verum_common::List::default(),
                args: args.into_iter().collect(),
            },
            span: sp(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        }
    }

    fn witness_env() -> ReflectionTypeEnv {
        let mut env = ReflectionTypeEnv::default();
        env.bindings.insert("w".into(), "Witness".into());
        env.record_fields.insert(
            "Witness".into(),
            [("pnt_asymptotic".to_string(), ("Bool".to_string(), None))]
                .into_iter()
                .collect(),
        );
        env
    }

    /// The (D1) leaf: `w.field` over a record witness translates as an
    /// application of the projection symbol, whose declarations travel
    /// in `aux` — the shape whose refusal made every predicate goal
    /// over a record witness unprovable.
    #[test]
    fn record_field_projects_through_an_uninterpreted_symbol() {
        let env = witness_env();
        let mut aux = std::collections::BTreeSet::new();
        let e = field_expr(var_expr("w"), "pnt_asymptotic");
        assert_eq!(
            expr_to_smtlib_env(&e, &env, &mut aux).unwrap(),
            "(Verum!proj!Witness!pnt_asymptotic w)"
        );
        assert!(aux.contains("(declare-sort Verum!Witness 0)"));
        assert!(aux.contains(
            "(declare-fun Verum!proj!Witness!pnt_asymptotic (Verum!Witness) Bool)"
        ));
    }

    /// The msfs leaf: a CHAINED protocol-method call — the receiver
    /// type of the outer call is the return type of the inner one.
    #[test]
    fn chained_protocol_methods_project_through_uninterpreted_symbols() {
        let mut env = ReflectionTypeEnv::default();
        env.bindings.insert("candidate".into(), "Candidate".into());
        env.methods.insert(
            "Candidate".into(),
            [(
                "cond_F_S".to_string(),
                MemberSig {
                    arg_sorts: vec![],
                    ret_sort: "Verum!CondFS".to_string(),
                    ret_type_name: Some("CondFS".to_string()),
                },
            )]
            .into_iter()
            .collect(),
        );
        env.methods.insert(
            "CondFS".into(),
            [(
                "has_phi_X".to_string(),
                MemberSig {
                    arg_sorts: vec![],
                    ret_sort: "Bool".to_string(),
                    ret_type_name: None,
                },
            )]
            .into_iter()
            .collect(),
        );
        let mut aux = std::collections::BTreeSet::new();
        let chain = method_call_expr(
            method_call_expr(var_expr("candidate"), "cond_F_S", vec![]),
            "has_phi_X",
            vec![],
        );
        assert_eq!(
            expr_to_smtlib_env(&chain, &env, &mut aux).unwrap(),
            "(Verum!method!CondFS!has_phi_X (Verum!method!Candidate!cond_F_S candidate))"
        );
        assert!(aux.contains("(declare-sort Verum!Candidate 0)"));
        assert!(aux.contains("(declare-sort Verum!CondFS 0)"));
        assert!(aux.contains(
            "(declare-fun Verum!method!Candidate!cond_F_S (Verum!Candidate) Verum!CondFS)"
        ));
        assert!(aux.contains(
            "(declare-fun Verum!method!CondFS!has_phi_X (Verum!CondFS) Bool)"
        ));
    }

    /// The context-free wrapper keeps the pre-env behaviour: member
    /// expressions are refused, not mistranslated.
    #[test]
    fn member_access_without_env_is_refused() {
        let e = field_expr(var_expr("w"), "pnt_asymptotic");
        assert!(expr_to_smtlib(&e).is_err());
    }

    /// An unknown type must NOT collapse to a scalar sort — the exact
    /// sibling defect `translate.rs::create_var`'s opaque arm pins:
    /// over a list-shaped Int, `xs.len() > 0` becomes provable noise.
    #[test]
    fn named_types_sort_opaque_under_their_own_name_never_int() {
        use verum_ast::ty::{Path as TyPath, Type, TypeKind};
        let named = Type::new(
            TypeKind::Path(TyPath::single(Ident::new("UserRecord", sp()))),
            sp(),
        );
        assert_eq!(type_to_sort(&named), "Verum!UserRecord");
        let reference = Type::new(
            TypeKind::Reference {
                mutable: false,
                inner: verum_common::Heap::new(named),
            },
            sp(),
        );
        // `&T` carries T's facts — same sort as T, matching the
        // Reference arm added to `create_var`.
        assert_eq!(type_to_sort(&reference), "Verum!UserRecord");
    }
}
