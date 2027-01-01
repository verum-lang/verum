//! Verification Condition Generation
//!
//! This module implements the Verification Condition (VC) Generation system
//! for Verum's formal verification. VCs are logical formulas whose validity
//! implies program correctness.
//!
//! # Specification
//!
//! Verification conditions are logical formulas whose validity implies program
//! correctness. The generator uses Dijkstra's weakest precondition (wp) calculus:
//!  VC(f) = forall params. Precondition => wp(body, Postcondition)
//! For loops, 3 VCs are generated: initialization (pre => invariant),
//! preservation (inv /\ cond => wp(body, inv)), and exit (inv /\ !cond => post).
//!
//! # Weakest Precondition Calculus
//!
//! The core algorithm is based on Dijkstra's weakest precondition calculus:
//!
//! - `wp(skip, Q) = Q`
//! - `wp(x := e, Q) = Q[x/e]`
//! - `wp(S1; S2, Q) = wp(S1, wp(S2, Q))`
//! - `wp(if b then S1 else S2, Q) = (b => wp(S1, Q)) && (!b => wp(S2, Q))`
//! - `wp(while b inv I, Q) = I && (forall v. I && b => wp(S, I)[v/v']) && (I && !b => Q)`
//!
//! # Example
//!
//! ```verum
//! @verify(proof)
//! fn increment(x: Int) -> Int {
//!  contract#"
//!  requires x >= 0;
//!  ensures result > x;
//!  "
//!  return x + 1;
//! }
//!
//! // Generated VC:
//! // (x >= 0) => wp(return x + 1, result > x)
//! // = (x >= 0) => (x + 1 > x)
//! // = true
//! ```

use crate::context::ObligationKind;
use crate::level::VerificationLevel;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use verum_ast::decl::FunctionDecl;
use verum_ast::expr::{BinOp, Block, Expr, ExprKind, UnOp};
use verum_ast::pattern::{Pattern, PatternKind};
use verum_ast::span::Span;
use verum_ast::stmt::{Stmt, StmtKind};
use verum_ast::ty::PathSegment;
use verum_common::{List, Map, Maybe, Set, Text};

/// A source-level free function named `len` is not an array projection.
/// This solver symbol cannot be a Verum identifier.
pub(crate) const ARRAY_LENGTH: &str = "$verum.slice.length";

mod substitution;

/// Helper to extract string from PathSegment
fn path_segment_to_str(seg: &PathSegment) -> &str {
    match seg {
        PathSegment::Name(ident) => ident.as_str(),
        PathSegment::SelfValue => "self",
        PathSegment::Super => "super",
        PathSegment::Cog => "cog",
        PathSegment::Relative => ".",
    }
}

// =============================================================================
// Contract Context
// =============================================================================

/// Context for contract expression parsing
///
/// Indicates the type of contract clause being parsed, which affects
/// how certain constructs (like `result` and `old()`) are interpreted.
///
/// Indicates the type of contract clause being parsed, affecting how `result`
/// and `old()` are interpreted. In preconditions, `result` is invalid and
/// `old(x)` is equivalent to `x`. In postconditions, `result` refers to the
/// return value and `old(x)` captures the value at function entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ContractContext {
    /// Precondition context: expressions describe function entry state
    /// - `result` is NOT valid here
    /// - `old(x)` is equivalent to `x`
    Precondition,

    /// Postcondition context: expressions describe function exit state
    /// - `result` refers to the return value
    /// - `old(x)` refers to the value of `x` at function entry
    Postcondition,

    /// Invariant context: expressions that must hold before and after
    /// - `result` is NOT valid here
    /// - `old(x)` is typically not meaningful (use in loops)
    Invariant,

    /// Frame condition context: expressions describing modifiable state
    /// - Specifies what locations may be modified
    Modifies,

    /// Termination measure context: expressions for proving termination
    /// - Must be a well-founded measure that decreases
    Decreases,
}

impl ContractContext {
    /// Check if `result` is valid in this context
    pub fn allows_result(&self) -> bool {
        matches!(self, ContractContext::Postcondition)
    }

    /// Check if `old()` is meaningful in this context
    pub fn allows_old(&self) -> bool {
        matches!(self, ContractContext::Postcondition)
    }

    /// Get the context name for error messages
    pub fn name(&self) -> &'static str {
        match self {
            ContractContext::Precondition => "precondition",
            ContractContext::Postcondition => "postcondition",
            ContractContext::Invariant => "invariant",
            ContractContext::Modifies => "modifies",
            ContractContext::Decreases => "decreases",
        }
    }
}

// =============================================================================
// Source Location
// =============================================================================

/// Source location for verification diagnostics
///
/// Tracks where in the source code a verification condition originated,
/// enabling precise error messages and counterexample reporting.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SourceLocation {
    /// File path or identifier
    pub file: Text,
    /// Starting line number (1-based)
    pub line: u32,
    /// Starting column number (1-based)
    pub column: u32,
    /// Original AST span for detailed positioning
    pub span: Maybe<Span>,
}

impl SourceLocation {
    /// Create a new source location
    pub fn new(file: Text, line: u32, column: u32) -> Self {
        Self {
            file,
            line,
            column,
            span: Maybe::None,
        }
    }

    /// Create from an AST span
    ///
    /// Note: This uses byte offsets as line/column since we don't have
    /// access to the source file for proper line/column computation.
    pub fn from_span(span: Span, file: Text) -> Self {
        Self {
            file,
            // Use start byte offset as approximate line number (will be resolved later)
            line: span.start,
            column: 0,
            span: Maybe::Some(span),
        }
    }

    /// Create an unknown location (for synthesized VCs)
    pub fn unknown() -> Self {
        Self {
            file: Text::from("<unknown>"),
            line: 0,
            column: 0,
            span: Maybe::None,
        }
    }
}

impl fmt::Display for SourceLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.line, self.column)
    }
}

// =============================================================================
// Variables and Expressions
// =============================================================================

/// Variable identifier in verification formulas
///
/// Variables are uniquely identified by name and an optional SSA version
/// for handling mutable state in wp computation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Variable {
    /// Variable name
    pub name: Text,
    /// SSA version (None for non-versioned variables)
    pub version: Maybe<u64>,
    /// Type hint for SMT encoding
    pub ty: Maybe<VarType>,
}

/// Identity is (name, version) — `ty` is an ENCODING HINT, not
/// identity. A `Variable::new("i")` built for substitution must find
/// the typed `Variable::typed("i", Int)` the translator produced for
/// the same source variable; deriving `PartialEq` over `ty` silently
/// broke every such substitution the moment paths became sort-aware.
impl PartialEq for Variable {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name && self.version == other.version
    }
}

impl Eq for Variable {}

impl std::hash::Hash for Variable {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
        self.version.hash(state);
    }
}

impl Variable {
    /// Create a new variable
    pub fn new(name: impl Into<Text>) -> Self {
        Self {
            name: name.into(),
            version: Maybe::None,
            ty: Maybe::None,
        }
    }

    /// Create a versioned variable (for SSA)
    pub fn versioned(name: impl Into<Text>, version: u64) -> Self {
        Self {
            name: name.into(),
            version: Maybe::Some(version),
            ty: Maybe::None,
        }
    }

    /// Create a typed variable
    pub fn typed(name: impl Into<Text>, ty: VarType) -> Self {
        Self {
            name: name.into(),
            version: Maybe::None,
            ty: Maybe::Some(ty),
        }
    }

    /// Create the special "result" variable for postconditions
    pub fn result() -> Self {
        Self::new("result")
    }

    /// Get the SMT-LIB name for this variable
    pub fn smtlib_name(&self) -> Text {
        match &self.version {
            // A legal source identifier like x_5 is a different variable
            // from version 5 of x, including under a quantifier.
            Maybe::Some(v) => Text::from(format!("{GENERATED_SYMBOL_PREFIX}ssa!{v}!{}", self.name)),
            Maybe::None => self.name.clone(),
        }
    }
}

impl fmt::Display for Variable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.version {
            Maybe::Some(v) => write!(f, "{}_{}", self.name, v),
            Maybe::None => write!(f, "{}", self.name),
        }
    }
}

/// Variable type for SMT encoding
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum VarType {
    /// Integer type
    Int,
    /// Boolean type
    Bool,
    /// Real/floating-point type
    Real,
    /// Bitvector with width
    BitVec(u32),
    /// Array type (index -> element)
    Array(Box<VarType>, Box<VarType>),
    /// Uninterpreted sort
    Sort(Text),
}

impl VarType {
    /// Get the SMT-LIB sort name
    pub fn smtlib_sort(&self) -> Text {
        match self {
            VarType::Int => Text::from("Int"),
            VarType::Bool => Text::from("Bool"),
            VarType::Real => Text::from("Real"),
            VarType::BitVec(w) => Text::from(format!("(_ BitVec {})", w)),
            VarType::Array(idx, elem) => Text::from(format!(
                "(Array {} {})",
                idx.smtlib_sort(),
                elem.smtlib_sort()
            )),
            VarType::Sort(name) => name.clone(),
        }
    }
}

/// SMT expression for verification conditions
///
/// Represents terms in the verification logic, including arithmetic,
/// function applications, and array operations.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum SmtExpr {
    /// Variable reference
    Var(Variable),
    /// Integer constant
    IntConst(i64),
    /// Boolean constant
    BoolConst(bool),
    /// Real constant
    RealConst(f64),
    /// Bitvector constant
    BitVecConst(u64, u32),
    /// Binary arithmetic operation
    BinOp(SmtBinOp, Box<SmtExpr>, Box<SmtExpr>),
    /// Unary operation
    UnOp(SmtUnOp, Box<SmtExpr>),
    /// Function application
    Apply(Text, List<SmtExpr>),
    /// Array select: arr[idx]
    Select(Box<SmtExpr>, Box<SmtExpr>),
    /// Array store: arr[idx := val]
    Store(Box<SmtExpr>, Box<SmtExpr>, Box<SmtExpr>),
    /// If-then-else expression
    Ite(Box<Formula>, Box<SmtExpr>, Box<SmtExpr>),
    /// Let binding in expressions
    Let(Variable, Box<SmtExpr>, Box<SmtExpr>),
}

/// Binary operations for SMT expressions
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SmtBinOp {
    /// Addition (+)
    Add,
    /// Subtraction (-)
    Sub,
    /// Multiplication (*)
    Mul,
    /// Integer division (div)
    Div,
    /// Modulo (mod)
    Mod,
    /// Exponentiation (^)
    Pow,
    /// Array/tuple element selection
    Select,
}

/// Unary operations for SMT expressions
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SmtUnOp {
    /// Negation (-)
    Neg,
    /// Absolute value (abs)
    Abs,
    /// Dereference a reference
    Deref,
    /// Get length of array/slice
    Len,
    /// Extract value from variant
    GetVariantValue,
}

impl SmtExpr {
    /// Create a variable expression
    pub fn var(name: impl Into<Text>) -> Self {
        SmtExpr::Var(Variable::new(name))
    }

    /// Create an integer constant
    pub fn int(value: i64) -> Self {
        SmtExpr::IntConst(value)
    }

    /// Embed the signed AST value, or the full bit pattern of an explicit
    /// U128, in mathematical Int. An untagged positive token above
    /// i128::MAX must be distinguished before conversion to this AST.
    pub(crate) fn integer_literal(lit: &verum_ast::IntLit) -> Self {
        let unsigned = matches!(&lit.suffix, Some(verum_ast::literal::IntSuffix::U128));
        if (!unsigned || lit.value >= 0)
            && let Ok(small) = i64::try_from(lit.value)
        {
            return Self::int(small);
        }

        // Four base-2^32 digits fit the existing i64 leaves. Sign-extend
        // only the leading word. All arithmetic takes place in the solver,
        // including for i128::MIN and U128::MAX.
        let bytes = lit.value.to_be_bytes();
        let (words, _) = bytes.as_chunks::<4>();
        let high = if unsigned {
            i64::from(u32::from_be_bytes(words[0]))
        } else {
            i64::from(i32::from_be_bytes(words[0]))
        };
        words[1..].iter().fold(Self::int(high), |acc, &word| {
            Self::add(
                Self::mul(acc, Self::int(1_i64 << 32)),
                Self::int(i64::from(u32::from_be_bytes(word))),
            )
        })
    }

    /// Create a boolean constant
    pub fn bool(value: bool) -> Self {
        SmtExpr::BoolConst(value)
    }

    /// Create an addition
    pub fn add(left: SmtExpr, right: SmtExpr) -> Self {
        SmtExpr::BinOp(SmtBinOp::Add, Box::new(left), Box::new(right))
    }

    /// Create a subtraction
    pub fn sub(left: SmtExpr, right: SmtExpr) -> Self {
        SmtExpr::BinOp(SmtBinOp::Sub, Box::new(left), Box::new(right))
    }

    /// Create a multiplication
    pub fn mul(left: SmtExpr, right: SmtExpr) -> Self {
        SmtExpr::BinOp(SmtBinOp::Mul, Box::new(left), Box::new(right))
    }

    /// Create a real constant
    pub fn real(value: f64) -> Self {
        SmtExpr::RealConst(value)
    }

    /// Create a negation
    pub fn neg(expr: SmtExpr) -> Self {
        SmtExpr::UnOp(SmtUnOp::Neg, Box::new(expr))
    }

    /// Replace free uses, renaming binders that would capture the replacement.
    pub fn substitute(&self, var: &Variable, replacement: &SmtExpr) -> SmtExpr {
        substitution::term(self, var, replacement)
    }

    /// Collect free variables
    pub fn free_variables(&self) -> HashSet<Variable> {
        let mut vars = HashSet::new();
        self.collect_free_vars(&mut vars, &HashSet::new());
        vars
    }

    pub(crate) fn collect_free_vars(
        &self,
        vars: &mut HashSet<Variable>,
        bound: &HashSet<Variable>,
    ) {
        match self {
            SmtExpr::Var(v) if !bound.contains(v) => {
                vars.insert(v.clone());
            }
            SmtExpr::Var(_)
            | SmtExpr::IntConst(_)
            | SmtExpr::BoolConst(_)
            | SmtExpr::RealConst(_)
            | SmtExpr::BitVecConst(_, _) => {}
            SmtExpr::BinOp(_, left, right) => {
                left.collect_free_vars(vars, bound);
                right.collect_free_vars(vars, bound);
            }
            SmtExpr::UnOp(_, expr) => expr.collect_free_vars(vars, bound),
            SmtExpr::Apply(_, args) => {
                for arg in args.iter() {
                    arg.collect_free_vars(vars, bound);
                }
            }
            SmtExpr::Select(arr, idx) => {
                arr.collect_free_vars(vars, bound);
                idx.collect_free_vars(vars, bound);
            }
            SmtExpr::Store(arr, idx, val) => {
                arr.collect_free_vars(vars, bound);
                idx.collect_free_vars(vars, bound);
                val.collect_free_vars(vars, bound);
            }
            SmtExpr::Ite(cond, then_e, else_e) => {
                cond.collect_free_vars(vars, bound);
                then_e.collect_free_vars(vars, bound);
                else_e.collect_free_vars(vars, bound);
            }
            SmtExpr::Let(bound_var, bound_expr, body) => {
                bound_expr.collect_free_vars(vars, bound);
                let mut new_bound = bound.clone();
                new_bound.insert(bound_var.clone());
                body.collect_free_vars(vars, &new_bound);
            }
        }
    }

    /// Render in Verum source notation (infix), for diagnostics.
    /// `to_smtlib` stays the solver-facing form; user-facing
    /// obligation messages use THIS so a violated `requires b != 0`
    /// is reported as `b != 0`, not `(distinct b 0)`.
    pub fn to_source_notation(&self) -> Text {
        match self {
            SmtExpr::Var(v) => v.smtlib_name(),
            SmtExpr::IntConst(n) => Text::from(format!("{}", n)),
            SmtExpr::BoolConst(b) => Text::from(if *b { "true" } else { "false" }),
            SmtExpr::RealConst(r) => Text::from(format!("{}", r)),
            SmtExpr::BitVecConst(v, w) => Text::from(format!("{}u{}", v, w)),
            SmtExpr::BinOp(op, left, right) => {
                let op_str = match op {
                    SmtBinOp::Add => "+",
                    SmtBinOp::Sub => "-",
                    SmtBinOp::Mul => "*",
                    SmtBinOp::Div => "/",
                    SmtBinOp::Mod => "%",
                    SmtBinOp::Pow => "^",
                    SmtBinOp::Select => "[]",
                };
                if matches!(op, SmtBinOp::Select) {
                    Text::from(format!(
                        "{}[{}]",
                        left.to_source_notation(),
                        right.to_source_notation()
                    ))
                } else {
                    Text::from(format!(
                        "({} {} {})",
                        left.to_source_notation(),
                        op_str,
                        right.to_source_notation()
                    ))
                }
            }
            SmtExpr::UnOp(op, expr) => {
                let op_str = match op {
                    SmtUnOp::Neg => "-",
                    SmtUnOp::Abs => "abs ",
                    SmtUnOp::Deref => "*",
                    SmtUnOp::Len => "len ",
                    SmtUnOp::GetVariantValue => "variant_value ",
                };
                Text::from(format!("{}{}", op_str, expr.to_source_notation()))
            }
            SmtExpr::Apply(name, args) => {
                if args.is_empty() {
                    name.clone()
                } else {
                    let args_str: List<Text> =
                        args.iter().map(|a| a.to_source_notation()).collect();
                    Text::from(format!("{}({})", name, args_str.join(", ")))
                }
            }
            SmtExpr::Select(arr, idx) => Text::from(format!(
                "{}[{}]",
                arr.to_source_notation(),
                idx.to_source_notation()
            )),
            SmtExpr::Store(arr, idx, val) => Text::from(format!(
                "{}[{} := {}]",
                arr.to_source_notation(),
                idx.to_source_notation(),
                val.to_source_notation()
            )),
            SmtExpr::Ite(cond, then_e, else_e) => Text::from(format!(
                "if {} {{ {} }} else {{ {} }}",
                cond.to_source_notation(),
                then_e.to_source_notation(),
                else_e.to_source_notation()
            )),
            SmtExpr::Let(var, bound, body) => Text::from(format!(
                "let {} = {} in {}",
                var.smtlib_name(),
                bound.to_source_notation(),
                body.to_source_notation()
            )),
        }
    }

    /// Convert to SMT-LIB format
    pub fn to_smtlib(&self) -> Text {
        match self {
            SmtExpr::Var(v) => v.smtlib_name(),
            SmtExpr::IntConst(n) => {
                if *n < 0 {
                    Text::from(format!("(- {})", n.unsigned_abs()))
                } else {
                    Text::from(format!("{}", n))
                }
            }
            SmtExpr::BoolConst(b) => Text::from(if *b { "true" } else { "false" }),
            SmtExpr::RealConst(r) => Text::from(format!("{}", r)),
            SmtExpr::BitVecConst(v, w) => Text::from(format!("(_ bv{} {})", v, w)),
            SmtExpr::BinOp(op, left, right) => {
                match op {
                    SmtBinOp::Select => {
                        // Select uses SMT-LIB select syntax
                        Text::from(format!(
                            "(select {} {})",
                            left.to_smtlib(),
                            right.to_smtlib()
                        ))
                    }
                    _ => {
                        let op_str = match op {
                            SmtBinOp::Add => "+",
                            SmtBinOp::Sub => "-",
                            SmtBinOp::Mul => "*",
                            SmtBinOp::Div => "div",
                            SmtBinOp::Mod => "mod",
                            SmtBinOp::Pow => "^",
                            SmtBinOp::Select => unreachable!(),
                        };
                        Text::from(format!(
                            "({} {} {})",
                            op_str,
                            left.to_smtlib(),
                            right.to_smtlib()
                        ))
                    }
                }
            }
            SmtExpr::UnOp(op, expr) => {
                let op_str = match op {
                    SmtUnOp::Neg => "-",
                    SmtUnOp::Abs => "abs",
                    SmtUnOp::Deref => "deref",
                    SmtUnOp::Len => ARRAY_LENGTH,
                    SmtUnOp::GetVariantValue => "get_variant_value",
                };
                Text::from(format!("({} {})", op_str, expr.to_smtlib()))
            }
            SmtExpr::Apply(name, args) => {
                if args.is_empty() {
                    name.clone()
                } else {
                    let args_str: List<Text> = args.iter().map(|a| a.to_smtlib()).collect();
                    Text::from(format!("({} {})", name, args_str.join(" ")))
                }
            }
            SmtExpr::Select(arr, idx) => {
                Text::from(format!("(select {} {})", arr.to_smtlib(), idx.to_smtlib()))
            }
            SmtExpr::Store(arr, idx, val) => Text::from(format!(
                "(store {} {} {})",
                arr.to_smtlib(),
                idx.to_smtlib(),
                val.to_smtlib()
            )),
            SmtExpr::Ite(cond, then_e, else_e) => Text::from(format!(
                "(ite {} {} {})",
                cond.to_smtlib(),
                then_e.to_smtlib(),
                else_e.to_smtlib()
            )),
            SmtExpr::Let(var, bound, body) => Text::from(format!(
                "(let (({} {})) {})",
                var.smtlib_name(),
                bound.to_smtlib(),
                body.to_smtlib()
            )),
        }
    }
}

// =============================================================================
// Formulas
// =============================================================================

/// Logical formula for verification conditions
///
/// First-order logic predicates used in verification conditions.
/// Formulas express preconditions, postconditions, loop invariants, and
/// safety properties. They are ultimately encoded as SMT-LIB assertions
/// and checked for validity (negation checked for unsatisfiability).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Formula {
    /// Boolean constant true
    True,
    /// Boolean constant false
    False,
    /// Boolean variable
    Var(Variable),
    /// Logical negation: NOT phi
    Not(Box<Formula>),
    /// Logical conjunction: phi1 AND phi2 AND ...
    And(List<Formula>),
    /// Logical disjunction: phi1 OR phi2 OR ...
    Or(List<Formula>),
    /// Logical implication: phi1 => phi2
    Implies(Box<Formula>, Box<Formula>),
    /// Logical biconditional: phi1 <=> phi2
    Iff(Box<Formula>, Box<Formula>),
    /// Universal quantification: forall vars. phi
    Forall(List<Variable>, Box<Formula>),
    /// Existential quantification: exists vars. phi
    Exists(List<Variable>, Box<Formula>),
    /// Equality: e1 == e2
    Eq(Box<SmtExpr>, Box<SmtExpr>),
    /// Inequality: e1 != e2
    Ne(Box<SmtExpr>, Box<SmtExpr>),
    /// Less than: e1 < e2
    Lt(Box<SmtExpr>, Box<SmtExpr>),
    /// Less than or equal: e1 <= e2
    Le(Box<SmtExpr>, Box<SmtExpr>),
    /// Greater than: e1 > e2
    Gt(Box<SmtExpr>, Box<SmtExpr>),
    /// Greater than or equal: e1 >= e2
    Ge(Box<SmtExpr>, Box<SmtExpr>),
    /// Predicate application: P(e1, e2, ...)
    Predicate(Text, List<SmtExpr>),
    /// Let binding in formulas
    Let(Variable, Box<SmtExpr>, Box<Formula>),
    /// A labeled sub-obligation woven into a larger formula.
    ///
    /// Logically transparent: `Labeled(id, f)` ≡ `f` for every
    /// semantic operation (SMT encoding, substitution, free
    /// variables). The id indexes the generating
    /// [`VCGenerator`]'s obligation-metadata table so a failing
    /// composite VC can be blamed on the exact obligation
    /// (call-site precondition, division guard, bounds check) by
    /// evaluating each labeled subformula in the counterexample
    /// model — one solver query per function body, per-obligation
    /// diagnostics on failure.
    Labeled(u64, Box<Formula>),
}

impl Formula {
    /// Create a logical AND of multiple formulas
    pub fn and(formulas: impl IntoIterator<Item = Formula>) -> Formula {
        let fs: List<Formula> = formulas.into_iter().collect::<List<_>>();
        if fs.is_empty() {
            Formula::True
        } else if fs.len() == 1 {
            fs.into_iter().next().unwrap_or(Formula::True)
        } else {
            Formula::And(fs)
        }
    }

    /// Create a logical OR of multiple formulas
    pub fn or(formulas: impl IntoIterator<Item = Formula>) -> Formula {
        let fs: List<Formula> = formulas.into_iter().collect::<List<_>>();
        if fs.is_empty() {
            Formula::False
        } else if fs.len() == 1 {
            fs.into_iter().next().unwrap_or(Formula::False)
        } else {
            Formula::Or(fs)
        }
    }

    /// Create an implication
    pub fn implies(antecedent: Formula, consequent: Formula) -> Formula {
        Formula::Implies(Box::new(antecedent), Box::new(consequent))
    }

    /// Create a negation
    pub fn not(formula: Formula) -> Formula {
        Formula::Not(Box::new(formula))
    }

    /// Create an equality
    pub fn eq(left: SmtExpr, right: SmtExpr) -> Formula {
        Formula::Eq(Box::new(left), Box::new(right))
    }

    /// Create a less-than comparison
    pub fn lt(left: SmtExpr, right: SmtExpr) -> Formula {
        Formula::Lt(Box::new(left), Box::new(right))
    }

    /// Create a less-than-or-equal comparison
    pub fn le(left: SmtExpr, right: SmtExpr) -> Formula {
        Formula::Le(Box::new(left), Box::new(right))
    }

    /// Create a greater-than comparison
    pub fn gt(left: SmtExpr, right: SmtExpr) -> Formula {
        Formula::Gt(Box::new(left), Box::new(right))
    }

    /// Create a greater-than-or-equal comparison
    pub fn ge(left: SmtExpr, right: SmtExpr) -> Formula {
        Formula::Ge(Box::new(left), Box::new(right))
    }

    /// Replace free uses, renaming binders that would capture the replacement.
    pub fn substitute(&self, var: &Variable, replacement: &SmtExpr) -> Formula {
        substitution::formula(self, var, replacement)
    }

    /// Collect free variables in the formula
    pub fn free_variables(&self) -> HashSet<Variable> {
        let mut vars = HashSet::new();
        self.collect_free_vars(&mut vars, &HashSet::new());
        vars
    }

    pub(crate) fn collect_free_vars(
        &self,
        vars: &mut HashSet<Variable>,
        bound: &HashSet<Variable>,
    ) {
        match self {
            Formula::True | Formula::False => {}
            Formula::Var(v) if !bound.contains(v) => {
                // A bare proposition supplies its own Bool sort. Preserve
                // explicit conflicting sorts so translation can reject them.
                let mut atom = v.clone();
                atom.ty.get_or_insert(VarType::Bool);
                vars.insert(atom);
            }
            Formula::Var(_) => {}
            Formula::Not(inner) => inner.collect_free_vars(vars, bound),
            Formula::And(formulas) | Formula::Or(formulas) => {
                for f in formulas.iter() {
                    f.collect_free_vars(vars, bound);
                }
            }
            Formula::Implies(ante, cons) | Formula::Iff(ante, cons) => {
                ante.collect_free_vars(vars, bound);
                cons.collect_free_vars(vars, bound);
            }
            Formula::Forall(bound_vars, inner) | Formula::Exists(bound_vars, inner) => {
                let mut new_bound = bound.clone();
                for v in bound_vars.iter() {
                    new_bound.insert(v.clone());
                }
                inner.collect_free_vars(vars, &new_bound);
            }
            Formula::Eq(l, r)
            | Formula::Ne(l, r)
            | Formula::Lt(l, r)
            | Formula::Le(l, r)
            | Formula::Gt(l, r)
            | Formula::Ge(l, r) => {
                l.collect_free_vars(vars, bound);
                r.collect_free_vars(vars, bound);
            }
            Formula::Predicate(_, args) => {
                for arg in args.iter() {
                    arg.collect_free_vars(vars, bound);
                }
            }
            Formula::Let(bound_var, bound_expr, body) => {
                bound_expr.collect_free_vars(vars, bound);
                let mut new_bound = bound.clone();
                new_bound.insert(bound_var.clone());
                body.collect_free_vars(vars, &new_bound);
            }
            Formula::Labeled(_, inner) => inner.collect_free_vars(vars, bound),
        }
    }

    /// Convert to SMT-LIB format
    pub fn to_smtlib(&self) -> Text {
        match self {
            Formula::True => Text::from("true"),
            Formula::False => Text::from("false"),
            Formula::Var(v) => v.smtlib_name(),
            Formula::Not(inner) => Text::from(format!("(not {})", inner.to_smtlib())),
            Formula::And(formulas) => {
                if formulas.is_empty() {
                    Text::from("true")
                } else {
                    let fs: List<Text> = formulas.iter().map(|f| f.to_smtlib()).collect();
                    Text::from(format!("(and {})", fs.join(" ")))
                }
            }
            Formula::Or(formulas) => {
                if formulas.is_empty() {
                    Text::from("false")
                } else {
                    let fs: List<Text> = formulas.iter().map(|f| f.to_smtlib()).collect();
                    Text::from(format!("(or {})", fs.join(" ")))
                }
            }
            Formula::Implies(ante, cons) => {
                Text::from(format!("(=> {} {})", ante.to_smtlib(), cons.to_smtlib()))
            }
            Formula::Iff(left, right) => {
                Text::from(format!("(= {} {})", left.to_smtlib(), right.to_smtlib()))
            }
            Formula::Forall(vars, inner) => {
                let var_decls: List<Text> = vars
                    .iter()
                    .map(|v| {
                        let ty = match &v.ty {
                            Maybe::Some(t) => t.smtlib_sort(),
                            Maybe::None => Text::from("Int"),
                        };
                        Text::from(format!("({} {})", v.smtlib_name(), ty))
                    })
                    .collect();
                Text::from(format!(
                    "(forall ({}) {})",
                    var_decls.join(" "),
                    inner.to_smtlib()
                ))
            }
            Formula::Exists(vars, inner) => {
                let var_decls: List<Text> = vars
                    .iter()
                    .map(|v| {
                        let ty = match &v.ty {
                            Maybe::Some(t) => t.smtlib_sort(),
                            Maybe::None => Text::from("Int"),
                        };
                        Text::from(format!("({} {})", v.smtlib_name(), ty))
                    })
                    .collect();
                Text::from(format!(
                    "(exists ({}) {})",
                    var_decls.join(" "),
                    inner.to_smtlib()
                ))
            }
            Formula::Eq(left, right) => {
                Text::from(format!("(= {} {})", left.to_smtlib(), right.to_smtlib()))
            }
            Formula::Ne(left, right) => Text::from(format!(
                "(distinct {} {})",
                left.to_smtlib(),
                right.to_smtlib()
            )),
            Formula::Lt(left, right) => {
                Text::from(format!("(< {} {})", left.to_smtlib(), right.to_smtlib()))
            }
            Formula::Le(left, right) => {
                Text::from(format!("(<= {} {})", left.to_smtlib(), right.to_smtlib()))
            }
            Formula::Gt(left, right) => {
                Text::from(format!("(> {} {})", left.to_smtlib(), right.to_smtlib()))
            }
            Formula::Ge(left, right) => {
                Text::from(format!("(>= {} {})", left.to_smtlib(), right.to_smtlib()))
            }
            Formula::Predicate(name, args) => {
                if args.is_empty() {
                    name.clone()
                } else {
                    let args_str: List<Text> = args.iter().map(|a| a.to_smtlib()).collect();
                    Text::from(format!("({} {})", name, args_str.join(" ")))
                }
            }
            Formula::Let(var, bound, body) => Text::from(format!(
                "(let (({} {})) {})",
                var.smtlib_name(),
                bound.to_smtlib(),
                body.to_smtlib()
            )),
            Formula::Labeled(_, inner) => inner.to_smtlib(),
        }
    }

    /// Render in Verum source notation (infix), for diagnostics.
    /// The solver-facing form stays `to_smtlib`; obligation
    /// messages shown to users go through THIS so a violated
    /// `requires b != 0` reads as written, not as
    /// `(distinct b 0)`.
    pub fn to_source_notation(&self) -> Text {
        match self {
            Formula::True => Text::from("true"),
            Formula::False => Text::from("false"),
            Formula::Var(v) => v.smtlib_name(),
            Formula::Not(inner) => Text::from(format!("!({})", inner.to_source_notation())),
            Formula::And(formulas) => {
                let fs: List<Text> = formulas.iter().map(|f| f.to_source_notation()).collect();
                Text::from(format!("({})", fs.join(" && ")))
            }
            Formula::Or(formulas) => {
                let fs: List<Text> = formulas.iter().map(|f| f.to_source_notation()).collect();
                Text::from(format!("({})", fs.join(" || ")))
            }
            Formula::Implies(ante, cons) => Text::from(format!(
                "({} -> {})",
                ante.to_source_notation(),
                cons.to_source_notation()
            )),
            Formula::Iff(left, right) => Text::from(format!(
                "({} <-> {})",
                left.to_source_notation(),
                right.to_source_notation()
            )),
            Formula::Forall(vars, inner) => {
                let names: List<Text> = vars.iter().map(|v| v.smtlib_name()).collect();
                Text::from(format!(
                    "forall {}. {}",
                    names.join(", "),
                    inner.to_source_notation()
                ))
            }
            Formula::Exists(vars, inner) => {
                let names: List<Text> = vars.iter().map(|v| v.smtlib_name()).collect();
                Text::from(format!(
                    "exists {}. {}",
                    names.join(", "),
                    inner.to_source_notation()
                ))
            }
            Formula::Eq(l, r) => Text::from(format!(
                "{} == {}",
                l.to_source_notation(),
                r.to_source_notation()
            )),
            Formula::Ne(l, r) => Text::from(format!(
                "{} != {}",
                l.to_source_notation(),
                r.to_source_notation()
            )),
            Formula::Lt(l, r) => Text::from(format!(
                "{} < {}",
                l.to_source_notation(),
                r.to_source_notation()
            )),
            Formula::Le(l, r) => Text::from(format!(
                "{} <= {}",
                l.to_source_notation(),
                r.to_source_notation()
            )),
            Formula::Gt(l, r) => Text::from(format!(
                "{} > {}",
                l.to_source_notation(),
                r.to_source_notation()
            )),
            Formula::Ge(l, r) => Text::from(format!(
                "{} >= {}",
                l.to_source_notation(),
                r.to_source_notation()
            )),
            Formula::Predicate(name, args) => {
                if args.is_empty() {
                    name.clone()
                } else {
                    let args_str: List<Text> =
                        args.iter().map(|a| a.to_source_notation()).collect();
                    Text::from(format!("{}({})", name, args_str.join(", ")))
                }
            }
            Formula::Let(var, bound, body) => Text::from(format!(
                "let {} = {} in {}",
                var.smtlib_name(),
                bound.to_source_notation(),
                body.to_source_notation()
            )),
            Formula::Labeled(_, inner) => inner.to_source_notation(),
        }
    }

    /// Simplify the formula (basic simplifications)
    pub fn simplify(&self) -> Formula {
        match self {
            Formula::Labeled(id, inner) => {
                let simplified = inner.simplify();
                if simplified == Formula::True {
                    // A trivially-true obligation needs no blame
                    // tracking — collapsing it lets an obligation-free
                    // body VC simplify all the way to True and skip
                    // the solver round entirely.
                    Formula::True
                } else {
                    Formula::Labeled(*id, Box::new(simplified))
                }
            }
            Formula::Not(inner) => {
                let simplified = inner.simplify();
                match simplified {
                    Formula::True => Formula::False,
                    Formula::False => Formula::True,
                    Formula::Not(inner2) => *inner2,
                    _ => Formula::Not(Box::new(simplified)),
                }
            }
            Formula::And(formulas) => {
                let simplified: List<Formula> = formulas
                    .iter()
                    .map(|f| f.simplify())
                    .filter(|f| *f != Formula::True)
                    .collect();
                if simplified.iter().any(|f| *f == Formula::False) {
                    Formula::False
                } else if simplified.is_empty() {
                    Formula::True
                } else if simplified.len() == 1 {
                    simplified.into_iter().next().unwrap_or(Formula::True)
                } else {
                    Formula::And(simplified)
                }
            }
            Formula::Or(formulas) => {
                let simplified: List<Formula> = formulas
                    .iter()
                    .map(|f| f.simplify())
                    .filter(|f| *f != Formula::False)
                    .collect();
                if simplified.iter().any(|f| *f == Formula::True) {
                    Formula::True
                } else if simplified.is_empty() {
                    Formula::False
                } else if simplified.len() == 1 {
                    simplified.into_iter().next().unwrap_or(Formula::False)
                } else {
                    Formula::Or(simplified)
                }
            }
            Formula::Implies(ante, cons) => {
                let ante_s = ante.simplify();
                let cons_s = cons.simplify();
                match (&ante_s, &cons_s) {
                    (Formula::False, _) => Formula::True,
                    (_, Formula::True) => Formula::True,
                    (Formula::True, _) => cons_s,
                    _ => Formula::Implies(Box::new(ante_s), Box::new(cons_s)),
                }
            }
            _ => self.clone(),
        }
    }
}

// =============================================================================
// Verification Conditions
// =============================================================================

/// Kind of verification condition
///
/// Categorizes VCs for reporting and prioritization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum VCKind {
    /// Function precondition check
    Precondition,
    /// Function postcondition check
    Postcondition,
    /// Loop invariant initialization
    LoopInvariantInit,
    /// Loop invariant preservation
    LoopInvariantPreserve,
    /// Loop invariant implies postcondition
    LoopInvariantExit,
    /// Array bounds check
    ArrayBounds,
    /// Refinement type constraint
    RefinementCheck,
    /// Null/None check for optional types
    NullCheck,
    /// Division by zero check
    DivisionByZero,
    /// Integer overflow check
    Overflow,
    /// Assertion verification
    Assertion,
    /// Termination (variant decreases)
    Termination,
    /// Composite body-safety condition: `P => wp(body, true)` — the
    /// conjunction of every obligation woven into the body's wp
    /// (call-site preconditions, division guards, bounds checks),
    /// discharged as ONE solver query with per-obligation blame via
    /// [`Formula::Labeled`]. The declared postcondition is NOT part
    /// of this VC — it is checked by whichever pipeline requested
    /// body-obligation generation.
    BodySafety,
    /// Custom/user-defined check
    Custom,
}

impl VCKind {
    /// Convert to ObligationKind for integration with context system
    pub fn to_obligation_kind(&self) -> ObligationKind {
        match self {
            VCKind::Precondition => ObligationKind::Precondition,
            VCKind::Postcondition => ObligationKind::Postcondition,
            VCKind::LoopInvariantInit
            | VCKind::LoopInvariantPreserve
            | VCKind::LoopInvariantExit => ObligationKind::LoopInvariant,
            VCKind::RefinementCheck => ObligationKind::RefinementConstraint,
            // Body safety aggregates call-site preconditions (its
            // dominant member); the per-obligation kinds live in the
            // generator's metadata table.
            VCKind::BodySafety => ObligationKind::Precondition,
            _ => ObligationKind::Custom,
        }
    }

    /// Get human-readable description
    pub fn description(&self) -> &'static str {
        match self {
            VCKind::Precondition => "precondition",
            VCKind::Postcondition => "postcondition",
            VCKind::LoopInvariantInit => "loop invariant initialization",
            VCKind::LoopInvariantPreserve => "loop invariant preservation",
            VCKind::LoopInvariantExit => "loop invariant exit condition",
            VCKind::ArrayBounds => "array bounds",
            VCKind::RefinementCheck => "refinement constraint",
            VCKind::NullCheck => "null check",
            VCKind::DivisionByZero => "division by zero",
            VCKind::Overflow => "integer overflow",
            VCKind::Assertion => "assertion",
            VCKind::Termination => "termination",
            VCKind::BodySafety => "body safety",
            VCKind::Custom => "custom check",
        }
    }
}

/// A verification condition to be checked
///
/// A logical formula to be checked by the SMT solver. If the negation is UNSAT,
/// the VC is valid and the corresponding safety property is proven.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct VerificationCondition {
    /// Unique identifier
    pub id: u64,
    /// The logical formula to verify
    pub formula: Formula,
    /// Source location where this VC originated
    pub source_location: SourceLocation,
    /// Kind of verification condition
    pub kind: VCKind,
    /// Human-readable description
    pub description: Text,
    /// Function name (if applicable)
    pub function_name: Maybe<Text>,
    /// Verification level required
    pub level: VerificationLevel,
    /// Whether this VC has been verified
    pub verified: bool,
    /// Verification result (if verified)
    pub result: Maybe<VCResult>,
}

/// Result of VC verification
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum VCResult {
    /// VC is valid (proven)
    Valid,
    /// VC is invalid with counterexample
    Invalid(CounterExample),
    /// Verification timed out
    Timeout,
    /// Unknown (solver couldn't determine)
    Unknown,
}

/// Discriminator for [`VCResult`] — zero-sized projection.
/// Sibling of `subsumption::SubsumptionResultKind` covering the
/// VC-generator side of the same Valid / Invalid / Timeout /
/// Unknown verification verdict taxonomy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum VCResultKind {
    Valid,
    Invalid,
    Timeout,
    Unknown,
}

/// Per-variant projection for [`VCResultKind`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VCResultKindMeta {
    /// Lower-snake-case wire form.
    pub name: &'static str,
    /// The verdict is *definite* (Valid + Invalid — the SMT
    /// backend reached a conclusion).
    pub is_definite: bool,
    /// The verdict is the *positive* answer (Valid singleton —
    /// VC proven).
    pub is_positive: bool,
    /// The variant carries a *counterexample* payload —
    /// Invalid singleton.
    pub carries_counterexample: bool,
    /// The variant indicates a *time-bound* failure (Timeout
    /// singleton) — distinct from Unknown which is solver-side
    /// indeterminacy.
    pub is_time_bound_failure: bool,
}

impl VCResultKind {
    /// All variants in declaration order.
    pub const ALL: &'static [Self] = &[
        Self::Valid,
        Self::Invalid,
        Self::Timeout,
        Self::Unknown,
    ];

    /// Static fact-pack.
    pub const fn meta(self) -> VCResultKindMeta {
        match self {
            VCResultKind::Valid => VCResultKindMeta {
                name: "valid",
                is_definite: true,
                is_positive: true,
                carries_counterexample: false,
                is_time_bound_failure: false,
            },
            VCResultKind::Invalid => VCResultKindMeta {
                name: "invalid",
                is_definite: true,
                is_positive: false,
                carries_counterexample: true,
                is_time_bound_failure: false,
            },
            VCResultKind::Timeout => VCResultKindMeta {
                name: "timeout",
                is_definite: false,
                is_positive: false,
                carries_counterexample: false,
                is_time_bound_failure: true,
            },
            VCResultKind::Unknown => VCResultKindMeta {
                name: "unknown",
                is_definite: false,
                is_positive: false,
                carries_counterexample: false,
                is_time_bound_failure: false,
            },
        }
    }
}

impl VCResult {
    /// Discriminator projection — strip the payload, keep tag.
    pub const fn kind(&self) -> VCResultKind {
        match self {
            VCResult::Valid => VCResultKind::Valid,
            VCResult::Invalid(_) => VCResultKind::Invalid,
            VCResult::Timeout => VCResultKind::Timeout,
            VCResult::Unknown => VCResultKind::Unknown,
        }
    }

    /// Returns the counterexample for the `Invalid` band.
    /// Decoupled from per-variant matching via
    /// `meta().carries_counterexample`.
    pub fn counterexample(&self) -> Option<&CounterExample> {
        match self {
            VCResult::Invalid(c) => Some(c),
            _ => None,
        }
    }
}

/// Counterexample for invalid VCs
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CounterExample {
    /// Variable assignments in the counterexample
    pub assignments: Map<Text, Text>,
    /// Human-readable explanation
    pub explanation: Text,
}

impl VerificationCondition {
    /// Create a new verification condition
    pub fn new(
        formula: Formula,
        source_location: SourceLocation,
        kind: VCKind,
        description: impl Into<Text>,
    ) -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        Self {
            id: NEXT_ID.fetch_add(1, Ordering::SeqCst),
            formula,
            source_location,
            kind,
            description: description.into(),
            function_name: Maybe::None,
            level: VerificationLevel::Static,
            verified: false,
            result: Maybe::None,
        }
    }

    /// Set the function name
    pub fn with_function(mut self, name: impl Into<Text>) -> Self {
        self.function_name = Maybe::Some(name.into());
        self
    }

    /// Set the verification level
    pub fn with_level(mut self, level: VerificationLevel) -> Self {
        self.level = level;
        self
    }

    /// Mark as verified with result
    pub fn verify(&mut self, result: VCResult) {
        self.verified = true;
        self.result = Maybe::Some(result);
    }

    /// Check if this VC was proven valid
    pub fn is_valid(&self) -> bool {
        matches!(&self.result, Maybe::Some(VCResult::Valid))
    }

    /// Get the formula for this verification condition
    ///
    /// Returns a reference to the formula that needs to be proven.
    /// This formula is used by the SMT verifier.
    pub fn to_formula(&self) -> Formula {
        self.formula.clone()
    }

    /// Get a reference to the formula
    pub fn formula(&self) -> &Formula {
        &self.formula
    }

    /// Get the SMT-LIB encoding of this VC
    ///
    /// Returns a complete SMT-LIB 2.6 script that can be sent to a solver.
    /// The formula is negated (for satisfiability checking) - if UNSAT,
    /// the VC is valid.
    pub fn to_smtlib(&self) -> Text {
        let mut output = Text::new();

        // Header
        output.push_str("; Verification Condition\n");
        output.push_str(&format!("; ID: {}\n", self.id));
        output.push_str(&format!("; Kind: {}\n", self.kind.description()));
        output.push_str(&format!("; Location: {}\n", self.source_location));
        output.push_str(&format!("; Description: {}\n", self.description));
        output.push_str("\n");

        // Logic declaration
        output.push_str("(set-logic ALL)\n");
        output.push_str("\n");

        // Variable declarations
        let free_vars = self.formula.free_variables();
        for var in free_vars.iter() {
            let sort = match &var.ty {
                Maybe::Some(ty) => ty.smtlib_sort(),
                Maybe::None => Text::from("Int"),
            };
            output.push_str(&format!("(declare-const {} {})\n", var.smtlib_name(), sort));
        }
        output.push_str("\n");

        // Assert negation of formula (for satisfiability check)
        // UNSAT => VC is valid
        output.push_str("; Assert negation - UNSAT means VC is valid\n");
        output.push_str(&format!("(assert (not {}))\n", self.formula.to_smtlib()));
        output.push_str("\n");

        // Check and get model
        output.push_str("(check-sat)\n");
        output.push_str("(get-model)\n");

        output
    }
}

// =============================================================================
// Symbol Table
// =============================================================================

/// Symbol table for VC generation
///
/// Tracks variable types, function signatures, and loop invariants
/// during VC generation.
#[derive(Debug, Clone, Default)]
pub struct SymbolTable {
    /// Variable types
    pub variables: Map<Text, VarType>,
    /// Function signatures (name -> (param_types, return_type, precondition, postcondition))
    pub functions: Map<Text, FunctionSignature>,
    /// Verified callee postconditions that may be assumed at call sites (T6049).
    /// Populated ONLY after the callee has been independently discharged.
    pub verified_postconditions: Map<Text, Formula>,
    /// Postconditions derived strictly from explicit `ensures` clauses and
    /// inline return refinements (matching `VerifyCommand::verify_function`),
    /// kept separate from unchecked attribute/contract-literal postconditions.
    pub clause_postconditions: Map<Text, Formula>,
    /// Top-level function names declared more than once in the module;
    /// callers must never assume contracts from an ambiguous duplicate name.
    pub ambiguous_functions: Set<Text>,
    /// Loop invariants (by loop ID)
    pub loop_invariants: Map<u64, Formula>,
    /// Current SSA versions for each variable
    pub ssa_versions: Map<Text, u64>,
    /// Array lengths: maps variable name to length expression (SMT)
    /// Populated from:
    /// - Array type declarations: [T; N] -> N
    /// - Refinement types: List<T>{len(it) == N}
    /// - Runtime len() calls tracked through assignments
    pub array_lengths: Map<Text, SmtExpr>,
    /// Inline refinement predicates on record-variant payload fields:
    /// `(variant_name, field_name) -> [(binder_name, predicate_expr)]`.
    /// Soundly assumed when pattern-matching a value of that variant constructor.
    pub variant_field_refinements: Map<(Text, Text), List<(Text, Expr)>>,
    /// Unambiguous module-wide method return sort: `Some(ty)` when every
    /// declared protocol/impl method with that name in the module returns `ty`,
    /// `None` on conflicting return sorts.
    pub method_return_sorts: Map<Text, Maybe<VarType>>,
    /// Declared record field AST types: `(record_name, field_name) -> field_ty`.
    pub record_field_types: Map<(Text, Text), verum_ast::Type>,
    /// Declared type parameter names for generic records: `record_name -> [T, ...]`.
    pub record_type_params: Map<Text, List<Text>>,
}

/// Function signature for VC generation
#[derive(Debug, Clone)]
pub struct FunctionSignature {
    /// Parameter names and types
    pub params: List<(Text, VarType)>,
    /// Return type
    pub return_type: VarType,
    /// Precondition formula
    pub precondition: Formula,
    /// Postcondition formula
    pub postcondition: Formula,
}

impl SymbolTable {
    /// Create a new symbol table
    pub fn new() -> Self {
        Self::default()
    }

    /// Add a variable
    pub fn add_variable(&mut self, name: impl Into<Text>, ty: VarType) {
        self.variables.insert(name.into(), ty);
    }

    /// Get variable type
    pub fn get_variable_type(&self, name: &str) -> Maybe<VarType> {
        match self.variables.get(&Text::from(name)) {
            Some(ty) => Maybe::Some(ty.clone()),
            None => Maybe::None,
        }
    }

    /// Get next SSA version for a variable
    pub fn next_ssa_version(&mut self, name: &str) -> u64 {
        let key = Text::from(name);
        let version = self.ssa_versions.get(&key).copied().unwrap_or(0);
        self.ssa_versions.insert(key, version + 1);
        version
    }

    /// Add a function signature
    pub fn add_function(&mut self, name: impl Into<Text>, sig: FunctionSignature) {
        self.functions.insert(name.into(), sig);
    }

    /// Get function signature
    pub fn get_function(&self, name: &str) -> Maybe<FunctionSignature> {
        match self.functions.get(&Text::from(name)) {
            Some(sig) => Maybe::Some(sig.clone()),
            None => Maybe::None,
        }
    }

    /// Record that `name`'s full extracted postcondition has been independently
    /// discharged and may be assumed at downstream call sites (T6049).
    /// Ambiguous duplicate declarations are never marked verified.
    pub fn mark_postcondition_verified(&mut self, name: &str) {
        let key = Text::from(name);
        if self.ambiguous_functions.contains(&key) {
            return;
        }
        if let Some(sig) = self.functions.get(&key)
            && sig.postcondition != Formula::True
        {
            self.verified_postconditions
                .insert(key, sig.postcondition.clone());
        }
    }

    /// Record that `name`'s clause/return-refinement postcondition (the exact
    /// set checked by `VerifyCommand::verify_function`) has been independently
    /// discharged (T6049). Unchecked `@ensures`/`@invariant`/`contract#`
    /// clauses are intentionally excluded.
    pub fn mark_clause_postcondition_verified(&mut self, name: &str) {
        let key = Text::from(name);
        if self.ambiguous_functions.contains(&key) {
            return;
        }
        if let Some(post) = self.clause_postconditions.get(&key)
            && *post != Formula::True
        {
            self.verified_postconditions.insert(key, post.clone());
        }
    }

    /// Return the independently verified postcondition formula for `name`, if any.
    pub fn verified_postcondition(&self, name: &str) -> Option<&Formula> {
        let key = Text::from(name);
        if self.ambiguous_functions.contains(&key) {
            return None;
        }
        self.verified_postconditions.get(&key)
    }

    /// Whether `name`'s postcondition has been independently verified.
    pub fn is_postcondition_verified(&self, name: &str) -> bool {
        self.verified_postcondition(name).is_some()
    }

    /// Whether `name` was declared more than once at module top level.
    pub fn is_ambiguous_function(&self, name: &str) -> bool {
        self.ambiguous_functions.contains(&Text::from(name))
    }

    /// Register a loop invariant
    pub fn add_loop_invariant(&mut self, loop_id: u64, invariant: Formula) {
        self.loop_invariants.insert(loop_id, invariant);
    }

    /// Add an array length binding
    ///
    /// Associates a variable name with its length expression for bounds checking.
    pub fn add_array_length(&mut self, name: impl Into<Text>, length: SmtExpr) {
        self.array_lengths.insert(name.into(), length);
    }

    /// Get the length expression for an array variable
    ///
    /// Returns the SMT expression representing the array's length if known.
    pub fn get_array_length(&self, name: &str) -> Maybe<SmtExpr> {
        match self.array_lengths.get(&Text::from(name)) {
            Some(len) => Maybe::Some(len.clone()),
            None => Maybe::None,
        }
    }
}

// =============================================================================
// VC Generator
// =============================================================================

/// How a loop body drives an assigned variable, for havoc entry
/// bounds: strictly-positive constant increments (`Grow`),
/// decrements (`Shrink`), or anything else (`Chaos` — full havoc,
/// no entry hypothesis).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HavocDir {
    Grow,
    Shrink,
    Chaos,
}

/// The quantification recipe for one loop's mutable state: fresh
/// bound stand-ins for every assigned variable, the rename pairs to
/// rewrite loop-scoped formulas onto the stand-ins, and the
/// entry-bound hypothesis contributed by monotonic variables.
#[derive(Debug, Clone)]
struct HavocPlan {
    bound: List<Variable>,
    renames: Vec<(Variable, Variable)>,
    entry_hypothesis: Formula,
}

impl HavocPlan {
    fn is_empty(&self) -> bool {
        self.bound.is_empty()
    }

    /// Rewrite `formula` onto the quantified stand-ins.
    fn apply(&self, formula: &Formula) -> Formula {
        let mut out = formula.clone();
        for (old, fresh) in &self.renames {
            out = out.substitute(old, &SmtExpr::Var(fresh.clone()));
        }
        out
    }
}

/// Metadata for one labeled obligation woven into a wp formula.
///
/// Indexed by the id carried in [`Formula::Labeled`]. Consumers use
/// it to turn a failing composite VC into per-obligation blame:
/// evaluate each labeled subformula in the counterexample model and
/// report the metadata of every one that evaluates to false.
#[derive(Debug, Clone)]
pub struct ObligationMeta {
    /// What kind of obligation this is (call-site precondition,
    /// division guard, bounds check, …)
    pub kind: VCKind,
    /// Human-readable description naming the obligation, e.g.
    /// `"call to 'divide' requires b != 0"`
    pub message: Text,
    /// Where in the source the obligation arose
    pub location: SourceLocation,
}

/// Source-level slice shape, including behind a reference or refinement.
/// Fixed-size arrays retain their own length authority.
pub fn slice_element(mut ty: &verum_ast::Type) -> Option<&verum_ast::Type> {
    use verum_ast::TypeKind;
    loop {
        match &ty.kind {
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. }
            | TypeKind::Refined { base: inner, .. } => ty = inner,
            TypeKind::Slice(element) => return Some(element),
            _ => return None,
        }
    }
}

/// Verification Condition Generator
///
/// Generates verification conditions from Verum AST using Dijkstra's weakest
/// precondition calculus. Converts function bodies to SSA, extracts contracts,
/// and produces VCs that are sent to the SMT solver for validation.
#[derive(Debug)]
pub struct VCGenerator {
    /// Generated verification conditions
    pub vcs: List<VerificationCondition>,
    /// Symbol table for type and function information
    pub symbol_table: SymbolTable,
    /// Metadata for every labeled obligation created by this
    /// generator, indexed by [`Formula::Labeled`] id.
    obligation_meta: Vec<ObligationMeta>,
    /// Fresh-name counter for otherwise-untranslatable expressions.
    /// Every unsupported expression MUST become a DISTINCT
    /// uninterpreted term: a shared `unknown()` constant would let
    /// the solver prove two unrelated unknown expressions equal —
    /// a false-`Proved` channel (T0657). `Cell` because translation
    /// helpers take `&self`.
    fresh_unknown: std::cell::Cell<u64>,
    /// Fresh-name counter for havoc stand-ins (`vc!iteration!3`), so nested
    /// loops over the same variable quantify distinct names.
    havoc_counter: std::cell::Cell<u64>,
    /// Current function being analyzed
    current_function: Maybe<Text>,
    /// Enclosing `Self` type when verifying a method inside an `implement`
    /// block or `protocol` declaration.
    current_self_type: Maybe<verum_ast::Type>,
    /// Generic parameters of the enclosing `implement<...>` / `protocol<...>`
    /// scope (for field/function bounds such as `T: RealField`).
    owner_generics: List<verum_ast::ty::GenericParam>,
    /// Type parameters in the active function/owner scope whose algebraic
    /// bounds denote real/field carriers (`RealField` / `Field`), so protocol
    /// `/` on them is never confused with trapping integer `/`.
    real_type_params: Set<Text>,
    /// Declared AST types of parameters and `self` in the active function
    /// (for accurate field/index/method float type recognition).
    param_ast_types: Map<Text, verum_ast::Type>,
    /// Precondition of the function currently under VC generation.
    ///
    /// Hoare triple: `{P} body {Q}` says "if `P` holds before `body`,
    /// then `Q` holds after". Concretely, **every** VC generated
    /// inside the body must be discharged *under the assumption that
    /// `P` holds*. The main correctness VC is wrapped at line 1442
    /// (`P => wp(body, Q)`), but intermediate VCs (callee
    /// preconditions, array bounds checks, division-by-zero,
    /// invariant preservation, …) were previously pushed directly
    /// — i.e. the SMT solver received them WITHOUT the caller's `P`
    /// in scope. Result: `fn caller(x: Int{>0}) { helper(x) }`
    /// failed verification because the call-site VC asked SMT to
    /// prove `x > 0` from no premises. Sound (rejects valid code) but
    /// pessimistic — the master-audit (D-2) ranked this CRITICAL for
    /// any non-trivial `requires`/`ensures` use.
    ///
    /// `push_vc` consults this field and wraps every pushed VC in
    /// `precondition => vc.formula` whenever it's set. Cleared by
    /// `generate_vcs` after function processing.
    current_precondition: Maybe<Formula>,
    /// Next loop ID
    next_loop_id: u64,
    /// Source file for locations
    pub source_file: Text,
    /// `@verify(thorough)` contract: termination obligations are
    /// MANDATORY (`grammar/verum.ebnf:478-479`). When set, a loop
    /// form that declares no `decreases` measure yields a *failing*
    /// Termination VC naming the rule — absence is an error, not
    /// silence. Range-`for` loops are exempt: their iteration count
    /// is structurally bounded by the range itself. (T0671)
    termination_required: bool,
    /// Callee names encountered at call sites whose postconditions were
    /// withheld because those callees had not been independently discharged (T6049).
    unverified_postcondition_calls: Set<Text>,
    /// Active function's return postcondition (used by `ExprKind::Return`
    /// instead of fallthrough sequential `postcondition`).
    current_return_postcondition: Formula,
}

/// Internal SMT symbols use a prefix outside the Verum identifier alphabet.
/// Diagnostics can exclude them without hiding user variables like __vc_input.
pub const GENERATED_SYMBOL_PREFIX: &str = "vc!";

/// Unqualified names from a locally declared callee's contract belong to
/// the module, never the caller's stack frame. The compiler resolves these
/// against that same module's constants after body VC generation.
pub const CONTRACT_EXTERNAL_PREFIX: &str = "vc!external!";

fn protect_contract_externals(
    mut formula: Formula,
    function: &FunctionDecl,
    params: &[(Text, VarType)],
    postcondition: bool,
) -> Formula {
    for var in formula.free_variables() {
        if var.version.is_some()
            || var.name.starts_with(GENERATED_SYMBOL_PREFIX)
            || (postcondition && var == Variable::result())
            || params.iter().any(|(name, _)| name == &var.name)
        {
            continue;
        }
        // A nested parameter binding has no direct argument slot. Never
        // resolve it as a module constant or assume its postcondition.
        if function.params.iter().any(|param| {
            matches!(&param.kind, verum_ast::decl::FunctionParamKind::Regular { pattern, .. }
                if pattern.binds_name(var.name.as_str()))
        }) {
            if postcondition {
                return Formula::True;
            }
            let mut unbound = var.clone();
            unbound.name = format!("{GENERATED_SYMBOL_PREFIX}pattern!{}", var.name).into();
            formula = formula.substitute(&var, &SmtExpr::Var(unbound));
            continue;
        }
        let mut external = var.clone();
        external.name = format!("{CONTRACT_EXTERNAL_PREFIX}{}", var.name).into();
        formula = formula.substitute(&var, &SmtExpr::Var(external));
    }
    formula
}

impl VCGenerator {
    /// Create a new VC generator
    pub fn new() -> Self {
        Self {
            vcs: List::new(),
            symbol_table: SymbolTable::new(),
            obligation_meta: Vec::new(),
            fresh_unknown: std::cell::Cell::new(0),
            havoc_counter: std::cell::Cell::new(0),
            current_function: Maybe::None,
            current_self_type: Maybe::None,
            owner_generics: List::new(),
            real_type_params: Set::new(),
            param_ast_types: Map::new(),
            current_precondition: Maybe::None,
            next_loop_id: 0,
            source_file: Text::from("<unknown>"),
            termination_required: false,
            unverified_postcondition_calls: Set::new(),
            current_return_postcondition: Formula::True,
        }
    }

    /// Record the enclosing `Self` type when generating body obligations for
    /// a method inside an `implement` block or `protocol` declaration.
    pub fn with_self_type(mut self, self_ty: Option<&verum_ast::Type>) -> Self {
        self.current_self_type = self_ty.cloned();
        self
    }

    /// Record enclosing `implement<...>` / `protocol<...>` generic parameters
    /// so method-body type inference sees enclosing trait/field bounds.
    pub fn with_owner_generics(mut self, generics: &[verum_ast::ty::GenericParam]) -> Self {
        self.owner_generics = generics.iter().cloned().collect();
        self
    }

    /// Callees whose postconditions were withheld during VC generation because
    /// they were not yet independently verified (T6049).
    pub fn unverified_postcondition_calls(&self) -> &Set<Text> {
        &self.unverified_postcondition_calls
    }

    /// Create with a source file name
    pub fn with_source_file(mut self, file: impl Into<Text>) -> Self {
        self.source_file = file.into();
        self
    }

    /// Seed the symbol table (typically one built by
    /// [`VCGenerator::build_module_contract_table`] so call-site
    /// precondition obligations know every sibling's contract).
    pub fn with_symbol_table(mut self, table: SymbolTable) -> Self {
        self.symbol_table = table;
        self
    }

    /// Metadata for a labeled obligation, by [`Formula::Labeled`] id.
    pub fn obligation_meta(&self, id: u64) -> Option<&ObligationMeta> {
        self.obligation_meta.get(id as usize)
    }

    /// Wrap `formula` as a labeled obligation, recording its blame
    /// metadata. The returned formula is semantically identical to
    /// the input; the label lets a failing composite VC name this
    /// exact obligation.
    fn label_obligation(
        &mut self,
        kind: VCKind,
        message: impl Into<Text>,
        span: Span,
        formula: Formula,
    ) -> Formula {
        let id = self.obligation_meta.len() as u64;
        self.obligation_meta.push(ObligationMeta {
            kind,
            message: message.into(),
            location: SourceLocation::from_span(span, self.source_file.clone()),
        });
        Formula::Labeled(id, Box::new(formula))
    }

    /// A fresh uninterpreted nullary term for an expression the
    /// translator cannot model. Distinct per call site — see the
    /// `fresh_unknown` field for why sharing one name is unsound.
    fn fresh_unknown_term(&self) -> SmtExpr {
        let n = self.fresh_unknown.get();
        self.fresh_unknown.set(n + 1);
        SmtExpr::Apply(Text::from(format!("{GENERATED_SYMBOL_PREFIX}unknown!{n}")), List::new())
    }

    /// Make termination obligations mandatory (the `@verify(thorough)`
    /// contract): every non-structurally-bounded loop must carry a
    /// `decreases` measure, and a missing measure is a failing
    /// Termination VC rather than silence. (T0671)
    pub fn with_mandatory_termination(mut self, on: bool) -> Self {
        self.termination_required = on;
        self
    }

    /// The failing Termination VC for a loop that declares no
    /// `decreases` measure while termination obligations are
    /// mandatory. `Formula::False` is unprovable by construction, so
    /// the obligation fails through every backend with this message
    /// as the actionable diagnostic.
    fn push_missing_measure_vc(&mut self, span: Span, loop_form: &str) {
        let vc = VerificationCondition::new(
            Formula::False,
            SourceLocation::from_span(span, self.source_file.clone()),
            VCKind::Termination,
            format!(
                "{} declares no `decreases` measure — termination obligations are mandatory under @verify(thorough)",
                loop_form
            ),
        );
        self.push_vc(vc);
    }

    /// Generate verification conditions for a function
    ///
    /// VC generation rule for functions:
    ///  VC(f) = forall params. Precondition => wp(body, Postcondition)
    /// The wp is computed backwards from the postcondition through the function body.
    pub fn generate_vcs(&mut self, func: &FunctionDecl) -> List<VerificationCondition> {
        self.generate_vcs_inner(func, None)
    }

    /// Generate ONLY the body-obligation conditions for a function:
    /// the main VC becomes `P => wp(body, true)` (kind
    /// [`VCKind::BodySafety`]) — carrying every woven obligation
    /// (call-site preconditions, division guards, bounds checks) —
    /// plus the side-channel loop family. The declared postcondition
    /// is deliberately excluded: callers of this entry point (the
    /// `verum verify` pipeline) discharge `ensures` through the
    /// richer `verum_smt` translator and must not have this
    /// coarser translation second-guess it.
    pub fn generate_body_obligation_vcs(
        &mut self,
        func: &FunctionDecl,
    ) -> List<VerificationCondition> {
        self.generate_vcs_inner(func, Some(Formula::True))
    }

    fn generate_vcs_inner(
        &mut self,
        func: &FunctionDecl,
        post_override: Option<Formula>,
    ) -> List<VerificationCondition> {
        let func_name = func.name.as_str();
        self.current_function = Maybe::Some(Text::from(func_name));
        self.real_type_params.clear();
        self.param_ast_types.clear();

        // Collect type-parameter bounds from enclosing owner generics, function
        // generics, and `where` clauses:
        //  1) `T: RealField` / `T: Field` => non-integer field carrier (protocol `/`)
        //  2) `F: fn(...) -> Float`       => callable parameter returning `VarType::Real`
        let mut fn_type_param_returns: Map<Text, VarType> = Map::new();
        let owner_generics_snapshot = self.owner_generics.clone();
        let mut record_bounds = |param_name: &str, bounds: &[verum_ast::ty::TypeBound]| {
            for bound in bounds {
                match &bound.kind {
                    verum_ast::ty::TypeBoundKind::Protocol(path) => {
                        let last = path.segments.last().map(path_segment_to_str).unwrap_or("");
                        if matches!(last, "RealField" | "Field" | "AutodiffScalar") {
                            self.real_type_params.insert(Text::from(param_name));
                        }
                    }
                    verum_ast::ty::TypeBoundKind::GenericProtocol(ty)
                    | verum_ast::ty::TypeBoundKind::Equality(ty)
                    | verum_ast::ty::TypeBoundKind::Callable(ty) => {
                        let fn_ret = match &ty.kind {
                            verum_ast::ty::TypeKind::Function { return_type, .. } => {
                                Some(return_type.as_ref())
                            }
                            _ => None,
                        };
                        if let Some(return_type) = fn_ret
                            && matches!(self.translate_type(return_type), VarType::Real)
                        {
                            fn_type_param_returns.insert(Text::from(param_name), VarType::Real);
                        }
                    }
                    _ => {}
                }
            }
        };
        for gp in owner_generics_snapshot.iter().chain(func.generics.iter()) {
            if let verum_ast::ty::GenericParamKind::Type { name, bounds, .. } = &gp.kind {
                record_bounds(name.as_str(), bounds.as_slice());
            }
        }
        if let Maybe::Some(wc) = &func.generic_where_clause {
            for pred in wc.predicates.iter() {
                if let verum_ast::ty::WherePredicateKind::Type { ty, bounds } = &pred.kind
                    && let verum_ast::ty::TypeKind::Path(p) = &ty.kind
                    && let Some(id) = p.as_ident()
                {
                    record_bounds(id.as_str(), bounds.as_slice());
                }
            }
        }
        if let Maybe::Some(st) = self.current_self_type.clone() {
            self.param_ast_types.insert(Text::from("self"), st.clone());
            if let verum_ast::ty::TypeKind::Path(p) = &st.kind
                && let Some(id) = p.as_ident()
                && matches!(id.as_str(), "RealField" | "Field")
            {
                self.real_type_params.insert(Text::from("Self"));
                self.real_type_params.insert(Text::from("self"));
                self.symbol_table.add_variable("self", VarType::Real);
            } else {
                let st_var = self.translate_type(&st);
                self.symbol_table.add_variable("self", st_var);
            }
        }

        // A slice length is symbolic, but is still a bound. Use the same
        // term as an explicit `s.len()` in a contract or a range.
        let mut lengths = List::new();
        for param in func.params.iter() {
            if let verum_ast::decl::FunctionParamKind::Regular { pattern, ty, .. } = &param.kind
                && let PatternKind::Ident { name, .. } = &pattern.kind
            {
                self.param_ast_types.insert(name.name.clone(), ty.clone());
                let is_real_param = self.is_real_ast_type(ty);
                let var_ty = if is_real_param {
                    VarType::Real
                } else {
                    self.translate_type(ty)
                };
                if slice_element(ty).is_some() {
                    let input = SmtExpr::Var(Variable::typed(name.as_str(), var_ty.clone()));
                    let length = SmtExpr::UnOp(SmtUnOp::Len, verum_common::Heap::new(input.clone()));
                    lengths.push(Formula::ge(length.clone(), SmtExpr::int(0)));
                    if let Some(elem_ty) = slice_element(ty)
                        && Self::is_unsigned_int_type(elem_ty)
                    {
                        let idx_var = Variable::typed(
                            format!("{GENERATED_SYMBOL_PREFIX}u_idx!{}", name.as_str()),
                            VarType::Int,
                        );
                        let idx_expr = SmtExpr::Var(idx_var.clone());
                        let elem_select =
                            SmtExpr::Select(Box::new(input), Box::new(idx_expr.clone()));
                        lengths.push(Formula::Forall(
                            vec![idx_var].into(),
                            Box::new(Formula::implies(
                                Formula::and([
                                    Formula::ge(idx_expr.clone(), SmtExpr::int(0)),
                                    Formula::lt(idx_expr, length.clone()),
                                ]),
                                Formula::ge(elem_select, SmtExpr::int(0)),
                            )),
                        ));
                    }
                    self.symbol_table.add_array_length(name.as_str(), length);
                }
                if Self::is_unsigned_int_type(ty) {
                    lengths.push(Formula::ge(
                        SmtExpr::Var(Variable::typed(name.as_str(), VarType::Int)),
                        SmtExpr::int(0),
                    ));
                }
                self.symbol_table.add_variable(name.as_str(), var_ty);

                // Seed callable parameters returning Float (`f: F where F: fn(...) -> Float`
                // or `f: fn(...) -> Float`) so `let y = f(x);` infers `VarType::Real`.
                let callable_returns_real = match &ty.kind {
                    verum_ast::ty::TypeKind::Function { return_type, .. } => {
                        matches!(self.translate_type(return_type), VarType::Real)
                            || self.is_real_ast_type(return_type)
                    }
                    verum_ast::ty::TypeKind::Path(p) => p
                        .as_ident()
                        .and_then(|id| fn_type_param_returns.get(&id.name))
                        .is_some_and(|rt| matches!(rt, VarType::Real)),
                    _ => false,
                };
                if callable_returns_real {
                    self.symbol_table.add_function(
                        name.name.clone(),
                        FunctionSignature {
                            params: List::new(),
                            return_type: VarType::Real,
                            precondition: Formula::True,
                            postcondition: Formula::True,
                        },
                    );
                }

                // Extract array length from type if available
                if let Some(length) = self.extract_type_length(ty) {
                    self.symbol_table.add_array_length(name.as_str(), length);
                }
            }
        }

        // Get precondition and postcondition (from attributes or defaults)
        let (mut precondition, extracted_postcondition) = self.extract_contract(func);
        if !lengths.is_empty() {
            lengths.push(precondition);
            precondition = Formula::and(lengths);
        }
        let body_safety_only = post_override.is_some();
        let postcondition = post_override.unwrap_or(extracted_postcondition);

        // Arm the body-context precondition so every intermediate VC
        // pushed during wp generation (callee preconditions, bounds
        // checks, division-by-zero, invariant preservation, …) gets
        // wrapped in `precondition => vc`. Closes the Hoare triple
        // properly: the body verifies its obligations *under* the
        // assumption that the caller honoured the precondition.
        self.current_precondition = Maybe::Some(precondition.clone());
        let saved_return_postcondition =
            std::mem::replace(&mut self.current_return_postcondition, postcondition.clone());

        // A function-level `@verify(thorough)` / `@verify(certified)`
        // makes termination obligations mandatory for THIS function's
        // loops regardless of generator configuration — the attribute
        // is the author's per-item strictness contract. (T0671)
        let saved_termination_required = self.termination_required;
        if Self::declares_mandatory_termination(func) {
            self.termination_required = true;
        }

        // Generate VC for function body if present
        if let Some(body) = &func.body {
            let body_wp = match body {
                verum_ast::decl::FunctionBody::Block(block) => {
                    // Forward environment scan first — wp folds
                    // backwards, and obligations deep in the body
                    // need the let bindings' sorts and lengths.
                    self.preseed_symbol_table(block);
                    self.wp_block(block, &postcondition)
                }
                verum_ast::decl::FunctionBody::Expr(expr) => {
                    // For expression body, treat as return expr
                    self.wp_return(Some(expr), &postcondition)
                }
            };

            // Main function VC: Precondition => wp(body, Postcondition)
            // Pushed with `vcs.push` directly — the implication is
            // already explicit, no double-wrap needed.
            let main_formula = Formula::implies(precondition.clone(), body_wp.simplify()).simplify();
            let (main_kind, main_desc) = if body_safety_only {
                (
                    VCKind::BodySafety,
                    format!("Function '{}' body obligations", func_name),
                )
            } else {
                (
                    VCKind::Postcondition,
                    format!("Function '{}' postcondition", func_name),
                )
            };
            // An obligation-free body simplifies to True — skip the
            // trivial VC so obligation-less functions cost no solver
            // round.
            if !(body_safety_only && main_formula == Formula::True) {
                let main_vc = VerificationCondition::new(
                    main_formula,
                    SourceLocation::from_span(func.span, self.source_file.clone()),
                    main_kind,
                    main_desc,
                )
                .with_function(func_name);

                self.vcs.push(main_vc);
            }
        }

        // Drop the body-context precondition so subsequent functions
        // don't inherit a stale obligation.
        self.current_precondition = Maybe::None;
        self.current_function = Maybe::None;
        self.current_return_postcondition = saved_return_postcondition;
        self.termination_required = saved_termination_required;
        self.vcs.clone()
    }

    /// Whether the function's own attributes demand mandatory
    /// termination obligations: `@verify(thorough)` or
    /// `@verify(certified)` (both sit at-or-above `thorough` on the
    /// strategy ladder, whose documented contract is "formal +
    /// mandatory invariant / frame / termination obligations").
    fn declares_mandatory_termination(func: &FunctionDecl) -> bool {
        Self::attrs_demand_mandatory_termination(&func.attributes)
    }

    /// Attribute-level half of [`Self::declares_mandatory_termination`],
    /// split out so the strategy-name scan is testable without
    /// constructing a full `FunctionDecl`.
    fn attrs_demand_mandatory_termination(
        attrs: &verum_common::List<verum_ast::attr::Attribute>,
    ) -> bool {
        attrs.iter().any(|attr| {
            attr.name.as_str() == "verify"
                && attr.args.as_ref().is_some_and(|args| {
                    args.iter().any(|arg| match &arg.kind {
                        ExprKind::Path(path) => path.segments.first().is_some_and(|seg| {
                            let name = path_segment_to_str(seg);
                            name == "thorough" || name == "certified"
                        }),
                        _ => false,
                    })
                })
        })
    }

    /// Weakest precondition for a block
    ///
    /// wp(S1; S2; ...; Sn, Q) = wp(S1, wp(S2, ..., wp(Sn, Q)))
    pub fn wp_block(&mut self, block: &Block, postcondition: &Formula) -> Formula {
        let mut current_post = postcondition.clone();

        // The trailing expression executes LAST, so in a backwards
        // wp computation it must be folded FIRST — before the
        // statements above it. The pre-fix order folded the
        // statements first, which applied every `let` substitution
        // to Q alone and left the tail's own formulas (its woven
        // obligations, its result binding) outside their scope:
        // `let d = 5; divide(a, d)` kept `d` free in the call's
        // precondition obligation and failed a trivially-safe
        // call (T0657).
        if let Some(expr) = &block.expr {
            current_post = if matches!(
                &expr.kind,
                ExprKind::If { .. }
                    | ExprKind::Match { .. }
                    | ExprKind::While { .. }
                    | ExprKind::For { .. }
                    | ExprKind::Loop { .. }
                    | ExprKind::Return(_)
                    | ExprKind::Block(_)
            ) {
                self.wp_expr(expr, &current_post)
            } else {
                self.wp_return(Some(expr), &current_post)
            };
        }

        // Then the statements, in reverse order.
        let stmts: Vec<_> = block.stmts.iter().collect();
        for stmt in stmts.iter().rev() {
            current_post = self.wp_stmt(stmt, &current_post);
        }

        current_post
    }

    /// Weakest precondition for a statement
    pub fn wp_stmt(&mut self, stmt: &Stmt, postcondition: &Formula) -> Formula {
        match &stmt.kind {
            StmtKind::Empty => {
                // wp(skip, Q) = Q
                postcondition.clone()
            }
            StmtKind::Let { pattern, ty, value } => {
                // wp(let x = e, Q) = Q[x/e]
                // Also track array lengths for bounds checking

                // Track array length from type annotation if available
                if let PatternKind::Ident { name, .. } = &pattern.kind {
                    if let Some(ty) = ty {
                        if let Some(length) = self.extract_type_length(ty) {
                            self.symbol_table.add_array_length(name.as_str(), length);
                        }
                        // Record the declared sort so later reads of
                        // this binding translate with the right Z3
                        // sort (arrays select, booleans stay Bool).
                        let var_ty = self.translate_type(ty);
                        self.symbol_table.add_variable(name.as_str(), var_ty);
                    }
                    // Also track length from initializer expression if it's an array literal
                    if let Some(val_expr) = value {
                        if let Some(length) = self.extract_array_literal_length(val_expr) {
                            self.symbol_table.add_array_length(name.as_str(), length);
                        }
                    }
                }

                if let Some(val_expr) = value {
                    // Obligations of evaluating the initializer are
                    // woven in as conjuncts so enclosing
                    // substitutions and branch guards carry their
                    // context (T0657); the callee's postcondition —
                    // when the initializer is a contracted call —
                    // becomes a hypothesis for the rest of the
                    // block (modular reasoning).
                    let obligations = self.obligations_expr(val_expr);
                    let substituted = self.wp_assignment(pattern, val_expr, postcondition);
                    let with_knowledge = match self.call_contract(val_expr) {
                        Some((_, post_knowledge)) if post_knowledge != Formula::True => {
                            Formula::implies(post_knowledge, substituted)
                        }
                        _ => substituted,
                    };
                    Formula::and([obligations, with_knowledge])
                } else {
                    postcondition.clone()
                }
            }
            StmtKind::LetElse {
                pattern,
                value,
                else_block,
                ..
            } => {
                // wp(let pat = e else { div }, Q) = (matches(e, pat) => Q[pat/e]) && (!matches(e, pat) => wp(else_block, false))
                let obligations = self.obligations_expr(value);
                let smt_value = self.translate_expr(value);
                let match_cond = self.pattern_match_condition(pattern, &smt_value);
                let q_subst = self.wp_assignment(pattern, value, postcondition);
                let else_wp = self.wp_block(else_block, &Formula::False);

                Formula::and([
                    obligations,
                    Formula::implies(match_cond.clone(), q_subst),
                    Formula::implies(Formula::not(match_cond), else_wp),
                ])
            }
            StmtKind::Expr { expr, .. } => self.wp_expr(expr, postcondition),
            StmtKind::Item(_) => {
                // Items don't affect wp
                postcondition.clone()
            }
            StmtKind::Defer(expr) => {
                // Defer statements need special handling for cleanup
                // For now, assume they don't affect postcondition
                self.wp_expr(expr, postcondition)
            }
            StmtKind::Errdefer(_expr) => {
                // Errdefer registers a cleanup that runs ONLY on the
                // error exit path. On the normal path it is a no-op,
                // so the precondition just propagates the postcondition
                // unchanged.
                //

                // Pre-fix this called `wp_expr(expr, postcondition)` —
                // the semantics of `defer` (always runs) — which
                // wrongly threaded the cleanup's effects through every
                // normal exit. Same defect as in
                // `verum_smt::wp_calculus` (fixed in fc02bfc9).
                //

                // Error-path WP modeling — what postcondition the
                // cleanup must establish IF the function exits
                // abnormally — is a separate phase needing split
                // normal/error path tracking; not modeled here.
                postcondition.clone()
            }
            StmtKind::Provide { .. } => {
                // Context provision doesn't affect wp directly
                postcondition.clone()
            }
            StmtKind::ProvideScope { block, .. } => {
                // Block-scoped provide: wp(provide _ = _ in { block }, Q) = wp(block, Q)
                self.wp_expr(block, postcondition)
            }
        }
    }

    /// Weakest precondition for assignment
    ///
    /// wp(x := e, Q) = Q[x/e]
    fn wp_assignment(
        &mut self,
        pattern: &Pattern,
        value: &Expr,
        postcondition: &Formula,
    ) -> Formula {
        match &pattern.kind {
            PatternKind::Ident { name, .. } => {
                let var = Variable::new(name.as_str());
                let smt_value = self.translate_expr(value);
                postcondition.substitute(&var, &smt_value)
            }
            PatternKind::Tuple(patterns) => {
                // For tuple patterns, substitute each element
                let mut result = postcondition.clone();
                if let ExprKind::Tuple(exprs) = &value.kind {
                    for (pat, expr) in patterns.iter().zip(exprs.iter()) {
                        result = self.wp_assignment(pat, expr, &result);
                    }
                }
                result
            }
            PatternKind::Wildcard => {
                // Wildcard doesn't bind, no substitution
                postcondition.clone()
            }
            _ => {
                // Other patterns: no substitution for now
                postcondition.clone()
            }
        }
    }

    /// The contract consequences of a direct call expression:
    /// `(labeled precondition obligation, postcondition knowledge)`.
    ///
    /// Substitutes the actual arguments for the callee's parameter
    /// names in both formulas; the postcondition's `result` binds to
    /// the uninterpreted application `callee(args…)` so downstream
    /// facts about the call's value line up with how
    /// `translate_expr` renders the same call. Returns `None` when
    /// the callee is unknown to the symbol table or the expression
    /// is not a plain-path call.
    fn call_contract(&mut self, expr: &Expr) -> Option<(Maybe<Formula>, Formula)> {
        let ExprKind::Call { func, args, .. } = &expr.kind else {
            return None;
        };
        let ExprKind::Path(path) = &func.kind else {
            return None;
        };
        let func_name = path
            .segments
            .iter()
            .map(path_segment_to_str)
            .collect::<List<_>>()
            .join(".");
        if self.symbol_table.is_ambiguous_function(func_name.as_str()) {
            return None;
        }
        let Maybe::Some(sig) = self.symbol_table.get_function(func_name.as_str()) else {
            return None;
        };

        let args_smt: List<SmtExpr> = args.iter().map(|a| self.translate_expr(a)).collect();
        let instantiate = |formula: &Formula, result: Option<&SmtExpr>| -> Formula {
            // Simultaneous substitution: a caller's argument may name any
            // formal, including a later one. Stage *all* callee slots in a
            // namespace inaccessible to the caller before inserting terms.
            // The substitution engine handles inner let/quantifier binders.
            let slot = |i| Variable::new(format!("{GENERATED_SYMBOL_PREFIX}argument!{i}"));
            let mut out = formula.clone();
            if result.is_some() {
                out = out.substitute(&Variable::result(), &SmtExpr::Var(slot(sig.params.len())));
            }
            for (i, (name, _)) in sig.params.iter().enumerate() {
                out = out.substitute(&Variable::new(name.clone()), &SmtExpr::Var(slot(i)));
            }
            for (i, arg) in args_smt.iter().take(sig.params.len()).enumerate() {
                out = out.substitute(&slot(i), arg);
            }
            if let Some(term) = result {
                out = out.substitute(&slot(sig.params.len()), term);
            }
            out
        };

        let pre_obligation = if sig.precondition == Formula::True {
            Maybe::None
        } else {
            // Fold statically-known array lengths AFTER argument
            // substitution: `requires len(arr) >= 3` called with a
            // 5-element local becomes the decidable `5 >= 3`.
            let pre_subst = self.fold_known_lengths(&instantiate(&sig.precondition, None));
            Maybe::Some(self.label_obligation(
                VCKind::Precondition,
                format!(
                    "call to '{}' requires {}",
                    func_name,
                    sig.precondition.to_source_notation()
                ),
                expr.span,
                pre_subst,
            ))
        };

        let post_knowledge = match self
            .symbol_table
            .verified_postcondition(func_name.as_str())
            .cloned()
        {
            Some(verified_post) if verified_post != Formula::True => {
                let call_term = SmtExpr::Apply(func_name.clone(), args_smt.iter().cloned().collect());
                self.fold_known_lengths(&instantiate(&verified_post, Some(&call_term)))
            }
            _ => {
                if sig.postcondition != Formula::True {
                    self.unverified_postcondition_calls.insert(func_name.clone());
                }
                Formula::True
            }
        };

        Some((pre_obligation, post_knowledge))
    }

    /// The safety obligations of *evaluating* `expr`, as one formula.
    ///
    /// This is the value-position half of the wp calculus: for every
    /// subexpression it conjoins the labeled obligations its
    /// evaluation incurs — call-site preconditions, division/modulo
    /// guards, index bounds — respecting evaluation guards
    /// (short-circuit `&&`/`||`, `if`/`match` branch conditions
    /// scope the obligations of the code they guard).
    ///
    /// Contract: every expression form either appears here or is a
    /// statement form handled by `wp_expr` — a subexpression must be
    /// walked by exactly one of the two. Forms whose obligations are
    /// not yet modeled (closure bodies, comprehensions) contribute
    /// `True` — the same as before this walk existed; extending them
    /// tightens the net further.
    fn obligations_expr(&mut self, expr: &Expr) -> Formula {
        match &expr.kind {
            ExprKind::Literal(_) | ExprKind::Path(_) => Formula::True,

            ExprKind::Binary { op, left, right } => {
                let left_obl = self.obligations_expr(left);
                match op {
                    // Short-circuit: the right operand only
                    // evaluates when the left permits it.
                    BinOp::And => {
                        let guard = self.translate_expr_to_formula(left);
                        let right_obl = self.obligations_expr(right);
                        Formula::and([left_obl, Formula::implies(guard, right_obl)])
                    }
                    BinOp::Or => {
                        let guard = self.translate_expr_to_formula(left);
                        let right_obl = self.obligations_expr(right);
                        Formula::and([
                            left_obl,
                            Formula::implies(Formula::not(guard), right_obl),
                        ])
                    }
                    BinOp::Div | BinOp::Rem | BinOp::DivAssign | BinOp::RemAssign => {
                        let right_obl = self.obligations_expr(right);
                        let divisor = self.translate_expr(right);
                        // IEEE-754 floating-point division (`/`) is total (yields
                        // ±Inf/NaN and never traps). Only integer/unknown-sort
                        // division and remainder carry a runtime trap guard.
                        let is_ieee_float_div = matches!(op, BinOp::Div | BinOp::DivAssign)
                            && (self.is_real_ast_expr(left, 0)
                                || self.is_real_ast_expr(right, 0)
                                || Self::is_real_smt_expr(&divisor, 0));
                        if is_ieee_float_div {
                            Formula::and([left_obl, right_obl])
                        } else {
                            let guard = self.label_obligation(
                                VCKind::DivisionByZero,
                                "divisor is non-zero",
                                expr.span,
                                Formula::Ne(Box::new(divisor), Box::new(SmtExpr::int(0))),
                            );
                            Formula::and([left_obl, right_obl, guard])
                        }
                    }
                    _ => Formula::and([left_obl, self.obligations_expr(right)]),
                }
            }

            ExprKind::Unary { expr: inner, .. }
            | ExprKind::Paren(inner)
            | ExprKind::Field { expr: inner, .. }
            | ExprKind::OptionalChain { expr: inner, .. }
            | ExprKind::TupleIndex { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. }
            | ExprKind::Try(inner)
            | ExprKind::Throw(inner)
            | ExprKind::Yield(inner)
            | ExprKind::Typeof(inner)
            | ExprKind::Await(inner)
            | ExprKind::NamedArg { value: inner, .. } => self.obligations_expr(inner),

            ExprKind::Call { args, .. } => {
                let mut parts: Vec<Formula> =
                    args.iter().map(|a| self.obligations_expr(a)).collect();
                if let Some((pre, _)) = self.call_contract(expr) {
                    if let Maybe::Some(obl) = pre {
                        parts.push(obl);
                    }
                }
                Formula::and(parts)
            }

            ExprKind::MethodCall { receiver, args, .. } => {
                let mut parts = vec![self.obligations_expr(receiver)];
                for a in args.iter() {
                    parts.push(self.obligations_expr(a));
                }
                Formula::and(parts)
            }

            ExprKind::Index { expr: arr_expr, index } => {
                let mut parts = vec![self.obligations_expr(arr_expr)];
                // Bounds obligations fire only against a KNOWN
                // length — see `known_array_length` for why an
                // uninterpreted `len(arr)` obligation would be
                // unprovable noise on every unrefined `List` index.
                let known_length = self.known_array_length(arr_expr);
                match &index.kind {
                    ExprKind::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        if let Some(s) = start {
                            parts.push(self.obligations_expr(s));
                        }
                        if let Some(e) = end {
                            parts.push(self.obligations_expr(e));
                        }
                        if let Some(length_expr) = known_length {
                            let start_smt = match start {
                                Some(s) => self.translate_expr(s),
                                None => SmtExpr::int(0),
                            };
                            let end_smt = match end {
                                Some(e) => self.translate_expr(e),
                                None => length_expr.clone(),
                            };
                            let mut bounds = vec![
                                Formula::ge(start_smt.clone(), SmtExpr::int(0)),
                                Formula::le(start_smt, end_smt.clone()),
                            ];
                            if *inclusive {
                                bounds.push(Formula::lt(end_smt, length_expr));
                            } else {
                                bounds.push(Formula::le(end_smt, length_expr));
                            }
                            parts.push(self.label_obligation(
                                VCKind::ArrayBounds,
                                "slice bounds valid: 0 <= start <= end <= length",
                                expr.span,
                                Formula::and(bounds),
                            ));
                        }
                    }
                    _ => {
                        parts.push(self.obligations_expr(index));
                        if let Some(length_expr) = known_length {
                            let idx_smt = self.translate_expr(index);
                            let bounds = Formula::and([
                                Formula::ge(idx_smt.clone(), SmtExpr::int(0)),
                                Formula::lt(idx_smt, length_expr),
                            ]);
                            parts.push(self.label_obligation(
                                VCKind::ArrayBounds,
                                "array index within bounds: 0 <= index < length",
                                expr.span,
                                bounds,
                            ));
                        }
                    }
                }
                Formula::and(parts)
            }

            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let cond_obl = self.obligations_condition(condition);
                let cond_formula = self.translate_condition(condition);
                let then_obl = self.wp_block(then_branch, &Formula::True);
                let else_obl = match else_branch {
                    Some(e) => self.obligations_expr(e),
                    None => Formula::True,
                };
                Formula::and([
                    cond_obl,
                    Formula::implies(cond_formula.clone(), then_obl),
                    Formula::implies(Formula::not(cond_formula), else_obl),
                ])
            }

            ExprKind::Match { expr: scrutinee, arms } => {
                let mut parts = vec![self.obligations_expr(scrutinee)];
                let scrutinee_smt = self.translate_expr(scrutinee);
                for arm in arms.iter() {
                    let arm_cond =
                        self.pattern_match_condition(&arm.pattern, &scrutinee_smt);
                    let guard_formula = match &arm.guard {
                        Maybe::Some(g) => {
                            let g_obl = self.obligations_expr(g);
                            parts.push(Formula::implies(arm_cond.clone(), g_obl));
                            self.translate_expr_to_formula(g)
                        }
                        Maybe::None => Formula::True,
                    };
                    let mut body_obl = self.obligations_expr(&arm.body);
                    // A bare identifier pattern binds the whole
                    // scrutinee — thread the value through so
                    // obligations over the binder stay provable.
                    if let PatternKind::Ident { name, .. } = &arm.pattern.kind {
                        body_obl = body_obl
                            .substitute(&Variable::new(name.as_str()), &scrutinee_smt);
                    }
                    parts.push(Formula::implies(
                        Formula::and([arm_cond, guard_formula]),
                        body_obl,
                    ));
                }
                Formula::and(parts)
            }

            ExprKind::Block(block) => self.wp_block(block, &Formula::True),

            ExprKind::Tuple(exprs) => Formula::and(
                exprs
                    .iter()
                    .map(|e| self.obligations_expr(e))
                    .collect::<Vec<_>>(),
            ),

            ExprKind::Range { start, end, .. } => {
                let mut parts = Vec::new();
                if let Some(s) = start {
                    parts.push(self.obligations_expr(s));
                }
                if let Some(e) = end {
                    parts.push(self.obligations_expr(e));
                }
                Formula::and(parts)
            }

            ExprKind::InterpolatedString { exprs, .. } => Formula::and(
                exprs
                    .iter()
                    .map(|e| self.obligations_expr(e))
                    .collect::<Vec<_>>(),
            ),

            ExprKind::Record { fields, base, .. } => {
                let mut parts: Vec<Formula> = fields
                    .iter()
                    .filter_map(|f| match &f.value {
                        Maybe::Some(v) => Some(self.obligations_expr(v)),
                        Maybe::None => None,
                    })
                    .collect();
                if let Maybe::Some(b) = base {
                    parts.push(self.obligations_expr(b));
                }
                Formula::and(parts)
            }

            ExprKind::NullCoalesce { left, right } | ExprKind::Pipeline { left, right } => {
                Formula::and([self.obligations_expr(left), self.obligations_expr(right)])
            }

            // Statement-shaped forms reached in value position defer
            // to their wp arms with a trivial postcondition: the wp
            // result IS their obligation set.
            ExprKind::While { .. }
            | ExprKind::For { .. }
            | ExprKind::Loop { .. }
            | ExprKind::Return(_) => self.wp_expr(expr, &Formula::True),

            // Not yet modeled: closure/comprehension bodies run
            // under binders this translator does not model;
            // spawned/async bodies run on another schedule. Their
            // obligations are future work — contributing True here
            // matches the pre-walk state of the art.
            _ => Formula::True,
        }
    }

    /// Names assigned anywhere inside `block` (plain and compound
    /// assignments through a path head). Used to HAVOC loop-carried
    /// state: obligations inside and after a loop body must hold for
    /// EVERY value of a variable the body mutates, not for its
    /// entry value — reading `i` as its pre-loop constant proved
    /// `5 - i != 0` for a loop that drives `i` to 5 (false
    /// `Proved`). Mutation through `&mut` arguments is not yet
    /// tracked here; extending this set only tightens the net.
    fn collect_assigned_vars(block: &Block, out: &mut HashSet<Text>) {
        fn walk_expr(expr: &Expr, out: &mut HashSet<Text>) {
            match &expr.kind {
                ExprKind::Binary { op, left, right } if op.is_assignment() => {
                    if let ExprKind::Path(path) = &left.kind
                        && let Some(seg) = path.segments.first()
                    {
                        out.insert(Text::from(path_segment_to_str(seg)));
                    }
                    walk_expr(right, out);
                }
                ExprKind::Binary { left, right, .. } => {
                    walk_expr(left, out);
                    walk_expr(right, out);
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Paren(inner)
                | ExprKind::Field { expr: inner, .. }
                | ExprKind::OptionalChain { expr: inner, .. }
                | ExprKind::TupleIndex { expr: inner, .. }
                | ExprKind::Cast { expr: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::Throw(inner)
                | ExprKind::Yield(inner)
                | ExprKind::Await(inner)
                | ExprKind::NamedArg { value: inner, .. } => walk_expr(inner, out),
                ExprKind::Call { func, args, .. } => {
                    walk_expr(func, out);
                    for a in args.iter() {
                        walk_expr(a, out);
                    }
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    walk_expr(receiver, out);
                    for a in args.iter() {
                        walk_expr(a, out);
                    }
                }
                ExprKind::Index { expr: arr, index } => {
                    walk_expr(arr, out);
                    walk_expr(index, out);
                }
                ExprKind::Tuple(exprs) => {
                    for e in exprs.iter() {
                        walk_expr(e, out);
                    }
                }
                ExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    for c in condition.conditions.iter() {
                        match c {
                            verum_ast::expr::ConditionKind::Expr(e) => walk_expr(e, out),
                            verum_ast::expr::ConditionKind::Let { value, .. } => {
                                walk_expr(value, out)
                            }
                        }
                    }
                    VCGenerator::collect_assigned_vars(then_branch, out);
                    if let Some(e) = else_branch {
                        walk_expr(e, out);
                    }
                }
                ExprKind::Match { expr: scrutinee, arms } => {
                    walk_expr(scrutinee, out);
                    for arm in arms.iter() {
                        if let Maybe::Some(g) = &arm.guard {
                            walk_expr(g, out);
                        }
                        walk_expr(&arm.body, out);
                    }
                }
                ExprKind::Block(block) | ExprKind::Loop { body: block, .. } => {
                    VCGenerator::collect_assigned_vars(block, out);
                }
                ExprKind::While {
                    condition, body, ..
                } => {
                    walk_expr(condition, out);
                    VCGenerator::collect_assigned_vars(body, out);
                }
                ExprKind::For { iter, body, .. } => {
                    walk_expr(iter, out);
                    VCGenerator::collect_assigned_vars(body, out);
                }
                ExprKind::Return(Some(inner)) => walk_expr(inner, out),
                _ => {}
            }
        }

        for stmt in block.stmts.iter() {
            match &stmt.kind {
                StmtKind::Expr { expr, .. } | StmtKind::Defer(expr) | StmtKind::Errdefer(expr) => {
                    walk_expr(expr, out)
                }
                StmtKind::Let {
                    value: Some(v), ..
                } => walk_expr(v, out),
                StmtKind::LetElse {
                    value, else_block, ..
                } => {
                    walk_expr(value, out);
                    VCGenerator::collect_assigned_vars(else_block, out);
                }
                _ => {}
            }
        }
        if let Some(expr) = &block.expr {
            walk_expr(expr, out);
        }
    }

    /// How a loop body drives one of its assigned variables.
    fn monotonic_direction(body: &Block, var: &str) -> HavocDir {
        fn positive_int_literal(expr: &Expr) -> bool {
            matches!(
                &expr.kind,
                ExprKind::Literal(lit)
                    if matches!(&lit.kind, verum_ast::literal::LiteralKind::Int(i) if i.value > 0)
            )
        }
        fn is_var(expr: &Expr, var: &str) -> bool {
            if let ExprKind::Path(path) = &expr.kind
                && path.segments.len() == 1
                && let Some(seg) = path.segments.first()
            {
                return path_segment_to_str(seg) == var;
            }
            false
        }
        /// Classify one assignment's effect on `var`; `None` when
        /// the statement does not assign it.
        fn classify(expr: &Expr, var: &str) -> Option<HavocDir> {
            let ExprKind::Binary { op, left, right } = &expr.kind else {
                return None;
            };
            if !op.is_assignment() || !is_var(left, var) {
                return None;
            }
            match op {
                BinOp::AddAssign if positive_int_literal(right) => Some(HavocDir::Grow),
                BinOp::SubAssign if positive_int_literal(right) => Some(HavocDir::Shrink),
                BinOp::Assign => match &right.kind {
                    ExprKind::Binary {
                        op: BinOp::Add,
                        left: l,
                        right: r,
                    } if (is_var(l, var) && positive_int_literal(r))
                        || (is_var(r, var) && positive_int_literal(l)) =>
                    {
                        Some(HavocDir::Grow)
                    }
                    ExprKind::Binary {
                        op: BinOp::Sub,
                        left: l,
                        right: r,
                    } if is_var(l, var) && positive_int_literal(r) => Some(HavocDir::Shrink),
                    _ => Some(HavocDir::Chaos),
                },
                _ => Some(HavocDir::Chaos),
            }
        }

        fn walk(block: &Block, var: &str, acc: &mut Option<HavocDir>) {
            fn combine(acc: &mut Option<HavocDir>, dir: HavocDir) {
                *acc = Some(match acc {
                    None => dir,
                    Some(prev) if *prev == dir => dir,
                    Some(_) => HavocDir::Chaos,
                });
            }
            fn walk_expr(expr: &Expr, var: &str, acc: &mut Option<HavocDir>) {
                if let Some(dir) = classify(expr, var) {
                    combine(acc, dir);
                    return;
                }
                match &expr.kind {
                    ExprKind::If {
                        then_branch,
                        else_branch,
                        ..
                    } => {
                        walk(then_branch, var, acc);
                        if let Some(e) = else_branch {
                            walk_expr(e, var, acc);
                        }
                    }
                    ExprKind::Match { arms, .. } => {
                        for arm in arms.iter() {
                            walk_expr(&arm.body, var, acc);
                        }
                    }
                    ExprKind::Block(b)
                    | ExprKind::While { body: b, .. }
                    | ExprKind::Loop { body: b, .. }
                    | ExprKind::For { body: b, .. } => walk(b, var, acc),
                    ExprKind::Paren(inner) => walk_expr(inner, var, acc),
                    _ => {}
                }
            }
            for stmt in block.stmts.iter() {
                if let StmtKind::Expr { expr, .. } = &stmt.kind {
                    walk_expr(expr, var, acc);
                }
            }
            if let Some(expr) = &block.expr {
                walk_expr(expr, var, acc);
            }
        }

        let mut acc = None;
        walk(body, var, &mut acc);
        acc.unwrap_or(HavocDir::Chaos)
    }

    /// `!` is a valid character inside SMT-LIB simple symbols but cannot
    /// occur in a Verum identifier, a qualified path, or its SSA suffix.
    /// No source input can be captured by the generated quantifier.
    fn fresh_iteration_variable(&self, ty: Maybe<VarType>) -> Variable {
        let n = self.havoc_counter.get();
        self.havoc_counter.set(n + 1);
        Variable {
            ty,
            ..Variable::new(format!("{GENERATED_SYMBOL_PREFIX}iteration!{n}"))
        }
    }

    /// Build the havoc plan for a loop body: every assigned
    /// variable gets a FRESH quantified stand-in, and variables the
    /// body drives monotonically contribute an entry-bound
    /// hypothesis relating the stand-in to the entry value.
    ///
    /// The hypothesis is what keeps canonical counting loops
    /// provable without a written invariant: for
    /// `let mut i = 0; while i < n { a[i]; i = i + 1 }` the plan
    /// yields `forall i'. i' >= i && i' < n => 0 <= i' < len(a)`,
    /// and the OUTER wp substitution of `let mut i = 0` rewrites
    /// the free entry occurrence to `0` — the lower bound arrives
    /// through the calculus itself, no inference pass needed.
    fn havoc_plan(&self, body: &Block) -> HavocPlan {
        let mut assigned: HashSet<Text> = HashSet::new();
        Self::collect_assigned_vars(body, &mut assigned);

        let mut names: Vec<Text> = assigned.into_iter().collect();
        names.sort();

        let mut plan = HavocPlan {
            bound: List::new(),
            renames: Vec::new(),
            entry_hypothesis: Formula::True,
        };
        let mut hyps: Vec<Formula> = Vec::new();
        for name in names {
            // A fresh iteration value forgets the previous value, never
            // the binding's sort. The quantifier and every substituted
            // occurrence must agree, even when the entry value was false.
            let old = Variable {
                ty: self.symbol_table.get_variable_type(name.as_str()),
                ..Variable::new(name)
            };
            let fresh = self.fresh_iteration_variable(old.ty.clone());
            match Self::monotonic_direction(body, old.name.as_str()) {
                HavocDir::Grow => hyps.push(Formula::ge(
                    SmtExpr::Var(fresh.clone()),
                    SmtExpr::Var(old.clone()),
                )),
                HavocDir::Shrink => hyps.push(Formula::le(
                    SmtExpr::Var(fresh.clone()),
                    SmtExpr::Var(old.clone()),
                )),
                HavocDir::Chaos => {}
            }
            plan.bound.push(fresh.clone());
            plan.renames.push((old, fresh));
        }
        plan.entry_hypothesis = Formula::and(hyps);
        plan
    }

    /// True iff every assignment to `var` inside `body` assigns the bare
    /// identifier `source_var` (`var = source_var`), using an explicit bounded
    /// worklist (zero unbounded recursion per AGENTS.md).
    fn assigned_only_to_var(body: &Block, var: &str, source_var: &str) -> bool {
        enum Work<'a> {
            Block(&'a Block),
            Expr(&'a Expr),
        }
        let mut saw_assign = false;
        let mut stack: Vec<Work<'_>> = vec![Work::Block(body)];
        let mut steps = 0usize;
        while let Some(item) = stack.pop() {
            steps += 1;
            if steps > 4096 {
                return false;
            }
            match item {
                Work::Block(b) => {
                    for stmt in b.stmts.iter() {
                        match &stmt.kind {
                            StmtKind::Expr { expr, .. } => stack.push(Work::Expr(expr)),
                            StmtKind::Let { value: Some(v), .. } => stack.push(Work::Expr(v)),
                            StmtKind::LetElse { value, else_block, .. } => {
                                stack.push(Work::Expr(value));
                                stack.push(Work::Block(else_block));
                            }
                            _ => {}
                        }
                    }
                    if let Some(e) = &b.expr {
                        stack.push(Work::Expr(e));
                    }
                }
                Work::Expr(e) => match &e.kind {
                    ExprKind::Binary { op, left, right } if op.is_assignment() => {
                        let lhs_matches = matches!(
                            &left.kind,
                            ExprKind::Path(p)
                                if p.segments.len() == 1
                                    && p.segments.first().is_some_and(|s| path_segment_to_str(s) == var)
                        );
                        if lhs_matches {
                            let rhs_matches = matches!(op, BinOp::Assign)
                                && matches!(
                                    &right.kind,
                                    ExprKind::Path(p)
                                        if p.segments.len() == 1
                                            && p.segments
                                                .first()
                                                .is_some_and(|s| path_segment_to_str(s) == source_var)
                                );
                            if !rhs_matches {
                                return false;
                            }
                            saw_assign = true;
                        }
                        stack.push(Work::Expr(right));
                    }
                    ExprKind::If {
                        then_branch,
                        else_branch,
                        ..
                    } => {
                        stack.push(Work::Block(then_branch));
                        if let Some(eb) = else_branch {
                            stack.push(Work::Expr(eb));
                        }
                    }
                    ExprKind::Match { arms, .. } => {
                        for arm in arms.iter() {
                            stack.push(Work::Expr(&arm.body));
                        }
                    }
                    ExprKind::Block(b)
                    | ExprKind::While { body: b, .. }
                    | ExprKind::Loop { body: b, .. }
                    | ExprKind::For { body: b, .. } => stack.push(Work::Block(b)),
                    ExprKind::Paren(inner) => stack.push(Work::Expr(inner)),
                    _ => {}
                },
            }
        }
        saw_assign
    }

    /// Bounded structural check for whether an `SmtExpr` has Real/Float sort.
    fn is_real_smt_expr(expr: &SmtExpr, depth: usize) -> bool {
        if depth >= 32 {
            return false;
        }
        match expr {
            SmtExpr::RealConst(_) => true,
            SmtExpr::Var(v) => matches!(v.ty, Some(VarType::Real)),
            SmtExpr::BinOp(op, l, r) if !matches!(op, SmtBinOp::Select) => {
                Self::is_real_smt_expr(l, depth + 1) || Self::is_real_smt_expr(r, depth + 1)
            }
            SmtExpr::UnOp(SmtUnOp::Neg | SmtUnOp::Abs, inner) => {
                Self::is_real_smt_expr(inner, depth + 1)
            }
            SmtExpr::Ite(_, t, e) => {
                Self::is_real_smt_expr(t, depth + 1) || Self::is_real_smt_expr(e, depth + 1)
            }
            SmtExpr::Let(_, _, body) => Self::is_real_smt_expr(body, depth + 1),
            _ => false,
        }
    }

    /// Whether a type AST denotes a floating-point / real-field carrier.
    fn is_real_ast_type(&self, ty: &verum_ast::Type) -> bool {
        use verum_ast::ty::TypeKind;
        match &ty.kind {
            TypeKind::Float => true,
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. }
            | TypeKind::Refined { base: inner, .. } => self.is_real_ast_type(inner),
            TypeKind::Path(p) => {
                (matches!(p.segments.as_slice(), [verum_ast::PathSegment::SelfValue])
                    && self.real_type_params.contains(&Text::from("Self")))
                    || p.as_ident().is_some_and(|id| {
                        verum_common::well_known_types::type_names::is_float_type(id.as_str())
                            || self.real_type_params.contains(&id.name)
                    })
            }
            TypeKind::Generic { base, args } => {
                if let TypeKind::Path(p) = &base.kind
                    && p.as_ident().is_some_and(|id| id.as_str() == "Complex")
                    && let Some(verum_ast::ty::GenericArg::Type(elem)) = args.first()
                {
                    return self.is_real_ast_type(elem);
                }
                false
            }
            _ => false,
        }
    }

    /// Resolve a container/record expression's AST type when statically known
    /// (for field/index float recognition such as `self.re` on `Complex<Float>`
    /// or `decomposition.s.data[i]` on `Vector<T: RealField>`).
    fn resolve_ast_expr_type(&self, expr: &Expr, depth: usize) -> Option<verum_ast::Type> {
        if depth >= 16 {
            return None;
        }
        use verum_ast::ty::{GenericArg, TypeKind};
        match &expr.kind {
            ExprKind::Paren(inner) | ExprKind::Unary { expr: inner, .. } => {
                self.resolve_ast_expr_type(inner, depth + 1)
            }
            ExprKind::Path(p) if p.segments.len() == 1 => {
                let name = path_segment_to_str(&p.segments[0]);
                self.param_ast_types.get(&Text::from(name)).cloned()
            }
            ExprKind::Field { expr: base, field } => {
                let base_ty = self.resolve_ast_expr_type(base, depth + 1)?;
                let mut cur = &base_ty;
                loop {
                    match &cur.kind {
                        TypeKind::Reference { inner, .. }
                        | TypeKind::CheckedReference { inner, .. }
                        | TypeKind::UnsafeReference { inner, .. }
                        | TypeKind::Refined { base: inner, .. } => cur = inner,
                        _ => break,
                    }
                }
                let (rec_name, type_args): (Text, Vec<verum_ast::Type>) = match &cur.kind {
                    TypeKind::Path(p) => (p.as_ident()?.name.clone(), Vec::new()),
                    TypeKind::Generic { base, args } => {
                        let TypeKind::Path(p) = &base.kind else {
                            return None;
                        };
                        let tys = args
                            .iter()
                            .filter_map(|a| match a {
                                GenericArg::Type(t) => Some(t.clone()),
                                _ => None,
                            })
                            .collect();
                        (p.as_ident()?.name.clone(), tys)
                    }
                    _ => return None,
                };
                let field_ty = self
                    .symbol_table
                    .record_field_types
                    .get(&(rec_name.clone(), field.name.clone()))?
                    .clone();
                if type_args.is_empty() {
                    return Some(field_ty);
                }
                if let Some(params) = self.symbol_table.record_type_params.get(&rec_name)
                    && let TypeKind::Path(fp) = &field_ty.kind
                    && let Some(fid) = fp.as_ident()
                    && let Some(idx) = params.iter().position(|pn| pn == &fid.name)
                    && let Some(concrete) = type_args.get(idx)
                {
                    return Some(concrete.clone());
                }
                Some(field_ty)
            }
            _ => None,
        }
    }

    /// Bounded structural check for whether an AST expression has IEEE-754 Float
    /// or real-field carrier type.
    fn is_real_ast_expr(&self, expr: &Expr, depth: usize) -> bool {
        if depth >= 32 {
            return false;
        }
        match &expr.kind {
            ExprKind::Literal(lit) => matches!(lit.kind, verum_ast::LiteralKind::Float(_)),
            ExprKind::Cast { ty, .. } => {
                matches!(self.translate_type(ty), VarType::Real) || self.is_real_ast_type(ty)
            }
            ExprKind::Path(p) if p.segments.len() == 1 => {
                let name = path_segment_to_str(&p.segments[0]);
                matches!(self.symbol_table.get_variable_type(name), Some(VarType::Real))
                    || self.real_type_params.contains(&Text::from(name))
            }
            ExprKind::Field { expr: base, field } => {
                if let Some(ft) = self.resolve_ast_expr_type(expr, 0)
                    && self.is_real_ast_type(&ft)
                {
                    return true;
                }
                if let ExprKind::Path(p) = &base.kind
                    && p.segments.len() == 1
                {
                    let head = path_segment_to_str(&p.segments[0]);
                    if self.real_type_params.contains(&Text::from(head))
                        || matches!(
                            field.as_str(),
                            "EPSILON" | "INFINITY" | "NEG_INFINITY" | "NAN" | "PI" | "E"
                        )
                    {
                        return true;
                    }
                }
                false
            }
            ExprKind::Index { expr: arr, .. } => {
                if let Some(arr_ty) = self.resolve_ast_expr_type(arr, 0) {
                    use verum_ast::ty::{GenericArg, TypeKind};
                    let mut cur = &arr_ty;
                    loop {
                        match &cur.kind {
                            TypeKind::Reference { inner, .. }
                            | TypeKind::CheckedReference { inner, .. }
                            | TypeKind::UnsafeReference { inner, .. }
                            | TypeKind::Refined { base: inner, .. } => cur = inner,
                            _ => break,
                        }
                    }
                    match &cur.kind {
                        TypeKind::Array { element, .. } | TypeKind::Slice(element) => {
                            return self.is_real_ast_type(element);
                        }
                        TypeKind::Generic { base, args } => {
                            if let TypeKind::Path(p) = &base.kind
                                && p.as_ident().is_some_and(|id| {
                                    matches!(id.as_str(), "List" | "Vector" | "Matrix" | "Slice")
                                })
                                && let Some(GenericArg::Type(elem)) = args.first()
                            {
                                return self.is_real_ast_type(elem);
                            }
                        }
                        _ => {}
                    }
                }
                if let ExprKind::Path(p) = &arr.kind
                    && p.segments.len() == 1
                    && let Some(VarType::Array(_, elem)) =
                        self.symbol_table.get_variable_type(path_segment_to_str(&p.segments[0]))
                {
                    return matches!(*elem, VarType::Real);
                }
                false
            }
            ExprKind::Call { func, args, .. } => {
                if let ExprKind::Path(p) = &func.kind
                    && let Some(id) = p.as_ident()
                {
                    if let Maybe::Some(sig) = self.symbol_table.get_function(id.as_str()) {
                        return matches!(sig.return_type, VarType::Real);
                    }
                    // Imported elementary floating-point math functions called on Float
                    // arguments return Float (IEEE-754 real), not integer.
                    if matches!(
                        id.as_str(),
                        "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" | "sinh"
                            | "cosh" | "tanh" | "exp" | "exp2" | "expm1" | "log" | "log2"
                            | "log10" | "ln" | "ln1p" | "sqrt" | "cbrt" | "hypot" | "floor"
                            | "ceil" | "round" | "trunc" | "abs" | "copysign" | "pow" | "powf"
                    ) && args.iter().any(|a| self.is_real_ast_expr(a, depth + 1))
                    {
                        return true;
                    }
                }
                if let ExprKind::Field { expr: base, .. } = &func.kind
                    && let ExprKind::Path(p) = &base.kind
                    && p.segments.len() == 1
                {
                    let head = path_segment_to_str(&p.segments[0]);
                    if self.real_type_params.contains(&Text::from(head))
                        || verum_common::well_known_types::type_names::is_float_type(head)
                    {
                        return true;
                    }
                }
                false
            }
            ExprKind::MethodCall {
                receiver, method, ..
            } => {
                let m = method.as_str();
                if m == "to_float" {
                    return true;
                }
                if matches!(m, "from_bits" | "from_float")
                    && let ExprKind::Path(p) = &receiver.kind
                    && p.segments.len() == 1
                    && verum_common::well_known_types::type_names::is_float_type(
                        path_segment_to_str(&p.segments[0]),
                    )
                {
                    return true;
                }
                if self
                    .symbol_table
                    .method_return_sorts
                    .get(&Text::from(m))
                    .is_some_and(|s| matches!(s, Maybe::Some(VarType::Real)))
                {
                    return true;
                }
                if self.is_real_ast_expr(receiver, depth + 1)
                    && matches!(
                        m,
                        "zero" | "one" | "epsilon" | "abs" | "sqrt" | "hypot" | "norm_sq" | "min"
                            | "max" | "floor" | "ceil" | "round" | "trunc" | "sin" | "cos"
                            | "tan" | "exp" | "ln" | "log" | "powf" | "recip" | "mul_inverse"
                            | "conj"
                    )
                {
                    return true;
                }
                false
            }
            ExprKind::Match { arms, .. } => arms
                .iter()
                .any(|arm| self.is_real_ast_expr(&arm.body, depth + 1)),
            ExprKind::Paren(inner) | ExprKind::Unary { expr: inner, .. } => {
                self.is_real_ast_expr(inner, depth + 1)
            }
            ExprKind::Binary { op, left, right }
                if matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                ) =>
            {
                self.is_real_ast_expr(left, depth + 1) || self.is_real_ast_expr(right, depth + 1)
            }
            ExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                then_branch
                    .expr
                    .as_ref()
                    .is_some_and(|e| self.is_real_ast_expr(e, depth + 1))
                    || else_branch
                        .as_ref()
                        .is_some_and(|e| self.is_real_ast_expr(e, depth + 1))
            }
            _ => false,
        }
    }

    /// Environment pre-pass: record every let binding's declared
    /// sort and statically-known array length BEFORE wp runs.
    ///
    /// wp folds the function backwards (tail first), so by the time
    /// a call deep in the body asks "what is `arr`'s length?", the
    /// `let arr = [1, 2, 3]` above it has not been visited yet —
    /// the table would answer only for parameters. One forward scan
    /// makes the whole body's environment available to every
    /// obligation regardless of fold order.
    fn preseed_symbol_table(&mut self, block: &Block) {
        fn walk_expr(this: &mut VCGenerator, expr: &Expr) {
            match &expr.kind {
                ExprKind::Block(b) => this.preseed_symbol_table(b),
                ExprKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    this.preseed_symbol_table(then_branch);
                    if let Some(e) = else_branch {
                        walk_expr(this, e);
                    }
                }
                ExprKind::Match { arms, .. } => {
                    for arm in arms.iter() {
                        walk_expr(this, &arm.body);
                    }
                }
                ExprKind::While { body, .. }
                | ExprKind::Loop { body, .. }
                | ExprKind::For { body, .. } => this.preseed_symbol_table(body),
                ExprKind::Paren(inner) => walk_expr(this, inner),
                _ => {}
            }
        }

        for stmt in block.stmts.iter() {
            match &stmt.kind {
                StmtKind::Let { pattern, ty, value } => {
                    if let PatternKind::Ident { name, mutable, .. } = &pattern.kind {
                        if let Some(ty) = ty {
                            if let Some(length) = self.extract_type_length(ty) {
                                self.symbol_table.add_array_length(name.as_str(), length);
                            }
                            self.param_ast_types.insert(name.name.clone(), ty.clone());
                            let var_ty = if self.is_real_ast_type(ty) {
                                VarType::Real
                            } else {
                                self.translate_type(ty)
                            };
                            self.symbol_table.add_variable(name.as_str(), var_ty);
                        } else if let Some(val_expr) = value {
                            if let Some(var_ty) = Self::var_type_from_literal(val_expr) {
                                self.symbol_table.add_variable(name.as_str(), var_ty);
                            } else if self.is_real_ast_expr(val_expr, 0) {
                                self.symbol_table.add_variable(name.as_str(), VarType::Real);
                            } else if let Some(inferred_ty) = self.resolve_ast_expr_type(val_expr, 0) {
                                self.param_ast_types.insert(name.name.clone(), inferred_ty);
                            } else if let ExprKind::Call { func, .. } = &val_expr.kind
                                && let ExprKind::Path(p) = &func.kind
                                && let Some(id) = p.as_ident()
                                && let Some(ret_ast) = self.symbol_table.record_field_types.get(&(
                                    Text::from("__fn_ret__"),
                                    id.name.clone(),
                                ))
                            {
                                self.param_ast_types.insert(name.name.clone(), ret_ast.clone());
                            }
                        }
                        // Do NOT pin a fixed literal length onto a mutable `List<T>`
                        // binding (e.g. `let mut order: List<Int> = [start];`), since
                        // `.push()` / `.pop()` grow and shrink it dynamically.
                        let is_mutable_list = *mutable
                            && ty.as_ref().is_some_and(|t| {
                                matches!(
                                    &t.kind,
                                    verum_ast::ty::TypeKind::Generic { base, .. }
                                        if matches!(
                                            &base.kind,
                                            verum_ast::ty::TypeKind::Path(p)
                                                if p.as_ident().is_some_and(|id| id.as_str() == "List")
                                        )
                                )
                            });
                        if !is_mutable_list
                            && let Some(val_expr) = value
                            && let Some(length) = self.extract_array_literal_length(val_expr)
                        {
                            self.symbol_table.add_array_length(name.as_str(), length);
                        }
                    } else if let PatternKind::Tuple(pats) = &pattern.kind
                        && let Some(val_expr) = value
                    {
                        let tuple_elem_is_real = |idx: usize| -> bool {
                            let check_branch = |e: &Expr| -> bool {
                                match &e.kind {
                                    ExprKind::Tuple(elems) => elems
                                        .get(idx)
                                        .is_some_and(|el| self.is_real_ast_expr(el, 0)),
                                    ExprKind::Call { func, .. } => {
                                    if let ExprKind::Path(p) = &func.kind
                                        && let Some(id) = p.as_ident()
                                        && let Some(ret_ty) = self
                                            .symbol_table
                                            .record_field_types
                                            .get(&(Text::from("__fn_ret__"), id.name.clone()))
                                        && let verum_ast::ty::TypeKind::Tuple(elems) = &ret_ty.kind
                                    {
                                        return elems
                                            .get(idx)
                                            .is_some_and(|t| self.is_real_ast_type(t));
                                    }
                                    false
                                }
                                _ => false,
                                }
                            };
                            match &val_expr.kind {
                                ExprKind::Tuple(_) => check_branch(val_expr),
                                ExprKind::If {
                                    then_branch,
                                    else_branch,
                                    ..
                                } => {
                                    then_branch.expr.as_ref().is_some_and(|e| check_branch(e))
                                        || else_branch.as_ref().is_some_and(|e| {
                                            if let ExprKind::Block(b) = &e.kind {
                                                b.expr.as_ref().is_some_and(|te| check_branch(te))
                                            } else {
                                                check_branch(e)
                                            }
                                        })
                                }
                                ExprKind::Call { func, .. } => {
                                    if let ExprKind::Path(p) = &func.kind
                                        && let Some(id) = p.as_ident()
                                        && let Some(ret_ty) = self
                                            .symbol_table
                                            .record_field_types
                                            .get(&(Text::from("__fn_ret__"), id.name.clone()))
                                        && let verum_ast::ty::TypeKind::Tuple(elems) = &ret_ty.kind
                                    {
                                        return elems
                                            .get(idx)
                                            .is_some_and(|t| self.is_real_ast_type(t));
                                    }
                                    false
                                }
                                _ => false,
                            }
                        };
                        let mut real_tuple_names: Vec<Text> = Vec::new();
                        for (idx, pat) in pats.iter().enumerate() {
                            if let PatternKind::Ident { name, .. } = &pat.kind
                                && tuple_elem_is_real(idx)
                            {
                                real_tuple_names.push(name.name.clone());
                            }
                        }
                        for name in real_tuple_names {
                            self.symbol_table.add_variable(name, VarType::Real);
                        }
                    }
                    if let Some(val_expr) = value {
                        walk_expr(self, val_expr);
                    }
                }
                StmtKind::LetElse {
                    pattern,
                    value,
                    else_block,
                    ..
                } => {
                    if let PatternKind::Ident { name, .. } = &pattern.kind
                        && let Some(length) = self.extract_array_literal_length(value)
                    {
                        self.symbol_table.add_array_length(name.as_str(), length);
                    }
                    walk_expr(self, value);
                    self.preseed_symbol_table(else_block);
                }
                StmtKind::Expr { expr, .. } => walk_expr(self, expr),
                _ => {}
            }
        }
        if let Some(expr) = &block.expr {
            walk_expr(self, expr);
        }
    }

    /// Infer a binding's verification sort from a literal
    /// initializer: scalar literals map to their sorts, array
    /// literals to `Array(Int, elem)` with the element sort taken
    /// from the first element (homogeneous by the type system).
    fn var_type_from_literal(expr: &Expr) -> Option<VarType> {
        use verum_ast::expr::ArrayExpr;
        use verum_ast::literal::LiteralKind;
        match &expr.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Int(_) => Some(VarType::Int),
                LiteralKind::Bool(_) => Some(VarType::Bool),
                LiteralKind::Float(_) => Some(VarType::Real),
                _ => None,
            },
            ExprKind::Array(arr) => {
                let elem = match arr {
                    ArrayExpr::List(elems) => elems.first().and_then(Self::var_type_from_literal),
                    ArrayExpr::Repeat { value, .. } => Self::var_type_from_literal(value),
                };
                Some(VarType::Array(
                    Box::new(VarType::Int),
                    Box::new(elem.unwrap_or(VarType::Int)),
                ))
            }
            ExprKind::Paren(inner) => Self::var_type_from_literal(inner),
            _ => None,
        }
    }

    /// Fold length projections over variables whose
    /// length the symbol table knows into that length expression, so
    /// substituted contract formulas like `len(arr) >= 3` become
    /// decidable facts (`5 >= 3`) instead of uninterpreted atoms.
    fn fold_known_lengths(&self, formula: &Formula) -> Formula {
        fn fold_expr(this: &VCGenerator, e: &SmtExpr) -> SmtExpr {
            let known_len_of = |inner: &SmtExpr| -> Option<SmtExpr> {
                if let SmtExpr::Var(v) = inner {
                    if let Maybe::Some(l) = this.symbol_table.get_array_length(v.name.as_str()) {
                        return Some(l);
                    }
                }
                None
            };
            match e {
                SmtExpr::UnOp(SmtUnOp::Len, inner) => {
                    if let Some(l) = known_len_of(inner) {
                        return l;
                    }
                    SmtExpr::UnOp(SmtUnOp::Len, Box::new(fold_expr(this, inner)))
                }
                SmtExpr::Var(_)
                | SmtExpr::IntConst(_)
                | SmtExpr::BoolConst(_)
                | SmtExpr::RealConst(_)
                | SmtExpr::BitVecConst(_, _) => e.clone(),
                SmtExpr::BinOp(op, l, r) => SmtExpr::BinOp(
                    *op,
                    Box::new(fold_expr(this, l)),
                    Box::new(fold_expr(this, r)),
                ),
                SmtExpr::UnOp(op, inner) => SmtExpr::UnOp(*op, Box::new(fold_expr(this, inner))),
                SmtExpr::Apply(name, args) => SmtExpr::Apply(
                    name.clone(),
                    args.iter().map(|a| fold_expr(this, a)).collect(),
                ),
                SmtExpr::Select(a, i) => SmtExpr::Select(
                    Box::new(fold_expr(this, a)),
                    Box::new(fold_expr(this, i)),
                ),
                SmtExpr::Store(a, i, v) => SmtExpr::Store(
                    Box::new(fold_expr(this, a)),
                    Box::new(fold_expr(this, i)),
                    Box::new(fold_expr(this, v)),
                ),
                SmtExpr::Ite(c, t, f) => SmtExpr::Ite(
                    Box::new(this.fold_known_lengths(c)),
                    Box::new(fold_expr(this, t)),
                    Box::new(fold_expr(this, f)),
                ),
                SmtExpr::Let(v, b, body) => SmtExpr::Let(
                    v.clone(),
                    Box::new(fold_expr(this, b)),
                    Box::new(fold_expr(this, body)),
                ),
            }
        }

        match formula {
            Formula::True | Formula::False | Formula::Var(_) => formula.clone(),
            Formula::Not(inner) => Formula::not(self.fold_known_lengths(inner)),
            Formula::And(fs) => {
                Formula::And(fs.iter().map(|f| self.fold_known_lengths(f)).collect())
            }
            Formula::Or(fs) => Formula::Or(fs.iter().map(|f| self.fold_known_lengths(f)).collect()),
            Formula::Implies(a, b) => Formula::implies(
                self.fold_known_lengths(a),
                self.fold_known_lengths(b),
            ),
            Formula::Iff(a, b) => Formula::Iff(
                Box::new(self.fold_known_lengths(a)),
                Box::new(self.fold_known_lengths(b)),
            ),
            Formula::Forall(vars, inner) => {
                Formula::Forall(vars.clone(), Box::new(self.fold_known_lengths(inner)))
            }
            Formula::Exists(vars, inner) => {
                Formula::Exists(vars.clone(), Box::new(self.fold_known_lengths(inner)))
            }
            Formula::Eq(l, r) => Formula::Eq(
                Box::new(fold_expr(self, l)),
                Box::new(fold_expr(self, r)),
            ),
            Formula::Ne(l, r) => Formula::Ne(
                Box::new(fold_expr(self, l)),
                Box::new(fold_expr(self, r)),
            ),
            Formula::Lt(l, r) => Formula::Lt(
                Box::new(fold_expr(self, l)),
                Box::new(fold_expr(self, r)),
            ),
            Formula::Le(l, r) => Formula::Le(
                Box::new(fold_expr(self, l)),
                Box::new(fold_expr(self, r)),
            ),
            Formula::Gt(l, r) => Formula::Gt(
                Box::new(fold_expr(self, l)),
                Box::new(fold_expr(self, r)),
            ),
            Formula::Ge(l, r) => Formula::Ge(
                Box::new(fold_expr(self, l)),
                Box::new(fold_expr(self, r)),
            ),
            Formula::Predicate(name, args) => Formula::Predicate(
                name.clone(),
                args.iter().map(|a| fold_expr(self, a)).collect(),
            ),
            Formula::Let(v, b, body) => Formula::Let(
                v.clone(),
                Box::new(fold_expr(self, b)),
                Box::new(self.fold_known_lengths(body)),
            ),
            Formula::Labeled(id, inner) => {
                Formula::Labeled(*id, Box::new(self.fold_known_lengths(inner)))
            }
        }
    }

    /// The formula a refinement type contributes about `subject`
    /// (a parameter variable or `result`): the predicate expression
    /// with its binder — explicit name, or the implicit
    /// `self`/`it` — substituted by the subject. `None` when the
    /// type carries no refinement.
    fn refinement_predicate_formula(
        &self,
        ty: &verum_ast::ty::Type,
        subject: &SmtExpr,
    ) -> Option<Formula> {
        use verum_ast::ty::TypeKind;
        match &ty.kind {
            TypeKind::Refined { predicate, .. } => {
                let mut f =
                    self.parse_contract_expr(&predicate.expr, ContractContext::Precondition);
                if let Maybe::Some(binder) = &predicate.binding {
                    f = f.substitute(&Variable::new(binder.name.as_str()), subject);
                }
                f = f.substitute(&Variable::new("self"), subject);
                f = f.substitute(&Variable::new("it"), subject);
                Some(f)
            }
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. } => {
                self.refinement_predicate_formula(inner, subject)
            }
            _ => None,
        }
    }

    /// Translate a first-class quantifier (`ExprKind::Forall` /
    /// `ExprKind::Exists`) into its `Formula` counterpart:
    /// range domains become arithmetic bounds, collection domains
    /// become `in` predicates, `where` guards conjoin, and the
    /// body translates in the same contract context.
    fn translate_quantifier(
        &self,
        bindings: &List<verum_ast::expr::QuantifierBinding>,
        body: &Expr,
        context: ContractContext,
        is_forall: bool,
    ) -> Formula {
        let mut vars: List<Variable> = List::new();
        let mut constraints: Vec<Formula> = Vec::new();

        for binding in bindings.iter() {
            let PatternKind::Ident { name, .. } = &binding.pattern.kind else {
                // Non-identifier binders are not yet modeled — an
                // opaque fresh atom keeps the formula honest
                // (unprovable) instead of silently wrong.
                return self.expr_to_formula(&self.fresh_unknown_term());
            };
            let var = match &binding.ty {
                Maybe::Some(ty) => Variable::typed(name.as_str(), self.translate_type(ty)),
                Maybe::None => Variable::new(name.as_str()),
            };

            if let Maybe::Some(domain) = &binding.domain {
                match &domain.kind {
                    ExprKind::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        if let Some(s) = start {
                            constraints.push(Formula::ge(
                                SmtExpr::Var(var.clone()),
                                self.translate_expr(s),
                            ));
                        }
                        if let Some(e) = end {
                            let end_smt = self.translate_expr(e);
                            constraints.push(if *inclusive {
                                Formula::le(SmtExpr::Var(var.clone()), end_smt)
                            } else {
                                Formula::lt(SmtExpr::Var(var.clone()), end_smt)
                            });
                        }
                    }
                    _ => {
                        constraints.push(Formula::Predicate(
                            Text::from("in"),
                            vec![SmtExpr::Var(var.clone()), self.translate_expr(domain)].into(),
                        ));
                    }
                }
            }
            if let Maybe::Some(guard) = &binding.guard {
                constraints.push(self.parse_contract_expr(guard, context));
            }
            vars.push(var);
        }

        let body_formula = self.parse_contract_expr(body, context);
        if is_forall {
            Formula::Forall(
                vars,
                Box::new(Formula::implies(Formula::and(constraints), body_formula)),
            )
        } else {
            Formula::Exists(
                vars,
                Box::new(Formula::and(
                    constraints.into_iter().chain([body_formula]),
                )),
            )
        }
    }

    /// Whether a loop body contains an early exit (`return` /
    /// `break`) on some path. The termination VC encodes "the
    /// measure strictly decreases across the body" via
    /// `wp(body, measure < snapshot)` — but an early exit LEAVES
    /// the loop, so the measure owes nothing there; folding the
    /// target through `wp(return e, Q)` demands
    /// `measure < snapshot` in an UNCHANGED state, an obligation
    /// that is false by construction. Until the calculus models
    /// exit paths separately, a body with an early exit generates
    /// no measure-decrease VC (matching the pre-T0657 state, where
    /// the VC existed but nothing discharged it).
    fn block_has_early_exit(block: &Block) -> bool {
        fn expr_has_exit(expr: &Expr) -> bool {
            match &expr.kind {
                ExprKind::Return(_) | ExprKind::Break { .. } => true,
                ExprKind::Paren(inner)
                | ExprKind::Unary { expr: inner, .. }
                | ExprKind::Try(inner) => expr_has_exit(inner),
                ExprKind::Binary { left, right, .. } => {
                    expr_has_exit(left) || expr_has_exit(right)
                }
                ExprKind::Block(b) => VCGenerator::block_has_early_exit(b),
                ExprKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    VCGenerator::block_has_early_exit(then_branch)
                        || else_branch.as_ref().is_some_and(|e| expr_has_exit(e))
                }
                ExprKind::Match { arms, .. } => {
                    arms.iter().any(|arm| expr_has_exit(&arm.body))
                }
                // A `return` inside a NESTED loop still exits the
                // enclosing function; a nested `break` exits only
                // the nested loop, but distinguishing them needs
                // label resolution — treat both as early exits
                // (conservative toward fewer false obligations).
                ExprKind::While { body, .. }
                | ExprKind::Loop { body, .. }
                | ExprKind::For { body, .. } => VCGenerator::block_has_early_exit(body),
                _ => false,
            }
        }
        block.stmts.iter().any(|stmt| match &stmt.kind {
            StmtKind::Expr { expr, .. } => expr_has_exit(expr),
            StmtKind::Let {
                value: Some(v), ..
            } => expr_has_exit(v),
            StmtKind::LetElse { value, .. } => expr_has_exit(value),
            _ => false,
        }) || block.expr.as_ref().is_some_and(|e| expr_has_exit(e))
    }

    /// Obligations of evaluating an `if` condition list.
    fn obligations_condition(&mut self, cond: &verum_ast::expr::IfCondition) -> Formula {
        let mut parts = Vec::new();
        for c in cond.conditions.iter() {
            match c {
                verum_ast::expr::ConditionKind::Expr(e) => parts.push(self.obligations_expr(e)),
                verum_ast::expr::ConditionKind::Let { value, .. } => {
                    parts.push(self.obligations_expr(value))
                }
            }
        }
        Formula::and(parts)
    }

    /// Weakest precondition for an expression
    fn wp_expr(&mut self, expr: &Expr, postcondition: &Formula) -> Formula {
        match &expr.kind {
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                // wp(if b then S1 else S2, Q) =
                //   obligations(b) && (b => wp(S1, Q)) && (!b => wp(S2, Q))
                let cond_obl = self.obligations_condition(condition);
                let cond_formula = self.translate_condition(condition);
                let then_wp = self.wp_block(then_branch, postcondition);
                let else_wp = match else_branch {
                    Some(else_expr) => self.wp_expr_inner(else_expr, postcondition),
                    None => postcondition.clone(),
                };

                Formula::and([
                    cond_obl,
                    Formula::implies(cond_formula.clone(), then_wp),
                    Formula::implies(Formula::not(cond_formula), else_wp),
                ])
            }
            ExprKind::While {
                label: _,
                condition,
                body,
                invariants: loop_invs,
                decreases,
            } => {
                // wp(while b inv I, Q) = I && (forall v. I && b => wp(S, I)[v/v']) && (I && !b => Q)
                let loop_id = self.next_loop_id;
                self.next_loop_id += 1;

                // Invariant: symbol-table override first, else the
                // conjunction of the loop's own `invariant` clauses
                // (previously DISCARDED — the `invariants: _` pattern
                // silently dropped source-level annotations), else
                // the trivial invariant.
                let has_user_invariant = self.symbol_table.loop_invariants.get(&loop_id).is_some()
                    || !loop_invs.is_empty();
                let invariant = match self.symbol_table.loop_invariants.get(&loop_id) {
                    Some(inv) => inv.clone(),
                    None => {
                        if loop_invs.is_empty() {
                            Formula::True
                        } else {
                            let formulas: Vec<Formula> = loop_invs
                                .iter()
                                .map(|inv_expr| self.translate_contract(inv_expr))
                                .collect();
                            formulas
                                .into_iter()
                                .fold(Formula::True, |acc, f| Formula::and(vec![acc, f]))
                        }
                    }
                };

                let cond_formula = self.translate_expr_to_formula(condition);

                // The classic invariant triad only carries meaning
                // when the author supplied an invariant. With the
                // trivial `true` invariant the preserve VC is a
                // quantifier-and-UF thicket asserting nothing (its
                // conclusion is `wp(body, true)` under premises the
                // solver cannot relate), and the exit VC
                // `true && !b => Q` is Q minus every fact the loop
                // established — both burned full solver timeouts on
                // ordinary un-annotated loops once Step 3 started
                // discharging them. The invariant-free path below
                // handles obligations honestly instead.
                if has_user_invariant {
                    let body_wp = self.wp_block(body, &invariant);

                    // Generate three VCs:
                    // 1. Initialization: precondition => I (handled at function level)
                    // 2. Preservation: I && b => wp(body, I)
                    let preserve_vc = VerificationCondition::new(
                        Formula::implies(
                            Formula::and([invariant.clone(), cond_formula.clone()]),
                            body_wp,
                        ),
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::LoopInvariantPreserve,
                        "Loop invariant preservation",
                    );
                    self.push_vc(preserve_vc);

                    // 3. Exit: I && !b => Q
                    let exit_vc = VerificationCondition::new(
                        Formula::implies(
                            Formula::and([invariant.clone(), Formula::not(cond_formula.clone())]),
                            postcondition.clone(),
                        ),
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::LoopInvariantExit,
                        "Loop invariant implies postcondition",
                    );
                    self.push_vc(exit_vc);
                }

                // 4. Termination: the `decreases` measure is
                // well-founded — non-negative while the loop runs,
                // and strictly smaller after each iteration.
                //
                // Encoding: snapshot the measure in a fresh variable
                // V0 pinned equal to it before the body, then require
                // wp(body, measure < V0) — the body's assignments are
                // folded into the postcondition by wp, so "the
                // measure after the body" needs no old-state
                // machinery. (Previously the While arm DISCARDED
                // `decreases` entirely: the acceptance example
                // `while c { … } decreases n - i;` produced zero
                // termination VCs even with a valid measure. T0671)
                //
                // Bodies with an early exit are excluded — see
                // `block_has_early_exit` for why folding the target
                // through a `return` fabricates a false obligation.
                // Under MANDATORY termination that exclusion may not
                // be silent: an unmodeled measure is a failing
                // obligation naming the limitation, because a
                // strictness rung that quietly skips what it cannot
                // check is indistinguishable from one that is not
                // wired (this pool's false-green doctrine). (T0671)
                let measure_vc_sound = !Self::block_has_early_exit(body);
                if !measure_vc_sound && !decreases.is_empty() && self.termination_required {
                    let vc = VerificationCondition::new(
                        Formula::False,
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::Termination,
                        "`decreases` on a loop body with an early exit (`return`/`break`) is not yet modeled — mandatory termination cannot skip it silently; restructure the loop or verify at a lower strategy",
                    );
                    self.push_vc(vc);
                }
                for decreases_expr in decreases.iter().filter(|_| measure_vc_sound) {
                    let variant = self.translate_expr(decreases_expr);
                    let snapshot = Variable::new(format!("{GENERATED_SYMBOL_PREFIX}measure!{loop_id}"));

                    let non_neg = Formula::implies(
                        Formula::and(vec![invariant.clone(), cond_formula.clone()]),
                        Formula::ge(variant.clone(), SmtExpr::int(0)),
                    );

                    let strictly_decreases = Formula::Forall(
                        vec![snapshot.clone()].into(),
                        Box::new(Formula::implies(
                            Formula::and(vec![
                                invariant.clone(),
                                cond_formula.clone(),
                                Formula::Eq(
                                    Box::new(variant.clone()),
                                    Box::new(SmtExpr::Var(snapshot.clone())),
                                ),
                            ]),
                            self.wp_block(
                                body,
                                &Formula::lt(variant.clone(), SmtExpr::Var(snapshot.clone())),
                            ),
                        )),
                    );

                    let term_vc = VerificationCondition::new(
                        Formula::and(vec![non_neg, strictly_decreases]),
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::Termination,
                        "While loop terminates (measure is non-negative and strictly decreases)",
                    );
                    self.push_vc(term_vc);
                }
                if decreases.is_empty() && self.termination_required {
                    self.push_missing_measure_vc(expr.span, "`while` loop");
                }

                let cond_obl = self.obligations_expr(condition);
                if has_user_invariant {
                    // Classic triad: the invariant is what survives
                    // the loop (the exit VC carries Q).
                    Formula::and([cond_obl, invariant])
                } else {
                    // Invariant-free honest path: the body's woven
                    // obligations must hold on EVERY iteration and Q
                    // must hold after the loop — both under a HAVOC
                    // of the variables the body assigns, because
                    // reading them at their entry values proves
                    // obligations about states the loop never
                    // reaches (a false-`Proved` channel). The loop
                    // guard scopes each side, and monotonic
                    // variables keep their entry bound (see
                    // `havoc_plan`) so canonical counting loops
                    // stay provable.
                    let body_obl = self.wp_block(body, &Formula::True);
                    let plan = self.havoc_plan(body);
                    if plan.is_empty() {
                        let step = Formula::implies(cond_formula.clone(), body_obl);
                        let after =
                            Formula::implies(Formula::not(cond_formula), postcondition.clone());
                        Formula::and([cond_obl, step, after])
                    } else {
                        let cond_r = plan.apply(&cond_formula);
                        let step = Formula::implies(
                            Formula::and([plan.entry_hypothesis.clone(), cond_r.clone()]),
                            plan.apply(&body_obl),
                        );
                        let after = Formula::implies(
                            Formula::and([
                                plan.entry_hypothesis.clone(),
                                Formula::not(cond_r),
                            ]),
                            plan.apply(postcondition),
                        );
                        Formula::and([
                            cond_obl,
                            Formula::Forall(
                                plan.bound.clone(),
                                Box::new(Formula::and([step, after])),
                            ),
                        ])
                    }
                }
            }
            ExprKind::For {
                label: _,
                pattern,
                iter,
                body,
                invariants: loop_invs,
                decreases,
            } => {
                // For loops: full verification with bounds and invariants
                //

                // A for loop `for x in start..end { S }` is verified as:
                //

                // 1. Entry VC: precondition => I[x := start]
                // 2. Preservation VC: forall x in [start, end). I[x] && x < end => wp(S, I[x := x+1])
                // 3. Exit VC: forall x. I[x] && x >= end => Q
                // 4. Termination VC: decreases variant decreases on each iteration
                //

                // For collection iterators, we use abstract iteration predicates.
                //

                // Loop verification generates 3 VCs:
                // 1. Init: pre => invariant
                // 2. Preserve: (inv /\ cond) => wp(body, inv)
                // 3. Exit: (inv /\ !cond) => post
                // Plus optional termination VC if @decreases is specified.
                let loop_id = self.next_loop_id;
                self.next_loop_id += 1;

                // Get or infer loop invariant (combine all invariants with conjunction)
                let has_user_invariant = self.symbol_table.loop_invariants.get(&loop_id).is_some()
                    || !loop_invs.is_empty();
                let invariant = match self.symbol_table.loop_invariants.get(&loop_id) {
                    Some(inv) => inv.clone(),
                    None => {
                        if loop_invs.is_empty() {
                            Formula::True
                        } else {
                            let formulas: Vec<Formula> = loop_invs
                                .iter()
                                .map(|inv_expr| self.translate_contract(inv_expr))
                                .collect();
                            formulas
                                .into_iter()
                                .fold(Formula::True, |acc, f| Formula::and(vec![acc, f]))
                        }
                    }
                };

                // Extract loop variable from pattern
                let loop_var = self.extract_pattern_variable(pattern);

                // Extract iteration bounds from the iterator expression
                let (start_bound, end_bound, is_range) = self.extract_for_bounds(iter);

                if is_range && has_user_invariant {
                    // Range-based for loop: for x in start..end

                    // 1. Entry VC: precondition implies invariant at start
                    let entry_inv = invariant.substitute(&loop_var, &start_bound);
                    let entry_vc = VerificationCondition::new(
                        entry_inv.clone(),
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::LoopInvariantInit,
                        "For loop invariant holds at entry",
                    );
                    self.push_vc(entry_vc);

                    // 2. Preservation VC: invariant is preserved by each iteration
                    // For x in range: I[x] && x < end => wp(S, I[x+1])
                    let next_var_expr =
                        SmtExpr::add(SmtExpr::Var(loop_var.clone()), SmtExpr::int(1));
                    let next_invariant = invariant.substitute(&loop_var, &next_var_expr);
                    let body_wp = self.wp_block(body, &next_invariant);

                    let in_range = Formula::and(vec![
                        Formula::ge(SmtExpr::Var(loop_var.clone()), start_bound.clone()),
                        Formula::lt(SmtExpr::Var(loop_var.clone()), end_bound.clone()),
                    ]);

                    let preserve_formula = Formula::Forall(
                        vec![loop_var.clone()].into(),
                        Box::new(Formula::implies(
                            Formula::and(vec![invariant.clone(), in_range]),
                            body_wp,
                        )),
                    );

                    let preserve_vc = VerificationCondition::new(
                        preserve_formula,
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::LoopInvariantPreserve,
                        "For loop invariant preserved by iteration",
                    );
                    self.push_vc(preserve_vc);

                    // 3. Exit VC: invariant at end implies postcondition
                    let at_end = Formula::Eq(
                        Box::new(SmtExpr::Var(loop_var.clone())),
                        Box::new(end_bound.clone()),
                    );
                    let exit_formula = Formula::Forall(
                        vec![loop_var.clone()].into(),
                        Box::new(Formula::implies(
                            Formula::and(vec![invariant.clone(), at_end]),
                            postcondition.clone(),
                        )),
                    );

                    let exit_vc = VerificationCondition::new(
                        exit_formula,
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::LoopInvariantExit,
                        "For loop postcondition holds at exit",
                    );
                    self.push_vc(exit_vc);
                } else if !is_range && has_user_invariant {
                    // Collection-based for loop: for x in collection
                    // Use abstract iteration with forall quantification

                    let body_wp = self.wp_block(body, &invariant);

                    let preserve_formula = Formula::Forall(
                        vec![loop_var.clone()].into(),
                        Box::new(Formula::implies(
                            Formula::and(vec![
                                invariant.clone(),
                                Formula::Predicate(
                                    Text::from("in"),
                                    vec![SmtExpr::Var(loop_var.clone()), start_bound.clone()]
                                        .into(),
                                ),
                            ]),
                            body_wp,
                        )),
                    );

                    let preserve_vc = VerificationCondition::new(
                        preserve_formula,
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::LoopInvariantPreserve,
                        "For loop invariant preservation over collection",
                    );
                    self.push_vc(preserve_vc);
                }

                // 4. Termination VC (range form): if decreases clause
                // present. Meaningful with or without an invariant —
                // the trivial invariant just weakens the premises.
                if is_range {
                    let next_var_expr =
                        SmtExpr::add(SmtExpr::Var(loop_var.clone()), SmtExpr::int(1));
                    for decreases_expr in decreases {
                        let variant = self.translate_expr(decreases_expr);
                        let next_variant = variant.substitute(&loop_var, &next_var_expr);

                        // Variant must be non-negative
                        let non_neg = Formula::ge(variant.clone(), SmtExpr::int(0));
                        let decreases_formula = Formula::lt(next_variant, variant);

                        let term_vc = VerificationCondition::new(
                            Formula::and(vec![
                                Formula::implies(invariant.clone(), non_neg),
                                Formula::implies(invariant.clone(), decreases_formula),
                            ]),
                            SourceLocation::from_span(expr.span, self.source_file.clone()),
                            VCKind::Termination,
                            "For loop terminates",
                        );
                        self.push_vc(term_vc);
                    }
                } else {
                    // Non-range `for`: the iterator's finiteness is
                    // not structural (infinite adapters exist —
                    // cycle, repeat_with), so mandatory termination
                    // demands a measure here too. Range-`for` is
                    // exempt: its count is bounded by the range
                    // bounds themselves.
                    if decreases.is_empty() && self.termination_required {
                        self.push_missing_measure_vc(
                            expr.span,
                            "`for` loop over an iterator (not a range)",
                        );
                    }
                }

                let iter_obl = self.obligations_expr(iter);
                if has_user_invariant {
                    Formula::and([iter_obl, invariant])
                } else {
                    // Invariant-free honest path (see the `while`
                    // arm): body obligations for EVERY iteration
                    // state, Q after the loop, both under a havoc of
                    // the body's assigned variables plus the loop
                    // binder. The range form additionally scopes the
                    // body's obligations to `start <= v < end`.
                    let body_obl = self.wp_block(body, &Formula::True);
                    let mut plan = self.havoc_plan(body);
                    // For a range loop `for lv in start..end`, any variable
                    // whose ONLY assignments inside `body` are `v = lv`
                    // satisfies `v' == v_entry || (start <= v' && v' < end)`
                    // both during and after the loop (e.g. `found = i`).
                    if is_range {
                        let mut range_assigned_hyps: Vec<Formula> = Vec::new();
                        for (old_var, fresh_var) in &plan.renames {
                            if Self::assigned_only_to_var(
                                body,
                                old_var.name.as_str(),
                                loop_var.name.as_str(),
                            ) {
                                range_assigned_hyps.push(Formula::or([
                                    Formula::eq(
                                        SmtExpr::Var(fresh_var.clone()),
                                        SmtExpr::Var(old_var.clone()),
                                    ),
                                    Formula::and([
                                        Formula::ge(
                                            SmtExpr::Var(fresh_var.clone()),
                                            start_bound.clone(),
                                        ),
                                        Formula::lt(
                                            SmtExpr::Var(fresh_var.clone()),
                                            end_bound.clone(),
                                        ),
                                    ]),
                                ]));
                            }
                        }
                        if !range_assigned_hyps.is_empty() {
                            range_assigned_hyps.insert(0, plan.entry_hypothesis.clone());
                            plan.entry_hypothesis = Formula::and(range_assigned_hyps);
                        }
                    }
                    let after_entry_hypothesis = plan.entry_hypothesis.clone();
                    // The loop binder is fresh state per iteration
                    // too; its bound comes from the range itself.
                    let lv_fresh = self.fresh_iteration_variable(loop_var.ty.clone());
                    plan.bound.push(lv_fresh.clone());
                    plan.renames.push((loop_var.clone(), lv_fresh.clone()));
                    if is_range {
                        plan.entry_hypothesis = Formula::and([
                            plan.entry_hypothesis,
                            Formula::ge(SmtExpr::Var(lv_fresh.clone()), start_bound.clone()),
                            Formula::lt(SmtExpr::Var(lv_fresh.clone()), end_bound.clone()),
                        ]);
                    }
                    let step = Formula::implies(
                        plan.entry_hypothesis.clone(),
                        plan.apply(&body_obl),
                    );
                    // Q after the loop: the binder is out of scope;
                    // the assigned variables stay havocked (their
                    // stand-ins remain quantified, Q is rewritten
                    // onto them under their loop-exit entry bounds).
                    let after = Formula::implies(after_entry_hypothesis, plan.apply(postcondition));
                    Formula::and([
                        iter_obl,
                        Formula::Forall(
                            plan.bound.clone(),
                            Box::new(Formula::and([step, after])),
                        ),
                    ])
                }
            }
            ExprKind::Loop {
                label: _,
                body,
                invariants: loop_invs,
            } => {
                // Infinite loop: wp(loop { S }, Q) = I (invariant must be established)
                let loop_id = self.next_loop_id;
                self.next_loop_id += 1;

                let has_user_invariant = self.symbol_table.loop_invariants.get(&loop_id).is_some()
                    || !loop_invs.is_empty();
                let invariant = match self.symbol_table.loop_invariants.get(&loop_id) {
                    Some(inv) => inv.clone(),
                    None => {
                        if loop_invs.is_empty() {
                            Formula::True
                        } else {
                            let formulas: Vec<Formula> = loop_invs
                                .iter()
                                .map(|inv_expr| self.translate_contract(inv_expr))
                                .collect();
                            formulas
                                .into_iter()
                                .fold(Formula::True, |acc, f| Formula::and(vec![acc, f]))
                        }
                    }
                };

                if has_user_invariant {
                    let body_wp = self.wp_block(body, &invariant);

                    let preserve_vc = VerificationCondition::new(
                        Formula::implies(invariant.clone(), body_wp),
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::LoopInvariantPreserve,
                        "Infinite loop invariant preservation",
                    );
                    self.push_vc(preserve_vc);
                }

                // The `loop` form cannot even carry a `decreases`
                // measure — under mandatory termination it is
                // rejected outright with the actionable rewrite.
                if self.termination_required {
                    let vc = VerificationCondition::new(
                        Formula::False,
                        SourceLocation::from_span(expr.span, self.source_file.clone()),
                        VCKind::Termination,
                        "`loop` has no `decreases` measure and cannot terminate by construction — use `while` with a measure under @verify(thorough)",
                    );
                    self.push_vc(vc);
                }

                if has_user_invariant {
                    invariant
                } else {
                    // Invariant-free: the body's woven obligations
                    // under a havoc of its assigned variables. Code
                    // after an infinite loop is only reachable via
                    // `break`, whose paths this calculus does not
                    // yet model — Q is not propagated (matching the
                    // previous behaviour of returning the trivial
                    // invariant).
                    let body_obl = self.wp_block(body, &Formula::True);
                    let plan = self.havoc_plan(body);
                    if plan.is_empty() {
                        body_obl
                    } else {
                        Formula::Forall(
                            plan.bound.clone(),
                            Box::new(Formula::implies(
                                plan.entry_hypothesis.clone(),
                                plan.apply(&body_obl),
                            )),
                        )
                    }
                }
            }
            ExprKind::Return(maybe_expr) => {
                // `return e;` exits the enclosing function immediately — it
                // discharges the function's own return postcondition, NEVER
                // the fallthrough sequential `postcondition` of statements
                // that come after an early-return guard (T6132).
                let fn_post = self.current_return_postcondition.clone();
                match maybe_expr {
                    Some(ret_expr) => self.wp_return(Some(ret_expr), &fn_post),
                    None => self.wp_return(None, &fn_post),
                }
            }
            ExprKind::Match { expr: scrutinee, arms } => {
                let mut parts = vec![self.obligations_expr(scrutinee)];
                let scrutinee_smt = self.translate_expr(scrutinee);
                for arm in arms.iter() {
                    let arm_cond = self.pattern_match_condition(&arm.pattern, &scrutinee_smt);
                    let guard_formula = match &arm.guard {
                        Maybe::Some(g) => {
                            let g_obl = self.obligations_expr(g);
                            parts.push(Formula::implies(arm_cond.clone(), g_obl));
                            self.translate_expr_to_formula(g)
                        }
                        Maybe::None => Formula::True,
                    };
                    let mut arm_wp = self.wp_expr_inner(&arm.body, postcondition);
                    if let PatternKind::Ident { name, .. } = &arm.pattern.kind {
                        arm_wp = arm_wp.substitute(&Variable::new(name.as_str()), &scrutinee_smt);
                    }
                    parts.push(Formula::implies(
                        Formula::and([arm_cond, guard_formula]),
                        arm_wp,
                    ));
                }
                Formula::and(parts)
            }
            ExprKind::Try(inner) => {
                // `e?` evaluates `e` (incurring its obligations) and ONLY
                // continues to `postcondition` when `e` produced `Ok`/`Some`.
                // When `e` is a verified contracted call, both its verified
                // postcondition and `is_ok(e)` hold on the fallthrough path.
                let obligations = self.obligations_expr(inner);
                let with_knowledge = match self.call_contract(inner) {
                    Some((_, post_knowledge)) if post_knowledge != Formula::True => {
                        let call_term = self.translate_expr(inner);
                        let is_ok_fact = self.expr_to_formula(&SmtExpr::Apply(
                            Text::from("is_ok"),
                            vec![call_term].into(),
                        ));
                        Formula::implies(
                            Formula::and([post_knowledge, is_ok_fact]),
                            postcondition.clone(),
                        )
                    }
                    _ => postcondition.clone(),
                };
                Formula::and([obligations, with_knowledge])
            }
            ExprKind::Call { func, args, .. }
                if matches!(
                    &func.kind,
                    ExprKind::Path(p)
                        if p.as_ident().is_some_and(|id| matches!(
                            id.as_str(),
                            "panic" | "unreachable" | "abort" | "assert" | "assert_eq" | "assert_ne"
                        ))
                ) =>
            {
                let callee = match &func.kind {
                    ExprKind::Path(p) => p.as_ident().map(|id| id.as_str()).unwrap_or(""),
                    _ => "",
                };
                let args_obl = Formula::and(
                    args.iter()
                        .map(|a| self.obligations_expr(a))
                        .collect::<Vec<_>>(),
                );
                match callee {
                    "panic" | "unreachable" | "abort" => args_obl,
                    "assert" => {
                        if let Some(cond) = args.first() {
                            let cond_formula = self.translate_expr_to_formula(cond);
                            Formula::and([
                                args_obl,
                                Formula::implies(cond_formula, postcondition.clone()),
                            ])
                        } else {
                            Formula::and([args_obl, postcondition.clone()])
                        }
                    }
                    "assert_eq" if args.len() >= 2 => {
                        let eq_formula = Formula::eq(
                            self.translate_expr(&args[0]),
                            self.translate_expr(&args[1]),
                        );
                        Formula::and([
                            args_obl,
                            Formula::implies(eq_formula, postcondition.clone()),
                        ])
                    }
                    "assert_ne" if args.len() >= 2 => {
                        let ne_formula = Formula::Ne(
                            Box::new(self.translate_expr(&args[0])),
                            Box::new(self.translate_expr(&args[1])),
                        );
                        Formula::and([
                            args_obl,
                            Formula::implies(ne_formula, postcondition.clone()),
                        ])
                    }
                    _ => Formula::and([args_obl, postcondition.clone()]),
                }
            }
            ExprKind::Block(block) => self.wp_block(block, postcondition),
            ExprKind::Binary { op, left, right } if op.is_assignment() => {
                // Assignment: wp(x = e, Q) = obligations(e) && Q[x/e].
                // Compound assignments (`+=`, `-=`, `*=`, `/=`, `%=`) update `x`
                // to `x op e` rather than overwriting `x` with `e`, and integer
                // `/=` / `%=` incur a non-zero divisor obligation.
                // An indexed target (`a[i] = e`) contributes its own
                // bounds obligation via the left-side walk.
                let lhs_obligations = if matches!(&left.kind, ExprKind::Path(_)) {
                    Formula::True
                } else {
                    self.obligations_expr(left)
                };
                let rhs_obligations = self.obligations_expr(right);
                let div_guard = if matches!(op, BinOp::DivAssign | BinOp::RemAssign) {
                    let divisor = self.translate_expr(right);
                    let is_ieee_float_div = matches!(op, BinOp::DivAssign)
                        && (self.is_real_ast_expr(left, 0)
                            || self.is_real_ast_expr(right, 0)
                            || Self::is_real_smt_expr(&divisor, 0));
                    if is_ieee_float_div {
                        Formula::True
                    } else {
                        self.label_obligation(
                            VCKind::DivisionByZero,
                            "divisor is non-zero",
                            expr.span,
                            Formula::Ne(Box::new(divisor), Box::new(SmtExpr::int(0))),
                        )
                    }
                } else {
                    Formula::True
                };
                let obligations = Formula::and([lhs_obligations, rhs_obligations, div_guard]);
                if let ExprKind::Path(path) = &left.kind
                    && let Some(seg) = path.segments.first()
                {
                    let var = Variable::new(path_segment_to_str(seg));
                    let rhs_smt = self.translate_expr(right);
                    let lhs_var = SmtExpr::Var(var.clone());
                    let smt_value = match op {
                        BinOp::Assign => rhs_smt,
                        BinOp::AddAssign => SmtExpr::add(lhs_var, rhs_smt),
                        BinOp::SubAssign => SmtExpr::sub(lhs_var, rhs_smt),
                        BinOp::MulAssign => SmtExpr::mul(lhs_var, rhs_smt),
                        BinOp::DivAssign => {
                            SmtExpr::BinOp(SmtBinOp::Div, Box::new(lhs_var), Box::new(rhs_smt))
                        }
                        BinOp::RemAssign => {
                            SmtExpr::BinOp(SmtBinOp::Mod, Box::new(lhs_var), Box::new(rhs_smt))
                        }
                        _ => self.fresh_unknown_term(),
                    };
                    return Formula::and([
                        obligations,
                        postcondition.substitute(&var, &smt_value),
                    ]);
                }
                Formula::and([obligations, postcondition.clone()])
            }
            _ => {
                // Every remaining expression form is a value
                // computation: it does not transform Q, but
                // evaluating it incurs obligations — call-site
                // preconditions, division guards, index bounds — via
                // `obligations_expr`. Weaving them into the RETURNED
                // formula (instead of pushing side-channel VCs, the
                // pre-fix shape) is what lets enclosing `let`
                // substitutions and branch guards give each
                // obligation its real context: a guarded
                // `if b != 0 { divide(a, b) }` discharges, a
                // tail-position `divide(10, 0)` fails (T0657). When
                // the value is a contracted call, its postcondition
                // additionally becomes a hypothesis for Q.
                let obligations = self.obligations_expr(expr);
                let with_knowledge = match self.call_contract(expr) {
                    Some((_, post_knowledge)) if post_knowledge != Formula::True => {
                        Formula::implies(post_knowledge, postcondition.clone())
                    }
                    _ => postcondition.clone(),
                };
                Formula::and([obligations, with_knowledge])
            }
        }
    }

    /// Weakest precondition for inner expression (helper for else branches)
    fn wp_expr_inner(&mut self, expr: &Expr, postcondition: &Formula) -> Formula {
        match &expr.kind {
            ExprKind::Block(block) => self.wp_block(block, postcondition),
            _ => self.wp_expr(expr, postcondition),
        }
    }

    /// Weakest precondition for return statement
    ///
    /// wp(return e, Q) = obligations(e) && Q[result/e]
    ///
    /// Evaluating the returned expression incurs its own woven
    /// obligations (call-site preconditions, division guards …) —
    /// pre-fix they were dropped here entirely, which is how a
    /// tail-position `divide(10, 0)` produced zero obligations
    /// (T0657). When the tail IS a contracted call, its
    /// postcondition becomes a hypothesis for Q.
    fn wp_return(&mut self, value: Option<&Expr>, postcondition: &Formula) -> Formula {
        let result_var = Variable::result();
        match value {
            Some(expr) => {
                let obligations = self.obligations_expr(expr);
                let smt_value = self.translate_expr(expr);
                let substituted = postcondition.substitute(&result_var, &smt_value);
                let with_knowledge = match self.call_contract(expr) {
                    Some((_, post_knowledge)) if post_knowledge != Formula::True => {
                        Formula::implies(post_knowledge, substituted)
                    }
                    _ => substituted,
                };
                Formula::and([obligations, with_knowledge])
            }
            None => {
                // Return unit: substitute result with unit value
                postcondition.substitute(
                    &result_var,
                    &SmtExpr::Apply(Text::from("unit"), List::new()),
                )
            }
        }
    }

    /// Translate condition to formula
    fn translate_condition(&self, cond: &verum_ast::expr::IfCondition) -> Formula {
        let mut formulas = List::new();
        for c in cond.conditions.iter() {
            match c {
                verum_ast::expr::ConditionKind::Expr(expr) => {
                    formulas.push(self.translate_expr_to_formula(expr));
                }
                verum_ast::expr::ConditionKind::Let { pattern, value } => {
                    let smt_value = self.translate_expr(value);
                    formulas.push(self.pattern_match_condition(pattern, &smt_value));
                }
            }
        }
        Formula::and(formulas)
    }

    /// Generate pattern match condition
    fn pattern_match_condition(&self, pattern: &Pattern, value: &SmtExpr) -> Formula {
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Ident { .. } => Formula::True,
            PatternKind::Literal(lit) => {
                let lit_smt = self.translate_literal(lit);
                Formula::eq(value.clone(), lit_smt)
            }
            PatternKind::Tuple(patterns) => {
                let mut conditions = List::new();
                for (i, pat) in patterns.iter().enumerate() {
                    let elem = SmtExpr::Apply(
                        Text::from(format!("tuple_{}", i)),
                        vec![value.clone()].into(),
                    );
                    conditions.push(self.pattern_match_condition(pat, &elem));
                }
                Formula::and(conditions)
            }
            PatternKind::Variant { path, data } => {
                // Check constructor tag and match fields
                let tag_name = path
                    .segments
                    .iter()
                    .map(path_segment_to_str)
                    .collect::<List<_>>()
                    .join(".");
                let tag_check = Formula::eq(
                    SmtExpr::Apply(Text::from("tag"), vec![value.clone()].into()),
                    SmtExpr::Apply(tag_name, List::new()),
                );

                let mut conditions = vec![tag_check];
                if let Some(verum_ast::pattern::VariantPatternData::Tuple(fields)) = data {
                    for (i, field) in fields.iter().enumerate() {
                        let field_val = SmtExpr::Apply(
                            Text::from(format!("field_{}", i)),
                            vec![value.clone()].into(),
                        );
                        conditions.push(self.pattern_match_condition(field, &field_val));
                    }
                } else if let Some(verum_ast::pattern::VariantPatternData::Record {
                    fields, ..
                }) = data
                {
                    let variant_name = path
                        .segments
                        .last()
                        .map(path_segment_to_str)
                        .unwrap_or("");
                    for fp in fields.iter() {
                        let bound_name = match &fp.pattern {
                            Maybe::Some(pat) => match &pat.kind {
                                PatternKind::Ident { name, .. } => Some(name.as_str()),
                                _ => None,
                            },
                            Maybe::None => Some(fp.name.as_str()),
                        };
                        if let Some(bound) = bound_name
                            && let Some(preds) = self
                                .symbol_table
                                .variant_field_refinements
                                .get(&(Text::from(variant_name), fp.name.name.clone()))
                        {
                            let bound_expr = SmtExpr::var(bound);
                            for (binder, pred) in preds.iter() {
                                let formula = self
                                    .translate_expr_to_formula(pred)
                                    .substitute(&Variable::new(binder.as_str()), &bound_expr)
                                    .substitute(&Variable::new("it"), &bound_expr)
                                    .substitute(&Variable::new("self"), &bound_expr);
                                conditions.push(formula);
                            }
                        }
                    }
                }
                Formula::and(conditions)
            }
            PatternKind::Or(pats) => {
                Formula::or(pats.iter().map(|p| self.pattern_match_condition(p, value)))
            }
            _ => Formula::True,
        }
    }

    /// Translate expression to SMT expression
    pub fn translate_expr(&self, expr: &Expr) -> SmtExpr {
        match &expr.kind {
            ExprKind::Literal(lit) => self.translate_literal(lit),
            ExprKind::Path(path) => {
                let name = path
                    .segments
                    .iter()
                    .map(path_segment_to_str)
                    .collect::<List<_>>()
                    .join(".");
                // Thread the declared sort through: an untyped
                // variable defaults to Int downstream, which breaks
                // array selects and boolean atoms alike.
                match self.symbol_table.get_variable_type(name.as_str()) {
                    Maybe::Some(ty) => SmtExpr::Var(Variable::typed(name, ty)),
                    Maybe::None => SmtExpr::var(name),
                }
            }
            ExprKind::Binary { op, left, right } => {
                let left_smt = self.translate_expr(left);
                let right_smt = self.translate_expr(right);
                self.translate_binop(*op, left_smt, right_smt)
            }
            ExprKind::Unary { op, expr } => {
                let inner = self.translate_expr(expr);
                self.translate_unop(*op, inner)
            }
            ExprKind::Index { expr: arr, index } => {
                let arr_smt = self.translate_expr(arr);
                let idx_smt = self.translate_expr(index);
                SmtExpr::Select(Box::new(arr_smt), Box::new(idx_smt))
            }
            ExprKind::Tuple(exprs) => {
                let args: List<SmtExpr> = exprs
                    .iter()
                    .map(|e| self.translate_expr(e))
                    .collect::<List<_>>();
                SmtExpr::Apply(Text::from("tuple"), args)
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                // `translate_condition` handles `if let` arms via
                // `pattern_match_condition`. The retired
                // `translate_condition_to_expr` rendered every
                // `if let` condition as the constant `true`, which
                // made the else-branch formula `!true => …` —
                // vacuously provable, a false-`Proved` channel.
                let cond_formula = self.translate_condition(condition);
                let then_smt = self.translate_block_to_expr(then_branch);
                let else_smt = match else_branch {
                    Some(e) => self.translate_expr(e),
                    None => SmtExpr::Apply(Text::from("unit"), List::new()),
                };
                SmtExpr::Ite(
                    Box::new(cond_formula),
                    Box::new(then_smt),
                    Box::new(else_smt),
                )
            }
            ExprKind::Call { func, args, .. } => {
                let func_name = if let ExprKind::Path(path) = &func.kind {
                    path.segments
                        .iter()
                        .map(path_segment_to_str)
                        .collect::<List<_>>()
                        .join(".")
                } else {
                    Text::from("unknown_func")
                };
                let smt_args: List<SmtExpr> = args
                    .iter()
                    .map(|a| self.translate_expr(a))
                    .collect::<List<_>>();
                SmtExpr::Apply(func_name, smt_args)
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let recv_smt = self.translate_expr(receiver);
                if method.as_str() == "len" && args.is_empty() {
                    if let Some(known) = self.known_array_length(receiver) {
                        return known;
                    }
                    return SmtExpr::UnOp(SmtUnOp::Len, verum_common::Heap::new(recv_smt));
                }
                if method.as_str() == "min" && args.len() == 1 {
                    let arg_smt = self.translate_expr(&args[0]);
                    return SmtExpr::Ite(
                        Box::new(Formula::le(recv_smt.clone(), arg_smt.clone())),
                        Box::new(recv_smt),
                        Box::new(arg_smt),
                    );
                }
                if method.as_str() == "max" && args.len() == 1 {
                    let arg_smt = self.translate_expr(&args[0]);
                    return SmtExpr::Ite(
                        Box::new(Formula::ge(recv_smt.clone(), arg_smt.clone())),
                        Box::new(recv_smt),
                        Box::new(arg_smt),
                    );
                }
                let mut all_args = vec![recv_smt];
                all_args.extend(args.iter().map(|a| self.translate_expr(a)));
                SmtExpr::Apply(Text::from(method.as_str()), all_args.into())
            }
            ExprKind::Field { expr, field } => {
                let base = self.translate_expr(expr);
                SmtExpr::Apply(
                    Text::from(format!("field_{}", field.as_str())),
                    vec![base].into(),
                )
            }
            ExprKind::TupleIndex { expr, index } => {
                let base = self.translate_expr(expr);
                SmtExpr::Apply(
                    Text::from(format!("tuple_{index}")),
                    vec![base].into(),
                )
            }
            ExprKind::Block(block) => self.translate_block_to_expr(block),
            ExprKind::Paren(inner) => self.translate_expr(inner),
            ExprKind::Try(inner) => match &inner.kind {
                ExprKind::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } if args.len() == 1 => match method.as_str() {
                    "checked_add" => {
                        SmtExpr::add(self.translate_expr(receiver), self.translate_expr(&args[0]))
                    }
                    "checked_sub" => {
                        SmtExpr::sub(self.translate_expr(receiver), self.translate_expr(&args[0]))
                    }
                    "checked_mul" => {
                        SmtExpr::mul(self.translate_expr(receiver), self.translate_expr(&args[0]))
                    }
                    _ => self.fresh_unknown_term(),
                },
                _ => self.fresh_unknown_term(),
            },
            ExprKind::Cast { expr: inner, ty } => {
                // Integer-to-integer casts preserve the integer value (e.g. `slice.len() as Int`).
                // Never truncate Real -> Int silently.
                let target_ty = self.translate_type(ty);
                match target_ty {
                    VarType::Int => {
                        let inner_smt = self.translate_expr(inner);
                        if !Self::is_real_smt_expr(&inner_smt, 0)
                            && !self.is_real_ast_expr(inner, 0)
                        {
                            inner_smt
                        } else {
                            self.fresh_unknown_term()
                        }
                    }
                    _ => self.fresh_unknown_term(),
                }
            }
            ExprKind::Array(arr_expr) => {
                // An array literal is a REAL term: a store chain over
                // a fresh array base, so `[1,2,3][0] == 1` is a fact
                // the solver computes. Rendering literals as opaque
                // unknowns severed every contract about a
                // literal-initialized array from its contents
                // (`requires sorted(arr)` could never discharge).
                use verum_ast::expr::ArrayExpr;
                let n = self.fresh_unknown.get();
                self.fresh_unknown.set(n + 1);
                let elem_ty = Self::var_type_from_literal(expr)
                    .map(|t| match t {
                        VarType::Array(_, elem) => *elem,
                        other => other,
                    })
                    .unwrap_or(VarType::Int);
                let base = SmtExpr::Var(Variable::typed(
                    format!("{GENERATED_SYMBOL_PREFIX}array!{n}"),
                    VarType::Array(Box::new(VarType::Int), Box::new(elem_ty)),
                ));
                match arr_expr {
                    ArrayExpr::List(elems) => elems.iter().enumerate().fold(
                        base,
                        |acc, (i, e)| {
                            SmtExpr::Store(
                                Box::new(acc),
                                Box::new(SmtExpr::int(i as i64)),
                                Box::new(self.translate_expr(e)),
                            )
                        },
                    ),
                    // Repeat contents are uniform but the count may
                    // be symbolic — the typed fresh base alone is
                    // the sound encoding until a forall axiom is
                    // worth emitting.
                    ArrayExpr::Repeat { .. } => base,
                }
            }
            _ => {
                // Unsupported expression: a FRESH uninterpreted term.
                // Never a shared constant — `unknown() == unknown()`
                // let Z3 prove two unrelated unmodeled expressions
                // equal, a false-`Proved` channel (T0657).
                self.fresh_unknown_term()
            }
        }
    }

    /// Translate expression to formula
    fn translate_expr_to_formula(&self, expr: &Expr) -> Formula {
        let smt_expr = self.translate_expr(expr);
        self.expr_to_formula(&smt_expr)
    }

    /// Convert SMT expression to formula
    ///
    /// Comparison and boolean-connective applications produced by
    /// `translate_binop`/`translate_unop` are decoded STRUCTURALLY
    /// into their `Formula` counterparts. The pre-fix fallback
    /// wrapped them all in the uninterpreted `is_true(...)`
    /// predicate, which severed a branch guard from the identically-
    /// shaped native obligation: `if b != 0 { divide(a, b) }`
    /// produced `is_true(distinct(b,0)) => Ne(b,0)` — an
    /// implication between an opaque UF atom and a real disequality
    /// that Z3 rightly refuted with `is_true(..)=true, b=0` (T0657
    /// guarded-call false failure).
    fn is_bool_smt_expr(expr: &SmtExpr) -> bool {
        match expr {
            SmtExpr::BoolConst(_) => true,
            SmtExpr::Var(v) => matches!(v.ty, Some(VarType::Bool)),
            SmtExpr::Apply(name, _) => matches!(
                name.as_str(),
                "=" | "distinct" | "<" | "<=" | ">" | ">=" | "and" | "or" | "not" | "=>"
            ),
            _ => false,
        }
    }

    fn expr_to_formula(&self, expr: &SmtExpr) -> Formula {
        match expr {
            SmtExpr::BoolConst(b) => {
                if *b {
                    Formula::True
                } else {
                    Formula::False
                }
            }
            SmtExpr::Var(v) => Formula::Var(v.clone()),
            SmtExpr::Apply(name, args) => match (name.as_str(), args.len()) {
                ("=", 2) => {
                    if Self::is_bool_smt_expr(&args[0]) || Self::is_bool_smt_expr(&args[1]) {
                        Formula::Iff(
                            Box::new(self.expr_to_formula(&args[0])),
                            Box::new(self.expr_to_formula(&args[1])),
                        )
                    } else {
                        Formula::Eq(Box::new(args[0].clone()), Box::new(args[1].clone()))
                    }
                }
                ("distinct", 2) => {
                    if Self::is_bool_smt_expr(&args[0]) || Self::is_bool_smt_expr(&args[1]) {
                        Formula::not(Formula::Iff(
                            Box::new(self.expr_to_formula(&args[0])),
                            Box::new(self.expr_to_formula(&args[1])),
                        ))
                    } else {
                        Formula::Ne(Box::new(args[0].clone()), Box::new(args[1].clone()))
                    }
                }
                ("<", 2) => Formula::Lt(Box::new(args[0].clone()), Box::new(args[1].clone())),
                ("<=", 2) => Formula::Le(Box::new(args[0].clone()), Box::new(args[1].clone())),
                (">", 2) => Formula::Gt(Box::new(args[0].clone()), Box::new(args[1].clone())),
                (">=", 2) => Formula::Ge(Box::new(args[0].clone()), Box::new(args[1].clone())),
                ("and", _) => {
                    Formula::and(args.iter().map(|a| self.expr_to_formula(a)))
                }
                ("or", _) => Formula::or(args.iter().map(|a| self.expr_to_formula(a))),
                ("not", 1) => Formula::not(self.expr_to_formula(&args[0])),
                ("=>", 2) => Formula::implies(
                    self.expr_to_formula(&args[0]),
                    self.expr_to_formula(&args[1]),
                ),
                _ => Formula::Predicate(Text::from("is_true"), vec![expr.clone()].into()),
            },
            SmtExpr::Ite(cond, then_e, else_e) => {
                // Boolean ite decodes to (c => then) && (!c => else)
                Formula::and([
                    Formula::implies((**cond).clone(), self.expr_to_formula(then_e)),
                    Formula::implies(
                        Formula::not((**cond).clone()),
                        self.expr_to_formula(else_e),
                    ),
                ])
            }
            _ => Formula::Predicate(Text::from("is_true"), vec![expr.clone()].into()),
        }
    }

    /// Translate block to SMT expression
    fn translate_block_to_expr(&self, block: &Block) -> SmtExpr {
        match &block.expr {
            Some(e) => self.translate_expr(e),
            None => SmtExpr::Apply(Text::from("unit"), List::new()),
        }
    }

    /// Translate literal to SMT expression
    fn translate_literal(&self, lit: &verum_ast::literal::Literal) -> SmtExpr {
        use verum_ast::literal::{LiteralKind, StringLit};
        match &lit.kind {
            LiteralKind::Int(int_lit) => SmtExpr::integer_literal(int_lit),
            LiteralKind::Float(float_lit) => SmtExpr::RealConst(float_lit.value),
            LiteralKind::Bool(b) => SmtExpr::BoolConst(*b),
            LiteralKind::Text(s) => {
                let str_value = match s {
                    StringLit::Regular(s) | StringLit::MultiLine(s) => s,
                };
                SmtExpr::Apply(Text::from(format!("str_{}", str_value)), List::new())
            }
            LiteralKind::Char(c) => SmtExpr::IntConst(*c as i64),
            LiteralKind::ByteChar(b) => SmtExpr::IntConst(*b as i64),
            LiteralKind::ByteString(bytes) => {
                // Represent byte string as uninterpreted for verification
                SmtExpr::Apply(Text::from(format!("bytes_{}", bytes.len())), List::new())
            }
            // Handle other literal kinds as uninterpreted
            LiteralKind::Tagged { tag, content } => SmtExpr::Apply(
                Text::from(format!("tagged_{}_{}", tag, content)),
                List::new(),
            ),
            LiteralKind::InterpolatedString(s) => {
                SmtExpr::Apply(Text::from(format!("interp_{}", s.prefix)), List::new())
            }
            LiteralKind::Contract(c) => {
                SmtExpr::Apply(Text::from(format!("contract_{}", c)), List::new())
            }
            LiteralKind::Composite(c) => {
                SmtExpr::Apply(Text::from(format!("composite_{}", c.tag)), List::new())
            }
            LiteralKind::ContextAdaptive(c) => {
                SmtExpr::Apply(Text::from(format!("adaptive_{:?}", c.kind)), List::new())
            }
        }
    }

    /// Translate binary operator
    fn translate_binop(&self, op: BinOp, left: SmtExpr, right: SmtExpr) -> SmtExpr {
        match op {
            BinOp::Add | BinOp::Concat | BinOp::AddAssign => SmtExpr::add(left, right),
            BinOp::Sub | BinOp::SubAssign => SmtExpr::sub(left, right),
            BinOp::Mul | BinOp::MulAssign => SmtExpr::mul(left, right),
            BinOp::Div | BinOp::DivAssign => {
                SmtExpr::BinOp(SmtBinOp::Div, Box::new(left), Box::new(right))
            }
            BinOp::Rem | BinOp::RemAssign => {
                SmtExpr::BinOp(SmtBinOp::Mod, Box::new(left), Box::new(right))
            }
            BinOp::Pow => SmtExpr::BinOp(SmtBinOp::Pow, Box::new(left), Box::new(right)),
            BinOp::Eq => SmtExpr::Apply(Text::from("="), vec![left, right].into()),
            BinOp::Ne => SmtExpr::Apply(Text::from("distinct"), vec![left, right].into()),
            BinOp::Lt => SmtExpr::Apply(Text::from("<"), vec![left, right].into()),
            BinOp::Le => SmtExpr::Apply(Text::from("<="), vec![left, right].into()),
            BinOp::Gt => SmtExpr::Apply(Text::from(">"), vec![left, right].into()),
            BinOp::Ge => SmtExpr::Apply(Text::from(">="), vec![left, right].into()),
            // "in" as containment - model as member-of for SMT
            BinOp::In => SmtExpr::Apply(Text::from("member"), vec![left, right].into()),
            BinOp::And => SmtExpr::Apply(Text::from("and"), vec![left, right].into()),
            BinOp::Or => SmtExpr::Apply(Text::from("or"), vec![left, right].into()),
            BinOp::Imply => SmtExpr::Apply(Text::from("=>"), vec![left, right].into()),
            BinOp::Iff => {
                // P <-> Q is (P => Q) && (Q => P)
                let l2 = left.clone();
                let r2 = right.clone();
                let fwd = SmtExpr::Apply(Text::from("=>"), vec![left, right].into());
                let bwd = SmtExpr::Apply(Text::from("=>"), vec![r2, l2].into());
                SmtExpr::Apply(Text::from("and"), vec![fwd, bwd].into())
            }
            BinOp::BitAnd | BinOp::BitAndAssign => {
                SmtExpr::Apply(Text::from("bvand"), vec![left, right].into())
            }
            BinOp::BitOr | BinOp::BitOrAssign => {
                SmtExpr::Apply(Text::from("bvor"), vec![left, right].into())
            }
            BinOp::BitXor | BinOp::BitXorAssign => {
                SmtExpr::Apply(Text::from("bvxor"), vec![left, right].into())
            }
            BinOp::Shl | BinOp::ShlAssign => {
                SmtExpr::Apply(Text::from("bvshl"), vec![left, right].into())
            }
            BinOp::Shr | BinOp::ShrAssign => {
                SmtExpr::Apply(Text::from("bvshr"), vec![left, right].into())
            }
            BinOp::Assign => right, // Assignment returns the value
        }
    }

    /// Translate unary operator
    fn translate_unop(&self, op: UnOp, expr: SmtExpr) -> SmtExpr {
        match op {
            UnOp::Not => SmtExpr::Apply(Text::from("not"), vec![expr].into()),
            UnOp::Neg => SmtExpr::UnOp(SmtUnOp::Neg, Box::new(expr)),
            UnOp::BitNot => SmtExpr::Apply(Text::from("bvnot"), vec![expr].into()),
            UnOp::Deref
            | UnOp::Ref
            | UnOp::RefMut
            | UnOp::RefChecked
            | UnOp::RefCheckedMut
            | UnOp::RefUnsafe
            | UnOp::RefUnsafeMut
            | UnOp::Own
            | UnOp::OwnMut => {
                // Reference operations don't change the value semantically
                expr
            }
        }
    }

    fn is_unsigned_int_type(ty: &verum_ast::ty::Type) -> bool {
        use verum_ast::ty::TypeKind;
        match &ty.kind {
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. }
            | TypeKind::Refined { base: inner, .. } => Self::is_unsigned_int_type(inner),
            TypeKind::Path(path) => path.as_ident().is_some_and(|id| {
                matches!(
                    id.as_str(),
                    "USize"
                        | "usize"
                        | "UInt"
                        | "UInt8"
                        | "UInt16"
                        | "UInt32"
                        | "UInt64"
                        | "U8"
                        | "U16"
                        | "U32"
                        | "U64"
                        | "Byte"
                )
            }),
            _ => false,
        }
    }

    /// Translate AST type to variable type
    fn translate_type(&self, ty: &verum_ast::ty::Type) -> VarType {
        use verum_ast::ty::TypeKind;
        match &ty.kind {
            // Primitive source spellings have dedicated AST nodes. Resolve
            // them before the nominal path case, including inside references.
            TypeKind::Bool => VarType::Bool,
            TypeKind::Int => VarType::Int,
            TypeKind::Float => VarType::Real,
            TypeKind::Path(path) => {
                let name = path
                    .segments
                    .iter()
                    .map(path_segment_to_str)
                    .collect::<List<_>>()
                    .join(".");
                {
                    let n = name.as_str();
                    match n {
                        _ if verum_common::well_known_types::type_names::is_signed_integer_type(
                            n,
                        ) || matches!(
                            n,
                            "USize"
                                | "usize"
                                | "UInt"
                                | "UInt8"
                                | "UInt16"
                                | "UInt32"
                                | "UInt64"
                                | "U8"
                                | "U16"
                                | "U32"
                                | "U64"
                                | "Byte"
                        ) =>
                        {
                            VarType::Int
                        }
                        "Bool" | "bool" => VarType::Bool,
                        _ if verum_common::well_known_types::type_names::is_float_type(n) => {
                            VarType::Real
                        }
                        "u8" => VarType::BitVec(8),
                        "u16" => VarType::BitVec(16),
                        "u32" => VarType::BitVec(32),
                        "u64" => VarType::BitVec(64),
                        _ => VarType::Sort(name),
                    }
                }
            }
            TypeKind::Array { element, .. } | TypeKind::Slice(element) => VarType::Array(
                Box::new(VarType::Int),
                Box::new(self.translate_type(element)),
            ),
            TypeKind::Tuple(types) => {
                // For tuples, use an uninterpreted sort
                VarType::Sort(Text::from(format!("Tuple_{}", types.len())))
            }
            // References are transparent for verification sorts: a
            // `&[Int; 10]` variable must carry the Array sort or
            // every `aref[i]` translation dies with "Select requires
            // array"; the reference tier is a memory-safety fact,
            // not a logical one.
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. } => self.translate_type(inner),
            // A refined type's logical sort is its base's.
            TypeKind::Refined { base, .. } => self.translate_type(base),
            _ => VarType::Sort(Text::from("Unknown")),
        }
    }

    /// Extract the loop variable from a pattern
    ///
    /// For patterns like `x`, `(a, b)`, or `Point { x, y }`, extracts
    /// the primary variable for use in loop verification.
    fn extract_pattern_variable(&self, pattern: &Pattern) -> Variable {
        match &pattern.kind {
            PatternKind::Ident { name, .. } => Variable::new(name.as_str()),
            PatternKind::Tuple(patterns) if !patterns.is_empty() => {
                // For tuple patterns, use first element's variable
                self.extract_pattern_variable(&patterns[0])
            }
            PatternKind::Record { fields, .. } => {
                // For struct patterns, use first field's pattern or name
                if let Some(first) = fields.first() {
                    match &first.pattern {
                        Some(pat) => self.extract_pattern_variable(pat),
                        None => Variable::new(first.name.as_str()),
                    }
                } else {
                    self.fresh_iteration_variable(Some(VarType::Int))
                }
            }
            _ => self.fresh_iteration_variable(Some(VarType::Int)),
        }
    }

    /// Extract iteration bounds from a for loop iterator expression
    ///
    /// Returns (start_bound, end_bound, is_range) where:
    /// - For range expressions: actual start/end values
    /// - For collections: symbolic bounds and is_range = false
    fn extract_for_bounds(&self, iter: &Expr) -> (SmtExpr, SmtExpr, bool) {
        match &iter.kind {
            ExprKind::Paren(inner) => self.extract_for_bounds(inner),
            // Range expression: start..end or start..=end
            ExprKind::Range {
                start,
                end,
                inclusive,
            } => {
                let start_expr = match start {
                    Some(s) => self.translate_expr(s),
                    None => SmtExpr::int(0),
                };

                let end_expr = match end {
                    Some(e) => {
                        let e_smt = self.translate_expr(e);
                        if *inclusive {
                            // Inclusive range: end becomes end + 1
                            SmtExpr::add(e_smt, SmtExpr::int(1))
                        } else {
                            e_smt
                        }
                    }
                    None => SmtExpr::var("_iter_end"), // Unbounded
                };

                (start_expr, end_expr, true)
            }

            // Method call like (0..n).rev(), iter.range(), or collection.iter()
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                match method.as_str() {
                    "rev" if args.is_empty() => self.extract_for_bounds(receiver),
                    "iter" | "into_iter" | "iter_mut" => {
                        // Collection iterator - use abstract bounds
                        let collection = self.translate_expr(receiver);
                        (collection, SmtExpr::var("_iter_end"), false)
                    }
                    _ => {
                        let iter_expr = self.translate_expr(iter);
                        (iter_expr, SmtExpr::var("_iter_end"), false)
                    }
                }
            }

            // Direct collection reference
            _ => {
                let iter_expr = self.translate_expr(iter);
                (iter_expr, SmtExpr::var("_iter_end"), false)
            }
        }
    }

    /// Extract array length from a type annotation
    ///
    /// For array types like `[i32; 10]`, extracts the length (10).
    /// For slice types or non-array types, returns None.
    fn extract_type_length(&self, ty: &verum_ast::Type) -> Option<SmtExpr> {
        use verum_ast::TypeKind;

        match &ty.kind {
            TypeKind::Array { size, .. } => {
                // Array with size: [T; N]
                size.as_ref()
                    .map(|size_expr| self.translate_expr(size_expr))
            }
            // A reference to a sized array carries the same length:
            // `&[Int; 10]` indexes exactly like `[Int; 10]`.
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. } => self.extract_type_length(inner),
            TypeKind::Refined { base, .. } => self.extract_type_length(base),
            _ => None, // Not an array type
        }
    }

    /// Extract array length from an array literal expression
    ///
    /// For array literals like `[1, 2, 3]`, returns the length (3).
    /// For repeat expressions like `[0; 10]`, returns the size (10).
    fn extract_array_literal_length(&self, expr: &Expr) -> Option<SmtExpr> {
        use verum_ast::expr::ArrayExpr;

        match &expr.kind {
            ExprKind::Array(arr_expr) => {
                match arr_expr {
                    ArrayExpr::List(elements) => {
                        // Array literal [a, b, c, ...]
                        Some(SmtExpr::int(elements.len() as i64))
                    }
                    ArrayExpr::Repeat { count, .. } => {
                        // Repeat expression [expr; count]
                        Some(self.translate_expr(count))
                    }
                }
            }
            ExprKind::Comprehension { clauses, .. } => {
                use verum_ast::expr::ComprehensionClauseKind;
                if clauses.len() == 1
                    && let ComprehensionClauseKind::For { iter, .. } = &clauses[0].kind
                {
                    let (start, end, is_range) = self.extract_for_bounds(iter);
                    if is_range && start == SmtExpr::int(0) {
                        return Some(end);
                    }
                }
                None
            }
            _ => None, // Not an array literal
        }
    }

    /// Get the length expression for an array expression
    ///
    /// Attempts to resolve the array's length from multiple sources:
    /// 1. Symbol table (if the array is a known variable with tracked length)
    /// 2. Method calls like arr.len()
    /// 3. Field accesses (e.g., self.data)
    /// 4. Uninterpreted len() function as fallback for SMT solving
    ///
    /// Resolves array length for bounds check elimination. Checks symbol table
    /// for known variables with tracked length, method calls like arr.len(),
    /// field accesses, and falls back to uninterpreted len() for SMT solving.
    /// The array's length expression when it is STATICALLY KNOWN —
    /// declared `[T; N]` types, array literals, or a tracked
    /// refinement — and `None` otherwise. Obligation generation
    /// keys on this: a bounds obligation against an unknown length
    /// is unprovable by construction (the uninterpreted `len(arr)`
    /// admits every model), so emitting it would paint every
    /// index on an unrefined `List` red. Until length refinements
    /// flow here, unknown-length indexing carries no bounds
    /// obligation — exactly the pre-T0657 net (which was none).
    fn known_array_length(&self, arr_expr: &Expr) -> Option<SmtExpr> {
        // Source 1: simple variable with a tracked length
        if let ExprKind::Path(path) = &arr_expr.kind {
            let name = path
                .segments
                .iter()
                .map(path_segment_to_str)
                .collect::<List<_>>()
                .join(".");
            if let Maybe::Some(length) = self.symbol_table.get_array_length(name.as_str()) {
                return Some(length);
            }
        }

        // Source 2: field access with a tracked length (e.g. self.data)
        if let ExprKind::Field { expr, field } = &arr_expr.kind
            && let ExprKind::Path(path) = &expr.kind
        {
            let base_name = path
                .segments
                .iter()
                .map(path_segment_to_str)
                .collect::<List<_>>()
                .join(".");
            let full_name = format!("{}.{}", base_name, field.as_str());
            if let Maybe::Some(length) = self.symbol_table.get_array_length(full_name.as_str()) {
                return Some(length);
            }
        }

        None
    }

    /// Push a verification condition.
    ///
    /// Two transforms apply, in order:
    ///
    ///  1. **Precondition wrap (S2 fix).** When a function-scoped
    ///  precondition is armed via `current_precondition`, the
    ///  pushed VC is rewritten as `precondition => vc.formula`.
    ///  This is what makes intermediate VCs (callee preconditions,
    ///  bounds checks, division-by-zero, invariant preservation,
    ///  …) honour the Hoare triple — without this wrap a function
    ///  `fn caller(x: Int{>0}) { helper(x) }` would push a raw
    ///  `x > 0` obligation that SMT couldn't discharge from no
    ///  premises, even though the caller's signature already
    ///  established `x > 0`.
    ///  2. **Function-name attachment.** Carries the enclosing
    ///  function name through for diagnostic / dispatch purposes.
    fn push_vc(&mut self, mut vc: VerificationCondition) {
        if let Maybe::Some(p) = &self.current_precondition {
            vc.formula = Formula::implies(p.clone(), vc.formula);
        }
        if let Maybe::Some(func_name) = &self.current_function {
            self.vcs.push(vc.with_function(func_name.clone()));
        } else {
            self.vcs.push(vc);
        }
    }

    /// Translate a contract expression to a formula
    fn translate_contract(&self, expr: &Expr) -> Formula {
        self.translate_expr_to_formula(expr)
    }

    /// Extract contract (precondition, postcondition) from function
    ///
    /// Parses contract specifications from function attributes and body.
    /// Supports:
    /// - @requires(expr) attributes for preconditions
    /// - @ensures(expr) attributes for postconditions
    /// - @invariant(expr) attributes for loop invariants
    /// - @decreases(expr) attributes for termination measures
    /// - contract#"requires ...; ensures ..." literals in function body
    ///
    /// # Design by Contract (DbC)
    ///
    /// Follows Bertrand Meyer's Design by Contract:
    /// - Preconditions: What the caller must ensure before the call
    /// - Postconditions: What the callee guarantees after the call
    /// - Invariants: What remains true throughout execution
    fn extract_contract(&self, func: &FunctionDecl) -> (Formula, Formula) {
        let mut preconditions = List::new();
        let mut postconditions = List::new();

        // Modern clause syntax first: `fn f(...) requires P ensures Q`
        // parses into the `FunctionDecl.requires` / `.ensures` FIELDS.
        // Pre-fix this function read only the legacy `@requires` /
        // `@ensures` ATTRIBUTE spelling, so every field-declared
        // contract arrived here as `Formula::True` — the wp engine
        // saw no precondition to check at call sites and no
        // postcondition to establish (T0657).
        for req in func.requires.iter() {
            preconditions.push(self.parse_contract_expr(req, ContractContext::Precondition));
        }
        for ens in func.ensures.iter() {
            postconditions.push(self.parse_contract_expr(ens, ContractContext::Postcondition));
        }

        // Inline refinement types are contracts too: a parameter
        // `m: Int{> 0}` carries the precondition `m > 0`, and a
        // return `-> Int{>= 0}` the postcondition `result >= 0`.
        // Without them a division guard inside the body reported
        // `m = 0` as a "counterexample" the type system already
        // excludes.
        for param in func.params.iter() {
            if let verum_ast::decl::FunctionParamKind::Regular { pattern, ty, .. } = &param.kind
                && let PatternKind::Ident { name, .. } = &pattern.kind
            {
                if let Some(f) =
                    self.refinement_predicate_formula(ty, &SmtExpr::Var(Variable::new(name.as_str())))
                {
                    preconditions.push(f);
                }
            }
        }
        if let Maybe::Some(ret_ty) = &func.return_type
            && let Some(f) =
                self.refinement_predicate_formula(ret_ty, &SmtExpr::Var(Variable::result()))
        {
            postconditions.push(f);
        }

        // Parse contract attributes: @requires, @ensures, @invariant, @decreases
        for attr in func.attributes.iter() {
            match attr.name.as_str() {
                "requires" => {
                    if let Some(args) = &attr.args {
                        for arg in args.iter() {
                            let formula =
                                self.parse_contract_expr(arg, ContractContext::Precondition);
                            preconditions.push(formula);
                        }
                    }
                }
                "ensures" => {
                    if let Some(args) = &attr.args {
                        for arg in args.iter() {
                            let formula =
                                self.parse_contract_expr(arg, ContractContext::Postcondition);
                            postconditions.push(formula);
                        }
                    }
                }
                "invariant" => {
                    // Loop invariants are handled separately during loop processing
                    // Store for later use in wp_expr for loops
                    if let Some(args) = &attr.args {
                        for arg in args.iter() {
                            let formula = self.parse_contract_expr(arg, ContractContext::Invariant);
                            // Add as both pre and post for method-level invariants
                            preconditions.push(formula.clone());
                            postconditions.push(formula);
                        }
                    }
                }
                "decreases" => {
                    // Termination measures - handled by termination checker
                    // Generate termination VCs during loop analysis
                }
                "verify" => {
                    // @verify(proof) or @verify(check) - verification level attribute
                    // This affects the verification level, not the contract itself
                }
                _ => {
                    // Unknown attribute - check if it's a contract literal in disguise
                }
            }
        }

        // Parse contract literals from function body if present
        if let Some(body) = &func.body
            && let verum_ast::decl::FunctionBody::Block(block) = body
        {
            // Look for contract literals in the first statements
            for stmt in block.stmts.iter() {
                if let StmtKind::Expr { expr, .. } = &stmt.kind
                    && let ExprKind::Literal(lit) = &expr.kind
                    && let verum_ast::literal::LiteralKind::Contract(contract_text) = &lit.kind
                {
                    let text_ref = Text::from(contract_text.clone());
                    let (pre, post) = self.parse_contract_literal(&text_ref);
                    preconditions.extend(pre);
                    postconditions.extend(post);
                }
            }
        }

        // Combine all preconditions and postconditions
        let precondition = if preconditions.is_empty() {
            Formula::True
        } else {
            Formula::and(preconditions)
        };

        let postcondition = if postconditions.is_empty() {
            Formula::True
        } else {
            Formula::and(postconditions)
        };

        (precondition, postcondition)
    }

    /// Parse a contract expression from an AST expression
    ///
    /// Handles special contract constructs like:
    /// - old(expr): Value of expression at function entry
    /// - result: Return value in postconditions
    /// - forall x: T. P(x): Universal quantification
    /// - exists x: T. P(x): Existential quantification
    fn parse_contract_expr(&self, expr: &Expr, context: ContractContext) -> Formula {
        match &expr.kind {
            // Handle old(expr) - value at function entry
            ExprKind::Call { func, args, .. } => {
                if let ExprKind::Path(path) = &func.kind {
                    let func_name = path
                        .segments
                        .iter()
                        .map(path_segment_to_str)
                        .collect::<List<_>>()
                        .join(".");

                    match func_name.as_str() {
                        "old" => {
                            // old(expr) captures value at function entry
                            if let Some(arg) = args.first() {
                                let inner_smt = self.translate_expr(arg);
                                // Wrap with old() marker for postcondition handling
                                return Formula::Predicate(
                                    Text::from("old"),
                                    vec![inner_smt].into(),
                                );
                            }
                        }
                        "forall" => {
                            // forall quantification
                            let args_list = List::from(args.clone());
                            return self.parse_quantified_expr(&args_list, true);
                        }
                        "exists" => {
                            // exists quantification
                            let args_list = List::from(args.clone());
                            return self.parse_quantified_expr(&args_list, false);
                        }
                        _ => {}
                    }
                }
                // Regular function call in contract
                let smt_expr = self.translate_expr(expr);
                self.expr_to_formula(&smt_expr)
            }

            // Handle result - return value in postconditions
            ExprKind::Path(path) => {
                let name = path
                    .segments
                    .iter()
                    .map(path_segment_to_str)
                    .collect::<List<_>>()
                    .join(".");

                if name.as_str() == "result" && context == ContractContext::Postcondition {
                    Formula::Var(Variable::result())
                } else {
                    let smt_expr = self.translate_expr(expr);
                    self.expr_to_formula(&smt_expr)
                }
            }

            // Comparison operators become formula comparisons
            ExprKind::Binary { op, left, right } => {
                let left_smt = self.translate_expr(left);
                let right_smt = self.translate_expr(right);

                match op {
                    BinOp::Eq => Formula::eq(left_smt, right_smt),
                    BinOp::Ne => Formula::Ne(Box::new(left_smt), Box::new(right_smt)),
                    BinOp::Lt => Formula::lt(left_smt, right_smt),
                    BinOp::Le => Formula::le(left_smt, right_smt),
                    BinOp::Gt => Formula::gt(left_smt, right_smt),
                    BinOp::Ge => Formula::ge(left_smt, right_smt),
                    BinOp::And => {
                        let left_formula = self.parse_contract_expr(left, context);
                        let right_formula = self.parse_contract_expr(right, context);
                        Formula::and([left_formula, right_formula])
                    }
                    BinOp::Or => {
                        let left_formula = self.parse_contract_expr(left, context);
                        let right_formula = self.parse_contract_expr(right, context);
                        Formula::or([left_formula, right_formula])
                    }
                    BinOp::Imply => {
                        let left_formula = self.parse_contract_expr(left, context);
                        let right_formula = self.parse_contract_expr(right, context);
                        Formula::implies(left_formula, right_formula)
                    }
                    _ => {
                        // Arithmetic operators - treat as predicate
                        let smt_expr = self.translate_expr(expr);
                        self.expr_to_formula(&smt_expr)
                    }
                }
            }

            // First-class quantifiers (`forall i in 0..n => P`,
            // `exists x: T. P`) — the grammar's `forall_expr` /
            // `exists_expr` productions. Pre-fix only the legacy
            // `forall(x, body)` CALL spelling translated; the
            // first-class form fell to the default arm and became a
            // fresh uninterpreted term — every contract written in
            // the documented syntax was silently unprovable.
            ExprKind::Forall { bindings, body } => {
                self.translate_quantifier(bindings, body, context, true)
            }
            ExprKind::Exists { bindings, body } => {
                self.translate_quantifier(bindings, body, context, false)
            }

            // Unary not becomes formula negation
            ExprKind::Unary {
                op: UnOp::Not,
                expr: inner,
            } => {
                let inner_formula = self.parse_contract_expr(inner, context);
                Formula::not(inner_formula)
            }

            // Parenthesized expression
            ExprKind::Paren(inner) => self.parse_contract_expr(inner, context),

            // Literal values
            ExprKind::Literal(lit) => {
                let smt_expr = self.translate_literal(lit);
                self.expr_to_formula(&smt_expr)
            }

            // Default: translate to SMT and convert to formula
            _ => {
                let smt_expr = self.translate_expr(expr);
                self.expr_to_formula(&smt_expr)
            }
        }
    }

    /// Parse a quantified expression (forall or exists)
    ///
    /// Supports multiple formats:
    /// - `forall(x, y, body)` - simple variable binding
    /// - `forall(x: Int, y: Bool, body)` - typed variable binding
    /// - `forall(|x: Int, y: Bool| body)` - closure-style binding
    /// - `forall([x, y], body)` - array-style binding with implicit types
    ///
    /// Parses quantified expressions in contracts. Supports multiple binding styles:
    /// forall(x, y, body), forall(x: Int, y: Bool, body), forall(|x: Int| body),
    /// and forall([x, y], body) with implicit types.
    fn parse_quantified_expr(&self, args: &List<Expr>, is_forall: bool) -> Formula {
        if args.is_empty() {
            return Formula::True;
        }

        // Check for closure-style quantification: forall(|x: Int| body)
        if args.len() == 1 {
            if let ExprKind::Closure { params, body, .. } = &args[0].kind {
                let bound_vars = self.extract_closure_params(params);
                let body_formula = self.parse_contract_expr(body, ContractContext::Invariant);
                return if is_forall {
                    Formula::Forall(bound_vars, Box::new(body_formula))
                } else {
                    Formula::Exists(bound_vars, Box::new(body_formula))
                };
            }
        }

        // The last argument is the body
        let Some(body) = args.last() else {
            return Formula::True;
        };
        let body_formula = self.parse_contract_expr(body, ContractContext::Invariant);

        // Extract bound variables from all earlier arguments
        let mut bound_vars = List::new();
        for arg in args.iter().take(args.len().saturating_sub(1)) {
            match &arg.kind {
                // Simple variable: forall(x, body)
                ExprKind::Path(path) => {
                    let name = path
                        .segments
                        .iter()
                        .map(path_segment_to_str)
                        .collect::<List<_>>()
                        .join(".");
                    bound_vars.push(Variable::new(name));
                }

                // Typed variable using cast syntax: forall(x as Int, body)
                // The `as` cast can be used to specify the type of a quantified variable
                ExprKind::Cast { expr, ty } => {
                    if let ExprKind::Path(path) = &expr.kind {
                        let name = path
                            .segments
                            .iter()
                            .map(path_segment_to_str)
                            .collect::<List<_>>()
                            .join(".");
                        let var_type = self.type_to_var_type(ty);
                        bound_vars.push(Variable::typed(name, var_type));
                    }
                }

                // Function call that might represent typed binding: Int(x)
                // Some systems use constructor-style syntax for typed quantification
                ExprKind::Call { func, args, .. } => {
                    if let ExprKind::Path(type_path) = &func.kind {
                        let type_name = type_path
                            .segments
                            .iter()
                            .map(path_segment_to_str)
                            .collect::<List<_>>()
                            .join(".");
                        let n = type_name.as_str();
                        let var_type = match n {
                            _ if verum_common::well_known_types::type_names::is_integer_type(n) => {
                                VarType::Int
                            }
                            "Bool" => VarType::Bool,
                            _ if verum_common::well_known_types::type_names::is_float_type(n)
                                || n == "Real" =>
                            {
                                VarType::Real
                            }
                            _ => VarType::Sort(Text::from(type_name)),
                        };
                        // Extract variable names from arguments
                        for arg in args.iter() {
                            if let ExprKind::Path(var_path) = &arg.kind {
                                let var_name = var_path
                                    .segments
                                    .iter()
                                    .map(path_segment_to_str)
                                    .collect::<List<_>>()
                                    .join(".");
                                bound_vars.push(Variable::typed(var_name, var_type.clone()));
                            }
                        }
                    }
                }

                // Tuple of variables: forall((x, y), body)
                ExprKind::Tuple(elements) => {
                    for elem in elements.iter() {
                        if let ExprKind::Path(path) = &elem.kind {
                            let name = path
                                .segments
                                .iter()
                                .map(path_segment_to_str)
                                .collect::<List<_>>()
                                .join(".");
                            bound_vars.push(Variable::new(name));
                        }
                    }
                }

                // Array of variables: forall([x, y], body)
                ExprKind::Array(array_expr) => {
                    // Handle both List and Repeat variants of ArrayExpr
                    if let verum_ast::ArrayExpr::List(elements) = array_expr {
                        for elem in elements.iter() {
                            if let ExprKind::Path(path) = &elem.kind {
                                let name = path
                                    .segments
                                    .iter()
                                    .map(path_segment_to_str)
                                    .collect::<List<_>>()
                                    .join(".");
                                bound_vars.push(Variable::new(name));
                            }
                        }
                    }
                    // Repeat variant doesn't make sense for variable binding
                }

                _ => {
                    // Unknown format - try to extract free variables from the expression
                    // This handles cases like forall(x > 0, body) where we need to
                    // infer that x is the bound variable
                }
            }
        }

        if bound_vars.is_empty() {
            // No explicit bound variables found - return body as-is
            // This handles malformed quantifiers gracefully
            body_formula
        } else if is_forall {
            Formula::Forall(bound_vars, Box::new(body_formula))
        } else {
            Formula::Exists(bound_vars, Box::new(body_formula))
        }
    }

    /// Extract bound variables from closure parameters
    fn extract_closure_params(&self, params: &[verum_ast::expr::ClosureParam]) -> List<Variable> {
        let mut bound_vars = List::new();
        for param in params {
            if let PatternKind::Ident { name, .. } = &param.pattern.kind {
                let var_type = param
                    .ty
                    .as_ref()
                    .map(|t| self.type_to_var_type(t))
                    .unwrap_or(VarType::Int);
                bound_vars.push(Variable::typed(name.to_string(), var_type));
            }
        }
        bound_vars
    }

    /// Extract variable type from type expression
    // Unwired type-extraction helper — parked; T0132.
    #[allow(dead_code)]
    fn extract_var_type(&self, type_expr: &Expr) -> VarType {
        if let ExprKind::Path(path) = &type_expr.kind {
            let name = path
                .segments
                .iter()
                .map(path_segment_to_str)
                .collect::<List<_>>()
                .join(".");
            {
                let n = name.as_str();
                match n {
                    _ if verum_common::well_known_types::type_names::is_integer_type(n) => {
                        VarType::Int
                    }
                    "Bool" => VarType::Bool,
                    _ if verum_common::well_known_types::type_names::is_float_type(n)
                        || n == "Real" =>
                    {
                        VarType::Real
                    }
                    _ => VarType::Sort(Text::from(name)),
                }
            }
        } else {
            VarType::Int // Default to Int for unknown types
        }
    }

    /// Convert AST type to VarType
    fn type_to_var_type(&self, ty: &verum_ast::ty::Type) -> VarType {
        use verum_ast::ty::TypeKind;
        match &ty.kind {
            TypeKind::Int => VarType::Int,
            TypeKind::Bool => VarType::Bool,
            TypeKind::Float => VarType::Real,
            TypeKind::Path(path) => {
                let name = path
                    .segments
                    .iter()
                    .map(path_segment_to_str)
                    .collect::<List<_>>()
                    .join(".");
                {
                    let n = name.as_str();
                    match n {
                        _ if verum_common::well_known_types::type_names::is_integer_type(n) => {
                            VarType::Int
                        }
                        "Bool" => VarType::Bool,
                        _ if verum_common::well_known_types::type_names::is_float_type(n)
                            || n == "Real" =>
                        {
                            VarType::Real
                        }
                        _ => VarType::Sort(Text::from(name)),
                    }
                }
            }
            _ => VarType::Int,
        }
    }

    /// Parse a contract literal string
    ///
    /// Format: contract#"requires expr1; ensures expr2; ..."
    ///
    /// Supported clauses:
    /// - requires: Precondition
    /// - ensures: Postcondition
    /// - modifies: Frame condition (what may be modified)
    /// - decreases: Termination measure
    fn parse_contract_literal(&self, content: &Text) -> (List<Formula>, List<Formula>) {
        let mut preconditions = List::new();
        let mut postconditions = List::new();

        // Split by semicolons and process each clause
        for clause in content.as_str().split(';') {
            let clause = clause.trim();
            if clause.is_empty() {
                continue;
            }

            // Parse clause type and expression
            if let Some(expr_str) = clause.strip_prefix("requires").map(str::trim) {
                let formula = self.parse_contract_string(expr_str, ContractContext::Precondition);
                preconditions.push(formula);
            } else if let Some(expr_str) = clause.strip_prefix("ensures").map(str::trim) {
                let formula = self.parse_contract_string(expr_str, ContractContext::Postcondition);
                postconditions.push(formula);
            } else if let Some(expr_str) = clause.strip_prefix("invariant").map(str::trim) {
                let formula = self.parse_contract_string(expr_str, ContractContext::Invariant);
                // Invariants go into both pre and post
                preconditions.push(formula.clone());
                postconditions.push(formula);
            } else if clause.starts_with("modifies") {
                // Frame conditions - track which locations may be modified
                // For now, skip - would need frame condition support
            } else if clause.starts_with("decreases") {
                // Termination measures - handled by termination checker
            }
        }

        (preconditions, postconditions)
    }

    /// Parse a contract expression string into a Formula
    ///
    /// This performs simple expression parsing for contract strings.
    /// For complex expressions, use the full parser.
    fn parse_contract_string(&self, expr_str: &str, context: ContractContext) -> Formula {
        let expr_str = expr_str.trim();

        // Handle result keyword in postconditions
        if expr_str == "result" && context == ContractContext::Postcondition {
            return Formula::Var(Variable::result());
        }

        // Handle old(expr) pattern
        if let Some(inner) = expr_str
            .strip_prefix("old(")
            .and_then(|s| s.strip_suffix(')'))
        {
            let inner_formula =
                self.parse_contract_string(inner.trim(), ContractContext::Precondition);
            // Mark as old value
            match inner_formula {
                Formula::Var(v) => {
                    return Formula::Predicate(Text::from("old"), vec![SmtExpr::Var(v)].into());
                }
                _ => return inner_formula,
            }
        }

        // Handle comparison operators
        if let Some((left, right)) = expr_str.split_once(">=") {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return Formula::ge(left_smt, right_smt);
        }
        if let Some((left, right)) = expr_str.split_once("<=") {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return Formula::le(left_smt, right_smt);
        }
        if let Some((left, right)) = expr_str.split_once("!=") {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return Formula::Ne(Box::new(left_smt), Box::new(right_smt));
        }
        if let Some((left, right)) = expr_str.split_once("==") {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return Formula::eq(left_smt, right_smt);
        }
        if let Some((left, right)) = expr_str.split_once('>') {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return Formula::gt(left_smt, right_smt);
        }
        if let Some((left, right)) = expr_str.split_once('<') {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return Formula::lt(left_smt, right_smt);
        }

        // Handle logical operators
        if let Some((left, right)) = expr_str.split_once("&&") {
            let left_formula = self.parse_contract_string(left.trim(), context);
            let right_formula = self.parse_contract_string(right.trim(), context);
            return Formula::and([left_formula, right_formula]);
        }
        if let Some((left, right)) = expr_str.split_once("||") {
            let left_formula = self.parse_contract_string(left.trim(), context);
            let right_formula = self.parse_contract_string(right.trim(), context);
            return Formula::or([left_formula, right_formula]);
        }
        if let Some((left, right)) = expr_str.split_once("=>") {
            let left_formula = self.parse_contract_string(left.trim(), context);
            let right_formula = self.parse_contract_string(right.trim(), context);
            return Formula::implies(left_formula, right_formula);
        }

        // Handle negation
        if let Some(inner) = expr_str.strip_prefix('!') {
            let inner_formula = self.parse_contract_string(inner.trim(), context);
            return Formula::not(inner_formula);
        }

        // Handle forall
        if let Some(rest) = expr_str.strip_prefix("forall") {
            return self.parse_quantifier_string(rest.trim(), true, context);
        }

        // Handle exists
        if let Some(rest) = expr_str.strip_prefix("exists") {
            return self.parse_quantifier_string(rest.trim(), false, context);
        }

        // Parse as simple expression and convert to formula
        let smt_expr = self.parse_simple_expr(expr_str);
        self.expr_to_formula(&smt_expr)
    }

    /// Parse a simple arithmetic expression from a string
    fn parse_simple_expr(&self, expr_str: &str) -> SmtExpr {
        let expr_str = expr_str.trim();

        // Handle result keyword
        if expr_str == "result" {
            return SmtExpr::Var(Variable::result());
        }

        // Handle integer literals
        if let Ok(n) = expr_str.parse::<i64>() {
            return SmtExpr::int(n);
        }

        // Handle boolean literals
        if expr_str == "true" {
            return SmtExpr::bool(true);
        }
        if expr_str == "false" {
            return SmtExpr::bool(false);
        }

        // Handle parenthesized expressions
        if expr_str.starts_with('(') && expr_str.ends_with(')') {
            return self.parse_simple_expr(&expr_str[1..expr_str.len() - 1]);
        }

        // Handle binary arithmetic operators (simple left-to-right parsing)
        if let Some((left, right)) = expr_str.rsplit_once('+') {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return SmtExpr::add(left_smt, right_smt);
        }
        // Check for subtraction, but not negative numbers
        if let Some((left, right)) = expr_str.rsplit_once('-')
            && !left.is_empty()
        {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return SmtExpr::sub(left_smt, right_smt);
        }
        if let Some((left, right)) = expr_str.rsplit_once('*') {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return SmtExpr::mul(left_smt, right_smt);
        }
        if let Some((left, right)) = expr_str.rsplit_once('/') {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return SmtExpr::BinOp(SmtBinOp::Div, Box::new(left_smt), Box::new(right_smt));
        }
        if let Some((left, right)) = expr_str.rsplit_once('%') {
            let left_smt = self.parse_simple_expr(left.trim());
            let right_smt = self.parse_simple_expr(right.trim());
            return SmtExpr::BinOp(SmtBinOp::Mod, Box::new(left_smt), Box::new(right_smt));
        }

        // Handle function calls: name(args)
        if let Some(paren_idx) = expr_str.find('(')
            && expr_str.ends_with(')')
        {
            let func_name = expr_str[..paren_idx].trim();
            let args_str = &expr_str[paren_idx + 1..expr_str.len() - 1];
            let args: List<SmtExpr> = args_str
                .split(',')
                .filter(|s| !s.trim().is_empty())
                .map(|s| self.parse_simple_expr(s.trim()))
                .collect();
            return SmtExpr::Apply(Text::from(func_name), args);
        }

        // Handle field access: expr.field
        if let Some((base, field)) = expr_str.rsplit_once('.') {
            // Check if this might be a floating point number
            if base.chars().all(|c| c.is_ascii_digit())
                && field.chars().all(|c| c.is_ascii_digit())
                && let Ok(f) = expr_str.parse::<f64>()
            {
                return SmtExpr::RealConst(f);
            }
            let base_smt = self.parse_simple_expr(base.trim());
            return SmtExpr::Apply(
                Text::from(format!("field_{}", field.trim())),
                vec![base_smt].into(),
            );
        }

        // Handle array index: expr[idx]
        if let Some(bracket_idx) = expr_str.find('[')
            && expr_str.ends_with(']')
        {
            let arr_name = expr_str[..bracket_idx].trim();
            let idx_str = &expr_str[bracket_idx + 1..expr_str.len() - 1];
            let arr_smt = self.parse_simple_expr(arr_name);
            let idx_smt = self.parse_simple_expr(idx_str.trim());
            return SmtExpr::Select(Box::new(arr_smt), Box::new(idx_smt));
        }

        // Default: treat as variable
        SmtExpr::var(expr_str)
    }

    /// Parse a quantifier string expression
    ///
    /// Formats:
    /// - "x: Int. body" - explicit type
    /// - "x. body" - inferred type
    /// - "(x: Int, y: Int). body" - multiple variables
    fn parse_quantifier_string(
        &self,
        rest: &str,
        is_forall: bool,
        context: ContractContext,
    ) -> Formula {
        let rest = rest.trim();

        // Find the dot separating variables from body
        let dot_idx = match rest.find('.') {
            Some(idx) => idx,
            None => return Formula::True, // Invalid format
        };

        let vars_part = rest[..dot_idx].trim();
        let body_part = rest[dot_idx + 1..].trim();

        // Parse bound variables
        let mut bound_vars = List::new();

        // Remove surrounding parens if present
        let vars_str = if vars_part.starts_with('(') && vars_part.ends_with(')') {
            &vars_part[1..vars_part.len() - 1]
        } else {
            vars_part
        };

        // Parse each variable declaration
        for var_decl in vars_str.split(',') {
            let var_decl = var_decl.trim();
            if let Some((name, ty_str)) = var_decl.split_once(':') {
                let name = name.trim();
                let ty = self.parse_var_type_string(ty_str.trim());
                bound_vars.push(Variable::typed(name, ty));
            } else {
                // No type annotation - default to Int
                bound_vars.push(Variable::typed(var_decl, VarType::Int));
            }
        }

        // Parse the body
        let body_formula = self.parse_contract_string(body_part, context);

        if bound_vars.is_empty() {
            body_formula
        } else if is_forall {
            Formula::Forall(bound_vars, Box::new(body_formula))
        } else {
            Formula::Exists(bound_vars, Box::new(body_formula))
        }
    }

    /// Parse a type string to VarType
    fn parse_var_type_string(&self, ty_str: &str) -> VarType {
        let s = ty_str.trim();
        match s {
            _ if verum_common::well_known_types::type_names::is_integer_type(s)
                && !verum_common::well_known_types::type_names::is_unsigned_integer_type(s) =>
            {
                VarType::Int
            }
            "Bool" | "bool" => VarType::Bool,
            _ if verum_common::well_known_types::type_names::is_float_type(s) || s == "Real" => {
                VarType::Real
            }
            "u8" => VarType::BitVec(8),
            "u16" => VarType::BitVec(16),
            "u32" => VarType::BitVec(32),
            "u64" => VarType::BitVec(64),
            other => VarType::Sort(Text::from(other)),
        }
    }

    /// Generate verification conditions from extracted contracts
    ///
    /// Creates VCs for:
    /// - Precondition checking at function entry
    /// - Postcondition checking at function exit
    /// - Frame condition preservation
    pub fn generate_contract_vcs(
        &mut self,
        func: &FunctionDecl,
        precondition: &Formula,
        _postcondition: &Formula,
    ) {
        let func_name = func.name.as_str();
        let location = SourceLocation::from_span(func.span, self.source_file.clone());

        // VC 1: Precondition is consistent (not false)
        if *precondition != Formula::True {
            let pre_consistency_vc = VerificationCondition::new(
                Formula::not(Formula::eq(
                    SmtExpr::var("precondition_consistent"),
                    SmtExpr::bool(false),
                )),
                location.clone(),
                VCKind::Precondition,
                format!("Function '{}' precondition is satisfiable", func_name),
            )
            .with_function(func_name);
            self.vcs.push(pre_consistency_vc);
        }

        // VC 2: Postcondition is achievable given precondition
        // This is the main function VC: Pre => wp(body, Post)
        // Already generated in generate_vcs()
    }

    /// Handle old() expressions in postconditions
    ///
    /// Transforms postcondition formulas by:
    /// - Replacing old(x) with x_old (parameter snapshot)
    /// - Setting up parameter snapshots at function entry
    pub fn setup_old_values(&self, params: &[Text]) -> Map<Text, Variable> {
        let mut old_vars = Map::new();
        for param in params {
            let old_name = Text::from(format!("{}_old", param));
            old_vars.insert(param.clone(), Variable::new(old_name));
        }
        old_vars
    }

    /// Transform a postcondition formula to handle old() references
    ///
    /// Replaces old(expr) predicates with references to snapshot variables
    pub fn transform_old_in_postcondition(
        &self,
        formula: &Formula,
        old_vars: &Map<Text, Variable>,
    ) -> Formula {
        match formula {
            Formula::Predicate(name, args) if name.as_str() == "old" => {
                // Transform old(x) to x_old
                if let Some(SmtExpr::Var(v)) = args.first()
                    && let Some(old_var) = old_vars.get(&v.name)
                {
                    return Formula::Var(old_var.clone());
                }
                formula.clone()
            }
            Formula::Not(inner) => Formula::Not(Box::new(
                self.transform_old_in_postcondition(inner, old_vars),
            )),
            Formula::And(formulas) => Formula::And(
                formulas
                    .iter()
                    .map(|f| self.transform_old_in_postcondition(f, old_vars))
                    .collect(),
            ),
            Formula::Or(formulas) => Formula::Or(
                formulas
                    .iter()
                    .map(|f| self.transform_old_in_postcondition(f, old_vars))
                    .collect(),
            ),
            Formula::Implies(ante, cons) => Formula::Implies(
                Box::new(self.transform_old_in_postcondition(ante, old_vars)),
                Box::new(self.transform_old_in_postcondition(cons, old_vars)),
            ),
            Formula::Iff(left, right) => Formula::Iff(
                Box::new(self.transform_old_in_postcondition(left, old_vars)),
                Box::new(self.transform_old_in_postcondition(right, old_vars)),
            ),
            Formula::Forall(vars, inner) => Formula::Forall(
                vars.clone(),
                Box::new(self.transform_old_in_postcondition(inner, old_vars)),
            ),
            Formula::Exists(vars, inner) => Formula::Exists(
                vars.clone(),
                Box::new(self.transform_old_in_postcondition(inner, old_vars)),
            ),
            Formula::Eq(left, right) => Formula::Eq(
                Box::new(self.transform_old_in_expr(left, old_vars)),
                Box::new(self.transform_old_in_expr(right, old_vars)),
            ),
            Formula::Ne(left, right) => Formula::Ne(
                Box::new(self.transform_old_in_expr(left, old_vars)),
                Box::new(self.transform_old_in_expr(right, old_vars)),
            ),
            Formula::Lt(left, right) => Formula::Lt(
                Box::new(self.transform_old_in_expr(left, old_vars)),
                Box::new(self.transform_old_in_expr(right, old_vars)),
            ),
            Formula::Le(left, right) => Formula::Le(
                Box::new(self.transform_old_in_expr(left, old_vars)),
                Box::new(self.transform_old_in_expr(right, old_vars)),
            ),
            Formula::Gt(left, right) => Formula::Gt(
                Box::new(self.transform_old_in_expr(left, old_vars)),
                Box::new(self.transform_old_in_expr(right, old_vars)),
            ),
            Formula::Ge(left, right) => Formula::Ge(
                Box::new(self.transform_old_in_expr(left, old_vars)),
                Box::new(self.transform_old_in_expr(right, old_vars)),
            ),
            Formula::Labeled(id, inner) => Formula::Labeled(
                *id,
                Box::new(self.transform_old_in_postcondition(inner, old_vars)),
            ),
            _ => formula.clone(),
        }
    }

    /// Transform old() references in SMT expressions
    fn transform_old_in_expr(&self, expr: &SmtExpr, old_vars: &Map<Text, Variable>) -> SmtExpr {
        match expr {
            SmtExpr::Apply(name, args) if name.as_str() == "old" => {
                if let Some(SmtExpr::Var(v)) = args.first()
                    && let Some(old_var) = old_vars.get(&v.name)
                {
                    return SmtExpr::Var(old_var.clone());
                }
                expr.clone()
            }
            SmtExpr::BinOp(op, left, right) => SmtExpr::BinOp(
                *op,
                Box::new(self.transform_old_in_expr(left, old_vars)),
                Box::new(self.transform_old_in_expr(right, old_vars)),
            ),
            SmtExpr::UnOp(op, inner) => {
                SmtExpr::UnOp(*op, Box::new(self.transform_old_in_expr(inner, old_vars)))
            }
            SmtExpr::Apply(name, args) => SmtExpr::Apply(
                name.clone(),
                args.iter()
                    .map(|a| self.transform_old_in_expr(a, old_vars))
                    .collect(),
            ),
            SmtExpr::Select(arr, idx) => SmtExpr::Select(
                Box::new(self.transform_old_in_expr(arr, old_vars)),
                Box::new(self.transform_old_in_expr(idx, old_vars)),
            ),
            SmtExpr::Store(arr, idx, val) => SmtExpr::Store(
                Box::new(self.transform_old_in_expr(arr, old_vars)),
                Box::new(self.transform_old_in_expr(idx, old_vars)),
                Box::new(self.transform_old_in_expr(val, old_vars)),
            ),
            _ => expr.clone(),
        }
    }

    /// Set a loop invariant for subsequent analysis
    pub fn set_loop_invariant(&mut self, loop_id: u64, invariant: Formula) {
        self.symbol_table.add_loop_invariant(loop_id, invariant);
    }

    /// Register a function signature for call verification
    pub fn register_function(&mut self, name: impl Into<Text>, sig: FunctionSignature) {
        self.symbol_table.add_function(name, sig);
    }

    /// Extract postconditions derived strictly from explicit `ensures` clauses
    /// and inline return-type refinements (excluding unchecked attribute or
    /// `contract#` literal clauses).
    fn extract_clause_postcondition(&self, func: &FunctionDecl) -> Formula {
        let mut postconditions = List::new();
        for ens in func.ensures.iter() {
            postconditions.push(self.parse_contract_expr(ens, ContractContext::Postcondition));
        }
        if let Maybe::Some(ret_ty) = &func.return_type
            && let Some(f) =
                self.refinement_predicate_formula(ret_ty, &SmtExpr::Var(Variable::result()))
        {
            postconditions.push(f);
        }
        if postconditions.is_empty() {
            Formula::True
        } else {
            Formula::and(postconditions)
        }
    }

    /// Register the contract of every top-level function in `module`
    /// so call sites inside wp generation know their callee's
    /// precondition. Postconditions remain **unverified** until the
    /// callee is independently discharged (T6049).
    ///
    /// Without this, `symbol_table.get_function` misses at every
    /// call site and the call-site precondition obligation is
    /// silently skipped — the exact false-`Proved` of T0657. No
    /// production path populated the table before that fix.
    pub fn register_module_contracts(&mut self, module: &verum_ast::Module) {
        for item in module.items.iter() {
            match &item.kind {
                verum_ast::ItemKind::Type(td) => {
                    let type_params: List<Text> = td
                        .generics
                        .iter()
                        .filter_map(|gp| match &gp.kind {
                            verum_ast::ty::GenericParamKind::Type { name, .. } => {
                                Some(name.name.clone())
                            }
                            _ => None,
                        })
                        .collect();
                    if !type_params.is_empty() {
                        self.symbol_table
                            .record_type_params
                            .insert(td.name.name.clone(), type_params);
                    }
                    match &td.body {
                        verum_ast::decl::TypeDeclBody::Record(fields) => {
                            for field in fields.iter() {
                                self.symbol_table.record_field_types.insert(
                                    (td.name.name.clone(), field.name.name.clone()),
                                    field.ty.clone(),
                                );
                            }
                        }
                        verum_ast::decl::TypeDeclBody::Variant(variants) => {
                            for variant in variants.iter() {
                                if let Maybe::Some(verum_ast::decl::VariantData::Record(fields)) =
                                    &variant.data
                                {
                                    for field in fields.iter() {
                                        if let verum_ast::ty::TypeKind::Refined {
                                            predicate, ..
                                        } = &field.ty.kind
                                        {
                                            let key = (
                                                variant.name.name.clone(),
                                                field.name.name.clone(),
                                            );
                                            let binder = predicate
                                                .binding
                                                .as_ref()
                                                .map(|b| b.name.clone())
                                                .unwrap_or_else(|| Text::from("it"));
                                            self.symbol_table
                                                .variant_field_refinements
                                                .entry(key)
                                                .or_default()
                                                .push((binder, predicate.expr.clone()));
                                        }
                                    }
                                }
                            }
                        }
                        verum_ast::decl::TypeDeclBody::Protocol(p) => {
                            for pi in p.items.iter() {
                                if let verum_ast::decl::ProtocolItemKind::Function { decl, .. } =
                                    &pi.kind
                                {
                                    let ret = decl
                                        .return_type
                                        .as_ref()
                                        .map(|t| self.translate_type(t))
                                        .unwrap_or(VarType::Int);
                                    self.symbol_table
                                        .method_return_sorts
                                        .entry(decl.name.name.clone())
                                        .and_modify(|slot| {
                                            if slot.as_ref() != Some(&ret) {
                                                *slot = Maybe::None;
                                            }
                                        })
                                        .or_insert(Maybe::Some(ret));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                verum_ast::ItemKind::Impl(imp) => {
                    for ii in imp.items.iter() {
                        if let verum_ast::decl::ImplItemKind::Function(decl) = &ii.kind {
                            let ret = decl
                                .return_type
                                .as_ref()
                                .map(|t| self.translate_type(t))
                                .unwrap_or(VarType::Int);
                            self.symbol_table
                                .method_return_sorts
                                .entry(decl.name.name.clone())
                                .and_modify(|slot| {
                                    if slot.as_ref() != Some(&ret) {
                                        *slot = Maybe::None;
                                    }
                                })
                                .or_insert(Maybe::Some(ret));
                        }
                    }
                }
                verum_ast::ItemKind::Function(fd) => {
                    let fn_name = Text::from(fd.name.as_str());
                    if let Maybe::Some(ret_ast) = &fd.return_type {
                        self.symbol_table
                            .record_field_types
                            .insert((Text::from("__fn_ret__"), fn_name.clone()), ret_ast.clone());
                    }
                    if self.symbol_table.functions.contains_key(&fn_name) {
                        self.symbol_table.ambiguous_functions.insert(fn_name.clone());
                        self.symbol_table.verified_postconditions.remove(&fn_name);
                        self.symbol_table.clause_postconditions.remove(&fn_name);
                        continue;
                    }
                    let mut params: List<(Text, VarType)> = List::new();
                    for param in fd.params.iter() {
                        if let verum_ast::decl::FunctionParamKind::Regular { pattern, ty, .. } =
                            &param.kind
                        {
                            // A wildcard or destructuring pattern consumes a
                            // positional argument just like a named parameter.
                            let slot = match &pattern.kind {
                                PatternKind::Ident { name, .. } => name.name.clone(),
                                _ => format!("{GENERATED_SYMBOL_PREFIX}pattern_slot!{}", params.len())
                                    .into(),
                            };
                            params.push((slot, self.translate_type(ty)));
                        }
                    }
                    let return_type = match &fd.return_type {
                        Maybe::Some(ty) => self.translate_type(ty),
                        Maybe::None => VarType::Int,
                    };
                    let (precondition, postcondition) = self.extract_contract(fd);
                    let precondition = protect_contract_externals(precondition, fd, &params, false);
                    let postcondition =
                        protect_contract_externals(postcondition, fd, &params, true);
                    let clause_post = protect_contract_externals(
                        self.extract_clause_postcondition(fd),
                        fd,
                        &params,
                        true,
                    );
                    self.symbol_table.add_function(
                        fn_name.clone(),
                        FunctionSignature {
                            params,
                            return_type,
                            precondition,
                            postcondition,
                        },
                    );
                    if clause_post != Formula::True {
                        self.symbol_table
                            .clause_postconditions
                            .insert(fn_name, clause_post);
                    }
                }
                _ => {}
            }
        }
    }

    /// Build a symbol table carrying every top-level function
    /// contract of `module` — the shared seed for per-function
    /// generators (`VCGenerator::new().with_symbol_table(t.clone())`).
    /// Postconditions default to unverified until each callee is
    /// independently discharged (T6049).
    pub fn build_module_contract_table(module: &verum_ast::Module) -> SymbolTable {
        let mut seed = VCGenerator::new();
        seed.register_module_contracts(module);
        seed.symbol_table
    }

    /// Schedule top-level functions in callee-before-caller topological order
    /// (T6049), using an explicit iterative worklist (zero unbounded recursion).
    ///
    /// Returns `(item, is_requested_target)`:
    /// - When `target` is `None`, all top-level functions are returned with `true`.
    /// - When `target` is `Some(name)`, transitive local callees precede the
    ///   matching target(s) with `false` so their postconditions can be
    ///   independently discharged without inflating single-function reports.
    /// - Cyclic functions (self/mutual recursion) appear after acyclic nodes
    ///   without pre-enabling cycle-internal postconditions.
    pub fn ordered_top_level_functions<'a>(
        module: &'a verum_ast::Module,
        target: Option<&str>,
    ) -> Vec<(&'a verum_ast::Item, bool)> {
        use std::collections::{BTreeSet, HashMap};

        let items: Vec<(&verum_ast::Item, &FunctionDecl)> = module
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                verum_ast::ItemKind::Function(fd) => Some((item, fd)),
                _ => None,
            })
            .collect();
        if items.is_empty() {
            return Vec::new();
        }

        let mut unique_names: HashMap<&str, Option<usize>> = HashMap::new();
        for (i, (_, fd)) in items.iter().enumerate() {
            unique_names
                .entry(fd.name.as_str())
                .and_modify(|slot| *slot = None)
                .or_insert(Some(i));
        }

        let mut dependencies: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); items.len()];
        let mut users: Vec<Vec<usize>> = vec![Vec::new(); items.len()];
        for (i, (_, fd)) in items.iter().enumerate() {
            let Some(body) = fd.body.as_ref() else {
                continue;
            };
            for callee in collect_direct_call_names(body) {
                if let Some(Some(j)) = unique_names.get(callee.as_str()).copied()
                    && dependencies[i].insert(j)
                {
                    users[j].push(i);
                }
            }
        }

        let mut needed = vec![target.is_none(); items.len()];
        let mut requested = vec![target.is_none(); items.len()];
        if let Some(name) = target {
            let mut todo: Vec<usize> = Vec::new();
            for (i, (_, fd)) in items.iter().enumerate() {
                if fd.name.as_str() == name {
                    requested[i] = true;
                    todo.push(i);
                }
            }
            if todo.is_empty() {
                return Vec::new();
            }
            while let Some(j) = todo.pop() {
                if !std::mem::replace(&mut needed[j], true) {
                    todo.extend(&dependencies[j]);
                }
            }
        }

        let mut counts: Vec<usize> = dependencies.iter().map(BTreeSet::len).collect();
        let mut ready: BTreeSet<usize> = (0..items.len())
            .filter(|&i| needed[i] && counts[i] == 0)
            .collect();
        let mut order: Vec<(&'a verum_ast::Item, bool)> = Vec::new();
        while let Some(i) = ready.pop_first() {
            needed[i] = false;
            order.push((items[i].0, requested[i]));
            for &j in &users[i] {
                counts[j] -= 1;
                if needed[j] && counts[j] == 0 {
                    ready.insert(j);
                }
            }
        }
        for (i, (item, _)) in items.into_iter().enumerate() {
            if needed[i] {
                order.push((item, requested[i]));
            }
        }
        order
    }
}

/// Iteratively collect single-segment direct call target names in `body`
/// without recursion (bounded explicit worklist per AGENTS.md).
fn collect_direct_call_names(body: &verum_ast::decl::FunctionBody) -> Set<Text> {
    use verum_ast::decl::FunctionBody;
    use verum_ast::expr::{ArrayExpr, ConditionKind, ExprKind};
    use verum_ast::stmt::StmtKind;

    enum Work<'a> {
        Block(&'a Block),
        Stmt(&'a Stmt),
        Expr(&'a Expr),
    }

    let mut out = Set::new();
    let mut stack: Vec<Work<'_>> = Vec::new();
    match body {
        FunctionBody::Block(block) => stack.push(Work::Block(block)),
        FunctionBody::Expr(expr) => stack.push(Work::Expr(expr)),
    }
    const MAX_WORK_STEPS: usize = 65_536;
    let mut steps = 0usize;

    while let Some(item) = stack.pop() {
        steps += 1;
        if steps > MAX_WORK_STEPS {
            break;
        }
        match item {
            Work::Block(block) => {
                if let Maybe::Some(expr) = &block.expr {
                    stack.push(Work::Expr(expr));
                }
                for stmt in block.stmts.iter() {
                    stack.push(Work::Stmt(stmt));
                }
            }
            Work::Stmt(stmt) => match &stmt.kind {
                StmtKind::Let { value, .. } => {
                    if let Maybe::Some(expr) = value {
                        stack.push(Work::Expr(expr));
                    }
                }
                StmtKind::LetElse {
                    value, else_block, ..
                } => {
                    stack.push(Work::Expr(value));
                    stack.push(Work::Block(else_block));
                }
                StmtKind::Expr { expr, .. }
                | StmtKind::Defer(expr)
                | StmtKind::Errdefer(expr) => stack.push(Work::Expr(expr)),
                StmtKind::Provide { value, .. } => stack.push(Work::Expr(value)),
                StmtKind::ProvideScope { value, block, .. } => {
                    stack.push(Work::Expr(value));
                    stack.push(Work::Expr(block));
                }
                StmtKind::Empty | StmtKind::Item(_) => {}
            },
            Work::Expr(expr) => match &expr.kind {
                ExprKind::Call { func, args, .. } => {
                    if let ExprKind::Path(path) = &func.kind
                        && path.segments.len() == 1
                    {
                        out.insert(Text::from(path_segment_to_str(&path.segments[0])));
                    }
                    stack.push(Work::Expr(func));
                    for arg in args.iter() {
                        stack.push(Work::Expr(arg));
                    }
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    stack.push(Work::Expr(receiver));
                    for arg in args.iter() {
                        stack.push(Work::Expr(arg));
                    }
                }
                ExprKind::Binary { left, right, .. }
                | ExprKind::Pipeline { left, right }
                | ExprKind::NullCoalesce { left, right } => {
                    stack.push(Work::Expr(left));
                    stack.push(Work::Expr(right));
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Paren(inner)
                | ExprKind::Cast { expr: inner, .. }
                | ExprKind::Try(inner)
                | ExprKind::Await(inner)
                | ExprKind::Yield(inner)
                | ExprKind::Throw(inner)
                | ExprKind::Field { expr: inner, .. }
                | ExprKind::OptionalChain { expr: inner, .. }
                | ExprKind::TupleIndex { expr: inner, .. }
                | ExprKind::Is { expr: inner, .. }
                | ExprKind::Spawn { expr: inner, .. }
                | ExprKind::Closure { body: inner, .. }
                | ExprKind::Forall { body: inner, .. }
                | ExprKind::Exists { body: inner, .. }
                | ExprKind::UseContext { body: inner, .. } => stack.push(Work::Expr(inner)),
                ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } => {
                    if let Maybe::Some(inner) = opt {
                        stack.push(Work::Expr(inner));
                    }
                }
                ExprKind::Index { expr: base, index } => {
                    stack.push(Work::Expr(base));
                    stack.push(Work::Expr(index));
                }
                ExprKind::Range { start, end, .. } => {
                    if let Maybe::Some(s) = start {
                        stack.push(Work::Expr(s));
                    }
                    if let Maybe::Some(e) = end {
                        stack.push(Work::Expr(e));
                    }
                }
                ExprKind::Block(block)
                | ExprKind::Unsafe(block)
                | ExprKind::Meta(block)
                | ExprKind::Async(block)
                | ExprKind::Loop { body: block, .. } => stack.push(Work::Block(block)),
                ExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    for cond in condition.conditions.iter() {
                        match cond {
                            ConditionKind::Expr(e) | ConditionKind::Let { value: e, .. } => {
                                stack.push(Work::Expr(e));
                            }
                        }
                    }
                    stack.push(Work::Block(then_branch));
                    if let Maybe::Some(else_e) = else_branch {
                        stack.push(Work::Expr(else_e));
                    }
                }
                ExprKind::While {
                    condition, body, ..
                } => {
                    stack.push(Work::Expr(condition));
                    stack.push(Work::Block(body));
                }
                ExprKind::For { iter, body, .. }
                | ExprKind::ForAwait {
                    async_iterable: iter,
                    body,
                    ..
                } => {
                    stack.push(Work::Expr(iter));
                    stack.push(Work::Block(body));
                }
                ExprKind::Match { expr: scrut, arms } => {
                    stack.push(Work::Expr(scrut));
                    for arm in arms.iter() {
                        if let Maybe::Some(g) = &arm.guard {
                            stack.push(Work::Expr(g));
                        }
                        stack.push(Work::Expr(&arm.body));
                    }
                }
                ExprKind::Tuple(items) => {
                    for e in items.iter() {
                        stack.push(Work::Expr(e));
                    }
                }
                ExprKind::Array(arr) => match arr {
                    ArrayExpr::List(items) => {
                        for e in items.iter() {
                            stack.push(Work::Expr(e));
                        }
                    }
                    ArrayExpr::Repeat { value, count } => {
                        stack.push(Work::Expr(value));
                        stack.push(Work::Expr(count));
                    }
                },
                ExprKind::Record { fields, base, .. } => {
                    for f in fields.iter() {
                        if let Maybe::Some(val) = &f.value {
                            stack.push(Work::Expr(val));
                        }
                    }
                    if let Maybe::Some(b) = base {
                        stack.push(Work::Expr(b));
                    }
                }
                ExprKind::TryBlock(expr) => stack.push(Work::Expr(expr)),
                ExprKind::TryRecover {
                    try_block,
                    recover,
                } => {
                    stack.push(Work::Expr(try_block));
                    match recover {
                        verum_ast::expr::RecoverBody::MatchArms { arms, .. } => {
                            for arm in arms.iter() {
                                if let Maybe::Some(g) = &arm.guard {
                                    stack.push(Work::Expr(g));
                                }
                                stack.push(Work::Expr(&arm.body));
                            }
                        }
                        verum_ast::expr::RecoverBody::Closure { body, .. } => {
                            stack.push(Work::Expr(body));
                        }
                    }
                }
                ExprKind::TryFinally {
                    try_block,
                    finally_block,
                } => {
                    stack.push(Work::Expr(try_block));
                    stack.push(Work::Expr(finally_block));
                }
                ExprKind::TryRecoverFinally {
                    try_block,
                    recover,
                    finally_block,
                } => {
                    stack.push(Work::Expr(try_block));
                    match recover {
                        verum_ast::expr::RecoverBody::MatchArms { arms, .. } => {
                            for arm in arms.iter() {
                                if let Maybe::Some(g) = &arm.guard {
                                    stack.push(Work::Expr(g));
                                }
                                stack.push(Work::Expr(&arm.body));
                            }
                        }
                        verum_ast::expr::RecoverBody::Closure { body, .. } => {
                            stack.push(Work::Expr(body));
                        }
                    }
                    stack.push(Work::Expr(finally_block));
                }
                ExprKind::InterpolatedString { exprs, .. } => {
                    for e in exprs.iter() {
                        stack.push(Work::Expr(e));
                    }
                }
                _ => {}
            },
        }
    }
    out
}

impl Default for VCGenerator {
    fn default() -> Self {
        Self::new()
    }
}

// =============================================================================
// Public API Functions
// =============================================================================

/// Generate verification conditions for a function
///
/// This is the main entry point for VC generation.
///
/// # Example
///
/// ```rust,ignore
/// use verum_verification::vcgen::generate_vcs;
/// use verum_ast::decl::FunctionDecl;
///
/// let func: FunctionDecl = /* ... */;
/// let vcs = generate_vcs(&func);
/// for vc in vcs.iter() {
///  println!("VC: {}", vc.to_smtlib());
/// }
/// ```
pub fn generate_vcs(func: &FunctionDecl) -> List<VerificationCondition> {
    let mut generator = VCGenerator::new();
    generator.generate_vcs(func)
}

/// Compute weakest precondition for a statement
///
/// Implements the wp rules from Dijkstra's calculus.
pub fn wp(stmt: &Stmt, postcondition: Formula) -> Formula {
    let mut generator = VCGenerator::new();
    generator.wp_stmt(stmt, &postcondition)
}

/// Substitute a variable with an expression in a formula
///
/// Implements Q[x/e] from the weakest precondition calculus.
pub fn substitute(formula: Formula, var: Variable, expr: SmtExpr) -> Formula {
    formula.substitute(&var, &expr)
}

/// Convert a verification condition to SMT-LIB format
///
/// Returns a complete SMT-LIB 2.6 script ready for solver input.
pub fn vc_to_smtlib(vc: &VerificationCondition) -> Text {
    vc.to_smtlib()
}

#[cfg(test)]
mod vc_result_kind_drift_pins {
    use super::*;

    /// Drift-pin: `VCResultKind` discriminator projection.
    /// Sibling of `subsumption::SubsumptionResultKind` and
    /// `tensor_shapes::ConstraintCheckResultKind` — verification
    /// verdict bands.
    #[test]
    fn meta_pin_vc_result_kind_round_trip_and_partitions() {
        // 1. Variant count + names.
        assert_eq!(VCResultKind::ALL.len(), 4);
        let mut seen = std::collections::HashSet::new();
        for k in VCResultKind::ALL {
            let m = k.meta();
            assert!(
                m.name.chars().all(|c| c.is_ascii_lowercase() || c == '_'),
                "{:?}: name not snake_case",
                k
            );
            assert!(seen.insert(m.name), "{:?}: duplicate name", k);
        }

        // 2. is_definite — Valid + Invalid.
        let definite: Vec<_> = VCResultKind::ALL
            .iter()
            .filter(|k| k.meta().is_definite)
            .copied()
            .collect();
        assert_eq!(
            definite,
            vec![VCResultKind::Valid, VCResultKind::Invalid],
        );

        // 3. is_positive — Valid singleton.
        let positive: Vec<_> = VCResultKind::ALL
            .iter()
            .filter(|k| k.meta().is_positive)
            .copied()
            .collect();
        assert_eq!(positive, vec![VCResultKind::Valid]);

        // 4. carries_counterexample — Invalid singleton.
        let cex: Vec<_> = VCResultKind::ALL
            .iter()
            .filter(|k| k.meta().carries_counterexample)
            .copied()
            .collect();
        assert_eq!(cex, vec![VCResultKind::Invalid]);

        // 5. is_time_bound_failure — Timeout singleton.
        let tb: Vec<_> = VCResultKind::ALL
            .iter()
            .filter(|k| k.meta().is_time_bound_failure)
            .copied()
            .collect();
        assert_eq!(tb, vec![VCResultKind::Timeout]);

        // 6. Same cross-cutting invariants as SubsumptionResultKind.
        for k in VCResultKind::ALL {
            let m = k.meta();
            assert!(!m.is_positive || m.is_definite);
            assert!(!m.carries_counterexample || !m.is_positive);
            assert!(!m.is_time_bound_failure || !m.is_definite);
        }

        // 7. Live-payload kind() + counterexample() projection.
        assert_eq!(VCResult::Valid.kind(), VCResultKind::Valid);
        assert!(VCResult::Valid.counterexample().is_none());

        let cex = CounterExample {
            assignments: Map::new(),
            explanation: Text::from("x=0"),
        };
        let inv = VCResult::Invalid(cex);
        assert_eq!(inv.kind(), VCResultKind::Invalid);
        assert!(inv.counterexample().is_some());

        assert_eq!(VCResult::Timeout.kind(), VCResultKind::Timeout);
        assert!(VCResult::Timeout.counterexample().is_none());
        assert_eq!(VCResult::Unknown.kind(), VCResultKind::Unknown);
    }
}

#[cfg(test)]
mod mandatory_termination_gate {
    //! T0671 — the `@verify(thorough)` mandatoriness contract, both
    //! directions. The NEGATIVE direction is the wiring proof: a gate
    //! that only ever accepts is indistinguishable from one that is
    //! not wired.
    use super::*;
    use verum_ast::attr::Attribute;
    use verum_ast::expr::Block;
    use verum_ast::literal::Literal;
    use verum_ast::ty::{Ident, Path};
    use verum_common::span::Span;

    fn sp() -> Span {
        Span::default()
    }

    fn bool_true() -> Expr {
        Expr::literal(Literal::new(verum_ast::literal::LiteralKind::Bool(true), sp()))
    }

    fn int_lit(v: i128) -> Expr {
        Expr::literal(Literal::new(
            verum_ast::literal::LiteralKind::Int(verum_ast::literal::IntLit::new(v)),
            sp(),
        ))
    }

    fn while_expr(decreases: List<Expr>) -> Expr {
        Expr::new(
            ExprKind::While {
                label: Maybe::None,
                condition: verum_common::Heap::new(bool_true()),
                body: Block::empty(sp()),
                invariants: List::new(),
                decreases,
            },
            sp(),
        )
    }

    fn termination_vcs(g: &VCGenerator) -> Vec<&VerificationCondition> {
        g.vcs
            .iter()
            .filter(|vc| matches!(vc.kind, VCKind::Termination))
            .collect()
    }

    #[test]
    fn while_without_measure_fails_when_mandatory() {
        let mut g = VCGenerator::new().with_mandatory_termination(true);
        let _ = g.wp_expr(&while_expr(List::new()), &Formula::True);
        let vcs = termination_vcs(&g);
        assert_eq!(vcs.len(), 1, "exactly one missing-measure obligation");
        assert!(
            matches!(vcs[0].formula, Formula::False),
            "the obligation must be unprovable by construction"
        );
        assert!(
            vcs[0].description.as_str().contains("mandatory"),
            "diagnostic names the rule: {}",
            vcs[0].description.as_str()
        );
    }

    #[test]
    fn while_with_measure_gets_real_termination_vc() {
        let mut g = VCGenerator::new().with_mandatory_termination(true);
        let mut decreases = List::new();
        decreases.push(int_lit(5));
        let _ = g.wp_expr(&while_expr(decreases), &Formula::True);
        let vcs = termination_vcs(&g);
        assert_eq!(vcs.len(), 1, "one termination VC for the measure");
        assert!(
            !matches!(vcs[0].formula, Formula::False),
            "a declared measure must produce a REAL obligation, not the missing-measure rejection"
        );
        assert!(
            vcs[0].description.as_str().contains("strictly decreases"),
            "got: {}",
            vcs[0].description.as_str()
        );
    }

    #[test]
    fn while_without_measure_stays_silent_when_not_mandatory() {
        let mut g = VCGenerator::new();
        let _ = g.wp_expr(&while_expr(List::new()), &Formula::True);
        assert!(
            termination_vcs(&g).is_empty(),
            "default (non-thorough) behaviour is unchanged"
        );
    }

    #[test]
    fn loop_form_is_rejected_when_mandatory() {
        let mut g = VCGenerator::new().with_mandatory_termination(true);
        let loop_expr = Expr::new(
            ExprKind::Loop {
                label: Maybe::None,
                body: Block::empty(sp()),
                invariants: List::new(),
            },
            sp(),
        );
        let _ = g.wp_expr(&loop_expr, &Formula::True);
        let vcs = termination_vcs(&g);
        assert_eq!(vcs.len(), 1);
        assert!(matches!(vcs[0].formula, Formula::False));
        assert!(vcs[0].description.as_str().contains("`loop`"));
    }

    #[test]
    fn verify_attr_thorough_and_certified_demand_mandatoriness() {
        let strategy_attr = |name: &str| {
            let arg = Expr::new(
                ExprKind::Path(Path::single(Ident {
                    name: Text::from(name),
                    span: sp(),
                })),
                sp(),
            );
            let mut args = List::new();
            args.push(arg);
            Attribute::new(Text::from("verify"), Maybe::Some(args), sp())
        };
        for demanded in ["thorough", "certified"] {
            let mut attrs = List::new();
            attrs.push(strategy_attr(demanded));
            assert!(
                VCGenerator::attrs_demand_mandatory_termination(&attrs),
                "@verify({demanded}) must demand mandatory termination"
            );
        }
        for lax in ["formal", "fast", "proof"] {
            let mut attrs = List::new();
            attrs.push(strategy_attr(lax));
            assert!(
                !VCGenerator::attrs_demand_mandatory_termination(&attrs),
                "@verify({lax}) must NOT demand mandatory termination"
            );
        }
    }
}
