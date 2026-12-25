//! Integration with Type System, SMT, and Codegen
//!
//! Provides integration points for gradual verification with:
//! - verum_types: Refinement type checking
//! - verum_smt: SMT-based verification
//! - verum_codegen: Code generation with verification info
//!
//! Integration points:
//! - verum_types: refinement type constraints provide additional SMT assumptions
//! - verum_smt: Z3/CVC5 backend for proving VCs and refinement subsumption
//! - verum_codegen: verification results guide check elimination in AOT code

use crate::level::VerificationLevel;
use verum_smt::VerifyMode;
use verum_types::Type;

/// Integration with verum_types type system
#[derive(Debug)]
pub struct TypeSystemIntegration;

impl TypeSystemIntegration {
    /// Check if a type requires verification
    ///
    /// Returns true if the type contains refinement predicates that need
    /// SMT verification. This recursively checks nested types.
    pub fn requires_verification(ty: &Type) -> bool {
        Self::has_refinement(ty)
    }

    /// Recursively check if a type contains refinement predicates
    fn has_refinement(ty: &Type) -> bool {
        match ty {
            // Refined types always require verification
            Type::Refined { .. } => true,

            // Check nested types
            Type::Function {
                params,
                return_type,
                ..
            } => params.iter().any(Self::has_refinement) || Self::has_refinement(return_type),
            Type::Neutral(term) => Self::has_refinement(&term.sort)
                || term.operands.iter().any(Self::has_refinement),
            Type::Tuple(types) => types.iter().any(Self::has_refinement),
            Type::Array { element, .. } => Self::has_refinement(element),
            Type::Slice { element } => Self::has_refinement(element),
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. }
            | Type::Ownership { inner, .. }
            | Type::Pointer { inner, .. }
            | Type::VolatilePointer { inner, .. }
            | Type::GenRef { inner } => Self::has_refinement(inner),
            Type::Named { args, .. } | Type::Generic { args, .. } => {
                args.iter().any(Self::has_refinement)
            }
            Type::Exists { body, .. } | Type::Forall { body, .. } => Self::has_refinement(body),
            Type::Record(fields) | Type::Variant(fields) => {
                fields.values().any(Self::has_refinement)
            }
            Type::ExtensibleRecord { fields, .. } => fields.values().any(Self::has_refinement),

            // Primitive types don't require verification
            Type::Unit
            | Type::Never
            | Type::Unknown
            | Type::Bool
            | Type::Int
            | Type::Float
            | Type::Char
            | Type::Text
            | Type::Var(_)
            | Type::Lifetime { .. }
            | Type::TypeConstructor { .. }
            | Type::Interval => false,

            // Path types: check inner space type for refinements
            Type::PathType { space, .. } => Self::has_refinement(space),

            // Partial element types: check element_type for refinements
            Type::Partial { element_type, .. } => Self::has_refinement(element_type),

            // Meta types and special async types
            Type::Meta { ty, .. } => Self::has_refinement(ty),
            Type::Future { output } => Self::has_refinement(output),
            Type::Generator {
                yield_ty,
                return_ty,
            } => Self::has_refinement(yield_ty) || Self::has_refinement(return_ty),
            Type::Tensor { element, .. } => Self::has_refinement(element),
            Type::TypeApp { constructor, args } => {
                Self::has_refinement(constructor) || args.iter().any(Self::has_refinement)
            }

            // Dependent types - check nested types recursively
            Type::Pi {
                param_type,
                return_type,
                ..
            } => Self::has_refinement(param_type) || Self::has_refinement(return_type),
            Type::Sigma {
                fst_type, snd_type, ..
            } => Self::has_refinement(fst_type) || Self::has_refinement(snd_type),
            Type::Eq { ty, .. } => {
                // Equality types themselves may contain refinements in the base type
                Self::has_refinement(ty)
            }
            Type::Inductive {
                params,
                indices,
                constructors,
                ..
            } => {
                // Check parameters and indices for refinements
                params.iter().any(|(_, ty)| Self::has_refinement(ty))
                    || indices.iter().any(|(_, ty)| Self::has_refinement(ty))
                    || constructors.iter().any(|c| {
                        c.args.iter().any(|arg| Self::has_refinement(arg))
                            || Self::has_refinement(&c.return_type)
                    })
            }
            Type::Coinductive {
                params,
                destructors,
                ..
            } => {
                // Check parameters and destructors for refinements
                params.iter().any(|(_, ty)| Self::has_refinement(ty))
                    || destructors
                        .iter()
                        .any(|d| Self::has_refinement(&d.result_type))
            }
            Type::HigherInductive {
                params,
                point_constructors,
                path_constructors,
                ..
            } => {
                // Check parameters and constructors for refinements
                params.iter().any(|(_, ty)| Self::has_refinement(ty))
                    || point_constructors.iter().any(|c| {
                        c.args.iter().any(|arg| Self::has_refinement(arg))
                            || Self::has_refinement(&c.return_type)
                    })
                    || path_constructors
                        .iter()
                        .any(|pc| pc.args.iter().any(|arg| Self::has_refinement(arg)))
            }
            Type::Quantified { inner, .. } => {
                // Check the inner type for refinements
                Self::has_refinement(inner)
            }

            // Universe and Prop types are meta-level constructs
            // They don't contain runtime refinements that need verification
            Type::Universe { .. } | Type::RecordField { .. } | Type::Prop => false,

            // Placeholder types - should be resolved before verification
            Type::Placeholder { .. } => false,

            // CapabilityRestricted types - check base type for refinements
            Type::CapabilityRestricted { base, .. } => Self::has_refinement(base),

            Type::DynProtocol { bounds } => bounds.iter().flat_map(|bound| bound.types()).any(Self::has_refinement),
        }
    }

    /// Get recommended verification level for a type
    pub fn recommend_level(ty: &Type) -> VerificationLevel {
        if Self::requires_verification(ty) {
            VerificationLevel::Static
        } else {
            VerificationLevel::Runtime
        }
    }
}

/// Integration with verum_smt SMT solver
#[derive(Debug)]
pub struct SmtIntegration;

impl SmtIntegration {
    /// Convert verification level to SMT verify mode
    pub fn to_smt_mode(level: VerificationLevel) -> VerifyMode {
        match level {
            VerificationLevel::Runtime => VerifyMode::Runtime,
            VerificationLevel::Static => VerifyMode::Auto,
            VerificationLevel::Proof => VerifyMode::Proof,
        }
    }
}

/// Integration with verum_codegen code generation
#[derive(Debug)]
pub struct CodegenIntegration;

impl CodegenIntegration {
    /// Determine if runtime checks should be emitted
    pub fn emit_runtime_checks(level: VerificationLevel, proven_safe: bool) -> bool {
        match level {
            VerificationLevel::Runtime => true,
            VerificationLevel::Static => !proven_safe,
            VerificationLevel::Proof => !proven_safe,
        }
    }

    /// Get optimization level for verification mode
    pub fn optimization_level(level: VerificationLevel) -> u8 {
        match level {
            VerificationLevel::Runtime => 1,
            VerificationLevel::Static => 2,
            VerificationLevel::Proof => 3,
        }
    }
}

// =============================================================================
// Hoare Logic Z3 Integration
// =============================================================================

use crate::hoare_logic::{HoareTriple, WPError};
use crate::vcgen::{Formula, SmtBinOp, SmtExpr, SmtUnOp, Variable};
use verum_common::{List, Map, Set, Text};
use verum_smt::context::Context as SmtContext;

/// Hoare logic verification using Z3 SMT solver
///
/// Provides production-grade integration between Hoare logic verification
/// and the Z3 SMT solver for automated theorem proving.
#[derive(Debug)]
pub struct HoareZ3Verifier<'ctx> {
    /// Z3 context for SMT solving
    context: &'ctx SmtContext,
    /// Timeout for verification in milliseconds
    timeout_ms: u32,
    /// Enable proof generation for certification
    generate_proofs: bool,
}

impl<'ctx> HoareZ3Verifier<'ctx> {
    /// Create a new Hoare logic verifier with Z3 backend
    pub fn new(context: &'ctx SmtContext) -> Self {
        Self {
            context,
            timeout_ms: 30000, // 30 second default timeout
            generate_proofs: false,
        }
    }

    /// Set verification timeout in milliseconds
    pub fn with_timeout(mut self, timeout_ms: u32) -> Self {
        self.timeout_ms = timeout_ms;
        self
    }

    /// Enable proof generation for certification
    pub fn with_proofs(mut self) -> Self {
        self.generate_proofs = true;
        self
    }

    /// Verify a Hoare triple using Z3
    ///
    /// Returns Ok(true) if the triple is valid, Ok(false) if invalid with counterexample,
    /// or Err if verification fails or times out.
    pub fn verify_triple(&self, triple: &HoareTriple) -> Result<HoareVerificationResult, WPError> {
        use crate::hoare_logic::WPCalculator;

        // Compute weakest precondition
        let wp_calc = WPCalculator::new();
        let wp = wp_calc.wp(&triple.command, &triple.postcondition)?;

        // Create implication: precondition => wp
        let vc_formula = Formula::Implies(Box::new(triple.precondition.clone()), Box::new(wp));

        // Verify using Z3
        self.verify_formula(&vc_formula)
    }

    /// Verify a formula using Z3
    ///
    /// The formula is valid if its negation is unsatisfiable.
    pub fn verify_formula(&self, formula: &Formula) -> Result<HoareVerificationResult, WPError> {
        let solver = self
            .context
            .solver()
            .map_err(|error| WPError::SmtError(format!("Z3 parameters: {error}").into()))?;

        // Apply timeout configuration
        let mut params = z3::Params::new();
        params.set_u32("timeout", self.timeout_ms);
        solver
            .set_params(&params)
            .map_err(|error| WPError::SmtError(format!("Z3 parameters: {error}").into()))?;

        // Collect free variables and declare them
        let var_decls = self.declare_free_variables(formula);

        // Assert sound two's-complement bitwise AND non-negativity axioms when `bvand` appears.
        Self::assert_bvand_axioms_if_needed(&solver, formula);

        // Translate formula to Z3
        let z3_formula = self.translate_formula(formula, &var_decls)?;

        // Assert negation (valid iff negation is UNSAT)
        solver.assert(z3_formula.not());

        // Check satisfiability
        match solver.check() {
            z3::SatResult::Unsat => {
                // Formula is valid (negation is UNSAT)
                let mut result = HoareVerificationResult::valid();

                // Extract proof if requested
                if self.generate_proofs {
                    if let Some(proof) = solver.get_proof() {
                        result = result.with_proof(format!("{:?}", proof));
                    }
                }

                Ok(result)
            }
            z3::SatResult::Sat => {
                // Formula is invalid - extract counterexample
                if let Some(model) = solver.get_model() {
                    let counterexample = self.extract_counterexample(&model, &var_decls);
                    Ok(HoareVerificationResult::invalid(counterexample))
                } else {
                    Ok(HoareVerificationResult::invalid(Map::new()))
                }
            }
            z3::SatResult::Unknown => {
                // Solver returned unknown (likely timeout)
                let reason = solver
                    .get_reason_unknown()
                    .map(|s| Text::from(s.to_string()))
                    .unwrap_or_else(|| Text::from("unknown"));
                Err(WPError::Unknown {
                    reason,
                    location: None,
                })
            }
        }
    }

    /// Verify a formula carrying [`Formula::Labeled`] obligations,
    /// blaming the exact obligations a counterexample violates.
    ///
    /// One solver query for the whole formula. On `Sat` (invalid),
    /// every labeled subformula is re-evaluated IN THE MODEL; the
    /// ids of those that evaluate to false are returned so the
    /// caller can name the precise obligation (call-site
    /// precondition, division guard, …) instead of reporting only
    /// "the composite VC failed". An id can be absent from the
    /// result if the model leaves it undetermined — callers must
    /// treat `failed_labels` as best-effort blame, never as the
    /// validity verdict (that is `valid`).
    pub fn verify_labeled_formula(
        &self,
        formula: &Formula,
    ) -> Result<LabeledVerificationResult, WPError> {
        self.verify_labeled_formula_observed(formula, None)
    }

    /// As `verify_labeled_formula`, observing just the SAT query, including
    /// unknown results. Translation failures never trigger the observer.
    pub fn verify_labeled_formula_observed(
        &self,
        formula: &Formula,
        on_check: Option<&dyn Fn(std::time::Duration)>,
    ) -> Result<LabeledVerificationResult, WPError> {
        let solver = self
            .context
            .solver()
            .map_err(|error| WPError::SmtError(format!("Z3 parameters: {error}").into()))?;

        let mut params = z3::Params::new();
        params.set_u32("timeout", self.timeout_ms);
        solver
            .set_params(&params)
            .map_err(|error| WPError::SmtError(format!("Z3 parameters: {error}").into()))?;

        let var_decls = self.declare_free_variables(formula);

        Self::assert_bvand_axioms_if_needed(&solver, formula);

        let z3_formula = self.translate_formula(formula, &var_decls)?;
        solver.assert(z3_formula.not());

        let started = on_check.map(|_| std::time::Instant::now());
        let result = solver.check();
        if let Some((start, observe)) = started.zip(on_check) {
            observe(start.elapsed());
        }
        match result {
            z3::SatResult::Unsat => Ok(LabeledVerificationResult {
                valid: true,
                failed_labels: Vec::new(),
                counterexample: Map::new(),
                array_values: Map::new(),
            }),
            z3::SatResult::Sat => {
                let mut failed_labels = List::new();
                let mut counterexample = Map::new();
                let mut array_values = Map::new();
                if let Some(model) = solver.get_model() {
                    counterexample = self.extract_counterexample(&model, &var_decls);
                    for (name, term) in &var_decls {
                        if let Some(array) = term.as_array()
                            && let Some(values) = model_elements(&model, &array)
                        {
                            array_values.insert(name.clone(), values);
                        }
                    }

                    failed_labels = refuted_labels(
                        formula,
                        |node| {
                            let expr = self.translate_formula(node, &var_decls).ok()?;
                            model.eval(&expr, false)?.as_bool()
                        },
                        |bound_vars, guards| {
                            let probe = self.context.solver().ok()?;
                            let mut probe_decls = var_decls.clone();
                            let mut bound_names: std::collections::HashSet<Text> =
                                std::collections::HashSet::new();
                            for bv in bound_vars {
                                let smt_name = bv.smtlib_name();
                                let fresh = self.declare_variable(&smt_name, bv);
                                probe_decls.insert(smt_name.clone(), fresh);
                                bound_names.insert(smt_name);
                            }
                            for (name, term) in &var_decls {
                                if bound_names.contains(name) {
                                    continue;
                                }
                                if let Some(val) = model.eval(term, false)
                                    && (val.as_int().is_some()
                                        || val.as_bool().is_some()
                                        || val.as_real().is_some())
                                {
                                    probe.assert(&term.eq(&val));
                                }
                            }
                            let guard_formula = Formula::and(guards.to_vec());
                            let guard_z3 =
                                self.translate_formula(&guard_formula, &probe_decls).ok()?;
                            probe.assert(&guard_z3);
                            match probe.check() {
                                z3::SatResult::Sat => Some(true),
                                z3::SatResult::Unsat => Some(false),
                                z3::SatResult::Unknown => None,
                            }
                        },
                    );
                }
                Ok(LabeledVerificationResult {
                    valid: false,
                    failed_labels: failed_labels.into(),
                    counterexample,
                    array_values,
                })
            }
            z3::SatResult::Unknown => {
                let reason = solver
                    .get_reason_unknown()
                    .map(|s| Text::from(s.to_string()))
                    .unwrap_or_else(|| Text::from("unknown"));
                Err(WPError::Unknown {
                    reason,
                    location: None,
                })
            }
        }
    }

    /// A Z3-safe symbol suffix for a sort: its display form with
    /// every non-alphanumeric character folded to `_` (sort names
    /// like `(Array Int Int)` are not valid symbol characters).
    fn sort_symbol_suffix(sort: &z3::Sort) -> String {
        format!("{}", sort)
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect()
    }

    /// Uninterpreted read from a container the sort system could
    /// not type as a Z3 array. Declared over the operands' ACTUAL
    /// sorts (name-mangled by the container sort so distinct
    /// signatures never collide on one symbol), returning Int.
    fn uninterpreted_select(arr: &z3::ast::Dynamic, idx: &z3::ast::Dynamic) -> z3::ast::Dynamic {
        use z3::ast::Ast;
        let arr_sort = arr.get_sort();
        let idx_sort = idx.get_sort();
        let name = format!("select_uf_{}", Self::sort_symbol_suffix(&arr_sort));
        let func = z3::FuncDecl::new(name.as_str(), &[&arr_sort, &idx_sort], &z3::Sort::int());
        func.apply(&[arr, idx])
    }

    /// Use the same lexical scope as SMT-LIB export. Completing a model
    /// for a bound name would manufacture a value for a missing witness.
    fn declare_free_variables(&self, formula: &Formula) -> Map<Text, z3::ast::Dynamic> {
        let mut decls = Map::new();
        for variable in formula.free_variables() {
            let name = variable.smtlib_name();
            decls.insert(name.clone(), self.declare_variable(&name, &variable));
        }
        decls
    }

    fn var_type_to_sort(&self, ty: &crate::vcgen::VarType) -> VarSort {
        use crate::vcgen::VarType;
        match ty {
            VarType::Int => VarSort::Int,
            VarType::Bool => VarSort::Bool,
            VarType::Real => VarSort::Real,
            VarType::BitVec(w) => VarSort::BitVec(*w),
            VarType::Array(idx, elem) => VarSort::Array(
                Box::new(self.var_type_to_sort(idx)),
                Box::new(self.var_type_to_sort(elem)),
            ),
            VarType::Sort(_) => VarSort::Int, // Default uninterpreted sorts to Int
        }
    }

    fn declare_variable(&self, name: &str, variable: &Variable) -> z3::ast::Dynamic {
        let sort = variable.ty.as_ref().map_or(VarSort::Int, |ty| self.var_type_to_sort(ty));
        match sort {
            VarSort::Int => z3::ast::Int::new_const(name).into(),
            VarSort::Bool => z3::ast::Bool::new_const(name).into(),
            VarSort::Real => z3::ast::Real::new_const(name).into(),
            VarSort::BitVec(w) => z3::ast::BV::new_const(name, w).into(),
            VarSort::Array(idx_sort, elem_sort) => {
                let idx_z3 = self.sort_to_z3(&idx_sort);
                let elem_z3 = self.sort_to_z3(&elem_sort);
                z3::ast::Array::new_const(name, &idx_z3, &elem_z3).into()
            }
        }
    }

    fn sort_to_z3(&self, sort: &VarSort) -> z3::Sort {
        match sort {
            VarSort::Int => z3::Sort::int(),
            VarSort::Bool => z3::Sort::bool(),
            VarSort::Real => z3::Sort::real(),
            VarSort::BitVec(w) => z3::Sort::bitvector(*w),
            VarSort::Array(idx, elem) => {
                let idx_sort = self.sort_to_z3(idx);
                let elem_sort = self.sort_to_z3(elem);
                z3::Sort::array(&idx_sort, &elem_sort)
            }
        }
    }

    /// Iteratively check whether `formula` mentions an `SmtExpr::Apply(target, _)`
    /// (bounded explicit worklist; zero unbounded recursion).
    fn formula_mentions_apply(formula: &Formula, target: &str) -> bool {
        enum Node<'a> {
            F(&'a Formula),
            E(&'a SmtExpr),
        }
        let mut stack = vec![Node::F(formula)];
        let mut steps = 0usize;
        while let Some(node) = stack.pop() {
            steps += 1;
            if steps > 100_000 {
                return false;
            }
            match node {
                Node::F(f) => match f {
                    Formula::True | Formula::False | Formula::Var(_) => {}
                    Formula::Not(a)
                    | Formula::Forall(_, a)
                    | Formula::Exists(_, a)
                    | Formula::Labeled(_, a) => stack.push(Node::F(a)),
                    Formula::And(fs) | Formula::Or(fs) => {
                        for sub in fs.iter() {
                            stack.push(Node::F(sub));
                        }
                    }
                    Formula::Implies(a, b) | Formula::Iff(a, b) => {
                        stack.push(Node::F(a));
                        stack.push(Node::F(b));
                    }
                    Formula::Eq(a, b)
                    | Formula::Ne(a, b)
                    | Formula::Lt(a, b)
                    | Formula::Le(a, b)
                    | Formula::Gt(a, b)
                    | Formula::Ge(a, b) => {
                        stack.push(Node::E(a));
                        stack.push(Node::E(b));
                    }
                    Formula::Predicate(_, args) => {
                        for a in args.iter() {
                            stack.push(Node::E(a));
                        }
                    }
                    Formula::Let(_, val, body) => {
                        stack.push(Node::E(val));
                        stack.push(Node::F(body));
                    }
                },
                Node::E(e) => match e {
                    SmtExpr::Var(_)
                    | SmtExpr::IntConst(_)
                    | SmtExpr::BoolConst(_)
                    | SmtExpr::RealConst(_)
                    | SmtExpr::BitVecConst(_, _) => {}
                    SmtExpr::BinOp(_, a, b) | SmtExpr::Select(a, b) => {
                        stack.push(Node::E(a));
                        stack.push(Node::E(b));
                    }
                    SmtExpr::UnOp(_, a) => stack.push(Node::E(a)),
                    SmtExpr::Apply(name, args) => {
                        if name.as_str() == target {
                            return true;
                        }
                        for a in args.iter() {
                            stack.push(Node::E(a));
                        }
                    }
                    SmtExpr::Store(a, b, c) => {
                        stack.push(Node::E(a));
                        stack.push(Node::E(b));
                        stack.push(Node::E(c));
                    }
                    SmtExpr::Ite(c, t, f) => {
                        stack.push(Node::F(c));
                        stack.push(Node::E(t));
                        stack.push(Node::E(f));
                    }
                    SmtExpr::Let(_, val, body) => {
                        stack.push(Node::E(val));
                        stack.push(Node::E(body));
                    }
                },
            }
        }
        false
    }

    /// Assert sound signed two's-complement bounds for `bvand` over `Int`
    /// whenever the VC references `bvand`: if either operand is `>= 0`, its
    /// sign bit is 0 so `0 <= bvand(l, r) <= nonneg_operand`.
    fn assert_bvand_axioms_if_needed(solver: &z3::Solver, formula: &Formula) {
        if !Self::formula_mentions_apply(formula, "bvand") {
            return;
        }
        let l = z3::ast::Int::new_const("__vc_bvand_l");
        let r = z3::ast::Int::new_const("__vc_bvand_r");
        let zero = z3::ast::Int::from_i64(0);
        let int_sort = z3::Sort::int();
        let bvand_decl = z3::FuncDecl::new("bvand", &[&int_sort, &int_sort], &int_sort);
        if let Some(app) = bvand_decl.apply(&[&l, &r]).as_int() {
            let r_nonneg = r
                .ge(&zero)
                .implies(&z3::ast::Bool::and(&[&app.ge(&zero), &app.le(&r)]));
            let l_nonneg = l
                .ge(&zero)
                .implies(&z3::ast::Bool::and(&[&app.ge(&zero), &app.le(&l)]));
            let body = z3::ast::Bool::and(&[&r_nonneg, &l_nonneg]);
            let pat = z3::Pattern::new(&[&app]);
            let axiom = z3::ast::forall_const(&[&l, &r], &[&pat], &body);
            solver.assert(&axiom);
        }
    }

    /// Translate a formula to Z3
    fn translate_formula(
        &self,
        formula: &Formula,
        vars: &Map<Text, z3::ast::Dynamic>,
    ) -> Result<z3::ast::Bool, WPError> {
        match formula {
            Formula::True => Ok(z3::ast::Bool::from_bool(true)),
            Formula::False => Ok(z3::ast::Bool::from_bool(false)),
            Formula::Var(v) => {
                let name = v.smtlib_name();
                if let Some(z3_var) = vars.get(&name) {
                    z3_var.as_bool().ok_or_else(|| {
                        WPError::TypeError(Text::from(format!("Variable {} is not boolean", name)))
                    })
                } else {
                    // Create new boolean variable
                    Ok(z3::ast::Bool::new_const(name.as_str()))
                }
            }
            Formula::Not(inner) => {
                let z3_inner = self.translate_formula(inner, vars)?;
                Ok(z3_inner.not())
            }
            Formula::And(formulas) => {
                let z3_formulas: Result<Vec<_>, _> = formulas
                    .iter()
                    .map(|f| self.translate_formula(f, vars))
                    .collect();
                let z3_formulas = z3_formulas?;
                let refs: Vec<_> = z3_formulas.iter().collect();
                Ok(z3::ast::Bool::and(&refs))
            }
            Formula::Or(formulas) => {
                let z3_formulas: Result<Vec<_>, _> = formulas
                    .iter()
                    .map(|f| self.translate_formula(f, vars))
                    .collect();
                let z3_formulas = z3_formulas?;
                let refs: Vec<_> = z3_formulas.iter().collect();
                Ok(z3::ast::Bool::or(&refs))
            }
            Formula::Implies(ante, cons) => {
                let z3_ante = self.translate_formula(ante, vars)?;
                let z3_cons = self.translate_formula(cons, vars)?;
                Ok(z3_ante.implies(&z3_cons))
            }
            Formula::Iff(left, right) => {
                let z3_left = self.translate_formula(left, vars)?;
                let z3_right = self.translate_formula(right, vars)?;
                Ok(z3_left.iff(&z3_right))
            }
            Formula::Forall(bound_vars, inner) | Formula::Exists(bound_vars, inner) => {
                let mut new_vars = vars.clone();
                let mut bounds = List::new();
                for bv in bound_vars.iter() {
                    let name = bv.smtlib_name();
                    let z3_var = self.declare_variable(&name, bv);
                    bounds.push(z3_var.clone());
                    new_vars.insert(name, z3_var);
                }
                let z3_inner = self.translate_formula(inner, &new_vars)?;
                let bound_refs: List<&dyn z3::ast::Ast> =
                    bounds.iter().map(|b| b as &dyn z3::ast::Ast).collect();
                if matches!(formula, Formula::Forall(..)) {
                    Ok(z3::ast::forall_const(&bound_refs, &[], &z3_inner))
                } else {
                    Ok(z3::ast::exists_const(&bound_refs, &[], &z3_inner))
                }
            }
            Formula::Eq(left, right) => {
                let z3_left = self.translate_expr(left, vars)?;
                let z3_right = self.translate_expr(right, vars)?;
                let (l, r) = Self::coerce_same_sort(z3_left, z3_right)?;
                Ok(l.eq(&r))
            }
            Formula::Ne(left, right) => {
                let z3_left = self.translate_expr(left, vars)?;
                let z3_right = self.translate_expr(right, vars)?;
                let (l, r) = Self::coerce_same_sort(z3_left, z3_right)?;
                Ok(l.eq(&r).not())
            }
            Formula::Lt(left, right) => self.translate_ordering(left, right, vars, |l, r| l.lt(r)),
            Formula::Le(left, right) => self.translate_ordering(left, right, vars, |l, r| l.le(r)),
            Formula::Gt(left, right) => self.translate_ordering(left, right, vars, |l, r| l.gt(r)),
            Formula::Ge(left, right) => self.translate_ordering(left, right, vars, |l, r| l.ge(r)),
            Formula::Predicate(name, args) => {
                // Handle special predicates
                if name.as_str() == "is_true" && args.len() == 1 {
                    let z3_arg = self.translate_expr(&args[0], vars)?;
                    if let Some(b) = z3_arg.as_bool() {
                        return Ok(b);
                    }
                    // Non-boolean term under a boolean context the
                    // translator could not decode structurally: an
                    // uninterpreted `is_true : Int -> Bool` atom is
                    // the honest total encoding — erroring out here
                    // killed WHOLE composite VCs over one opaque
                    // guard.
                }

                // General predicate - create uninterpreted function
                // over the arguments' ACTUAL sorts (see the
                // `SmtExpr::Apply` arm for why all-Int aborts).
                use z3::ast::Ast;
                let z3_args: Result<Vec<_>, _> =
                    args.iter().map(|a| self.translate_expr(a, vars)).collect();
                let z3_args = z3_args?;
                let arg_sorts: Vec<_> = z3_args.iter().map(|a| a.get_sort()).collect();
                let arg_sort_refs: Vec<_> = arg_sorts.iter().collect();
                let func_decl = z3::FuncDecl::new(name.as_str(), &arg_sort_refs, &z3::Sort::bool());
                let arg_refs: Vec<_> = z3_args.iter().map(|a| a as &dyn z3::ast::Ast).collect();

                func_decl.apply(&arg_refs).as_bool().ok_or_else(|| {
                    WPError::TypeError(Text::from("Predicate did not return boolean"))
                })
            }
            Formula::Let(bound_var, bound_expr, body) => {
                let z3_bound = self.translate_expr(bound_expr, vars)?;
                let mut new_vars = vars.clone();
                new_vars.insert(bound_var.smtlib_name(), z3_bound);
                self.translate_formula(body, &new_vars)
            }
            // Semantically transparent — the label only carries
            // blame metadata (see `verify_labeled_formula`).
            Formula::Labeled(_, inner) => self.translate_formula(inner, vars),
        }
    }

    /// Translate an expression to Z3
    fn translate_expr(
        &self,
        expr: &SmtExpr,
        vars: &Map<Text, z3::ast::Dynamic>,
    ) -> Result<z3::ast::Dynamic, WPError> {
        match expr {
            SmtExpr::Var(v) => {
                let name = v.smtlib_name();
                if let Some(z3_var) = vars.get(&name) {
                    Ok(z3_var.clone())
                } else {
                    // Create new integer variable by default
                    Ok(z3::ast::Int::new_const(name.as_str()).into())
                }
            }
            SmtExpr::IntConst(n) => Ok(z3::ast::Int::from_i64(*n).into()),
            SmtExpr::BoolConst(b) => Ok(z3::ast::Bool::from_bool(*b).into()),
            SmtExpr::RealConst(r) => real_constant(*r),
            SmtExpr::BitVecConst(v, w) => Ok(z3::ast::BV::from_u64(*v, *w).into()),
            SmtExpr::BinOp(op, left, right) => {
                let lhs = self.translate_expr(left, vars)?;
                let rhs = self.translate_expr(right, vars)?;
                if *op == SmtBinOp::Select {
                    use z3::ast::Ast;
                    if let Some(array) = lhs.as_array() {
                        if array.get_sort().array_domain() != Some(rhs.get_sort()) {
                            return Err(WPError::TypeError("wrong array index sort".into()));
                        }
                        return Ok(array.select(&rhs));
                    }
                    return Ok(Self::uninterpreted_select(&lhs, &rhs));
                }
                numeric_binary(*op, lhs, rhs)
            }
            SmtExpr::UnOp(op, inner) => {
                match op {
                    SmtUnOp::Neg | SmtUnOp::Abs => {
                        numeric_unary(*op, self.translate_expr(inner, vars)?)
                    }
                    SmtUnOp::Deref | SmtUnOp::Len | SmtUnOp::GetVariantValue => {
                        // These are uninterpreted functions
                        let name = match op {
                            SmtUnOp::Deref => "deref",
                            SmtUnOp::Len => crate::vcgen::ARRAY_LENGTH,
                            SmtUnOp::GetVariantValue => "get_variant_value",
                            _ => unreachable!(),
                        };
                        use z3::ast::Ast;
                        let z3_inner = self.translate_expr(inner, vars)?;
                        let func = z3::FuncDecl::new(name, &[&z3_inner.get_sort()], &z3::Sort::int());
                        Ok(func.apply(&[&z3_inner]))
                    }
                }
            }
            SmtExpr::Apply(name, args) => {
                // Uninterpreted function application. The domain is
                // declared over the arguments' ACTUAL sorts — the
                // previous all-Int declaration made `Z3_mk_app`
                // abort the process the moment an argument carried
                // a real sort (`len(arr)` over a typed array).
                use z3::ast::Ast;
                let z3_args: Result<Vec<_>, _> =
                    args.iter().map(|a| self.translate_expr(a, vars)).collect();
                let z3_args = z3_args?;
                let arg_sorts: Vec<_> = z3_args.iter().map(|a| a.get_sort()).collect();
                let arg_sort_refs: Vec<_> = arg_sorts.iter().collect();
                let func_decl = z3::FuncDecl::new(name.as_str(), &arg_sort_refs, &z3::Sort::int());
                let arg_refs: Vec<_> = z3_args.iter().map(|a| a as &dyn z3::ast::Ast).collect();

                Ok(func_decl.apply(&arg_refs))
            }
            SmtExpr::Select(arr, idx) => {
                let z3_arr = self.translate_expr(arr, vars)?;
                let z3_idx = self.translate_expr(idx, vars)?;

                if let (Some(arr_val), Some(idx_val)) = (z3_arr.as_array(), z3_idx.as_int()) {
                    Ok(arr_val.select(&idx_val))
                } else {
                    // Container of unknown sort: an uninterpreted
                    // read is the honest total encoding — a
                    // translation error here killed the WHOLE
                    // composite VC over one untyped access.
                    Ok(Self::uninterpreted_select(&z3_arr, &z3_idx))
                }
            }
            SmtExpr::Store(arr, idx, val) => {
                let z3_arr = self.translate_expr(arr, vars)?;
                let z3_idx = self.translate_expr(idx, vars)?;
                let z3_val = self.translate_expr(val, vars)?;

                if let (Some(arr_val), Some(idx_val)) = (z3_arr.as_array(), z3_idx.as_int()) {
                    Ok(arr_val.store(&idx_val, &z3_val).into())
                } else {
                    // Same totalization as Select above.
                    use z3::ast::Ast;
                    let arr_sort = z3_arr.get_sort();
                    let idx_sort = z3_idx.get_sort();
                    let val_sort = z3_val.get_sort();
                    let name = format!("store_uf_{}", Self::sort_symbol_suffix(&arr_sort));
                    let func = z3::FuncDecl::new(
                        name.as_str(),
                        &[&arr_sort, &idx_sort, &val_sort],
                        &z3::Sort::int(),
                    );
                    Ok(func.apply(&[&z3_arr, &z3_idx, &z3_val]))
                }
            }
            SmtExpr::Ite(cond, then_e, else_e) => {
                let z3_cond = self.translate_formula(cond, vars)?;
                let z3_then = self.translate_expr(then_e, vars)?;
                let z3_else = self.translate_expr(else_e, vars)?;

                numeric_ite(z3_cond, z3_then, z3_else)
            }
            SmtExpr::Let(bound_var, bound_expr, body) => {
                let z3_bound = self.translate_expr(bound_expr, vars)?;
                let mut new_vars = vars.clone();
                new_vars.insert(bound_var.smtlib_name(), z3_bound);
                self.translate_expr(body, &new_vars)
            }
        }
    }

    /// Translate expression, ensuring it's an integer
    fn translate_expr_as_int(
        &self,
        expr: &SmtExpr,
        vars: &Map<Text, z3::ast::Dynamic>,
    ) -> Result<z3::ast::Int, WPError> {
        let z3_expr = self.translate_expr(expr, vars)?;
        z3_expr
            .as_int()
            .ok_or_else(|| WPError::TypeError(Text::from("Expected integer expression")))
    }

    /// Bring two operands to one sort for equality: identical sorts
    /// pass through; an Int/Real mix lifts the Int side to Real.
    /// `Dynamic::eq` over MISMATCHED sorts is not an error in the
    /// z3 crate — it aborts the process (Z3_mk_eq returns an
    /// invalid AST), which is how `requires denominator != 0.0`
    /// (Real variable, Int zero) took the whole verifier down once
    /// contract formulas actually started being discharged.
    pub(crate) fn coerce_same_sort(
        l: z3::ast::Dynamic,
        r: z3::ast::Dynamic,
    ) -> Result<(z3::ast::Dynamic, z3::ast::Dynamic), WPError> {
        use z3::ast::Ast;
        if l.get_sort() == r.get_sort() {
            return Ok((l, r));
        }
        match (l.as_int(), r.as_real(), l.as_real(), r.as_int()) {
            (Some(li), Some(rr), _, _) => Ok((li.to_real().into(), rr.into())),
            (_, _, Some(lr), Some(ri)) => Ok((lr.into(), ri.to_real().into())),
            _ => Err(WPError::TypeError(Text::from(format!(
                "cannot compare values of sorts {} and {}",
                l.get_sort(),
                r.get_sort()
            )))),
        }
    }

    /// Translate an ordering comparison totally over Int and Real
    /// operands (Int lifts to Real on a mixed pair). The previous
    /// Int-only path rejected every Float contract clause.
    fn translate_ordering(
        &self,
        left: &SmtExpr,
        right: &SmtExpr,
        vars: &Map<Text, z3::ast::Dynamic>,
        cmp: impl Fn(&z3::ast::Real, &z3::ast::Real) -> z3::ast::Bool,
    ) -> Result<z3::ast::Bool, WPError> {
        let l = self.translate_expr(left, vars)?;
        let r = self.translate_expr(right, vars)?;
        Ok(cmp(&order_operand(l)?, &order_operand(r)?))
    }

    /// Extract counterexample from Z3 model
    fn extract_counterexample(
        &self,
        model: &z3::Model,
        vars: &Map<Text, z3::ast::Dynamic>,
    ) -> Map<Text, Text> {
        let mut result = Map::new();

        for (name, z3_var) in vars.iter() {
            if let Some(val) = model.eval(z3_var, true) {
                // Z3 prints negative numerals as "(- n)". Preserve signed
                // integers as numbers instead of reparsing them as text.
                let rendered = val.as_int().and_then(|i| i.as_i64())
                    .map_or_else(|| val.to_string(), |i| i.to_string());
                result.insert(name.clone(), Text::from(rendered));
            }
        }

        result
    }
}

/// Both Hoare entry points consume the same typed terms. Keep rational
/// literals and unary signs exact until they reach the solver.
pub(crate) fn real_constant(value: f64) -> Result<z3::ast::Dynamic, WPError> {
    verum_smt::translate::exact_real(value)
        .map(Into::into)
        .map_err(|error| WPError::TypeError(Text::from(error.to_string())))
}

/// Translate arithmetic in the VC's mathematical Int or Real domain. An
/// integer may be embedded exactly in Real. Never truncate in the other
/// direction, nor assign a total real value to an undefined division.
pub(crate) fn numeric_binary(
    op: SmtBinOp,
    lhs: z3::ast::Dynamic,
    rhs: z3::ast::Dynamic,
) -> Result<z3::ast::Dynamic, WPError> {
    use z3::ast::{Ast, Int, Real};
    let (lhs, rhs) = HoareZ3Verifier::coerce_same_sort(lhs, rhs)?;
    if let (Some(a), Some(b)) = (lhs.as_int(), rhs.as_int()) {
        return Ok(match op {
            SmtBinOp::Add => Int::add(&[&a, &b]).into(),
            SmtBinOp::Sub => Int::sub(&[&a, &b]).into(),
            SmtBinOp::Mul => Int::mul(&[&a, &b]).into(),
            SmtBinOp::Div => a.div(&b).into(),
            SmtBinOp::Mod => a.rem(&b).into(),
            SmtBinOp::Pow => {
                let sort = z3::Sort::int();
                z3::FuncDecl::new("pow", &[&sort, &sort], &sort).apply(&[&a, &b])
            }
            SmtBinOp::Select => return Err(WPError::TypeError("expected array".into())),
        });
    }
    if let (Some(a), Some(b)) = (lhs.as_real(), rhs.as_real()) {
        return Ok(match op {
            SmtBinOp::Add => Real::add(&[&a, &b]).into(),
            SmtBinOp::Sub => Real::sub(&[&a, &b]).into(),
            SmtBinOp::Mul => Real::mul(&[&a, &b]).into(),
            SmtBinOp::Div => {
                if b.eq(Real::from_rational(0, 1)).simplify().as_bool() == Some(true) {
                    return Err(WPError::TypeError(
                        "Real division requires a known nonzero denominator".into(),
                    ));
                }
                a.div(&b).into()
            }
            _ => return Err(WPError::TypeError(Text::from(format!(
                "unsupported operation {op:?} on Real operands"
            )))),
        });
    }
    Err(WPError::TypeError(Text::from(format!(
        "{op:?} requires Int or Real operands, got {}",
        lhs.get_sort()
    ))))
}

pub(crate) fn numeric_unary(
    op: SmtUnOp,
    value: z3::ast::Dynamic,
) -> Result<z3::ast::Dynamic, WPError> {
    use z3::ast::{Ast, Int, Real};
    if let Some(x) = value.as_int() {
        let neg = x.unary_minus();
        return Ok(match op {
            SmtUnOp::Neg => neg.into(),
            SmtUnOp::Abs => x.lt(Int::from_i64(0)).ite(&neg, &x).into(),
            _ => return Err(WPError::TypeError("expected a numeric unary operator".into())),
        });
    }
    if let Some(x) = value.as_real() {
        let neg = x.unary_minus();
        return Ok(match op {
            SmtUnOp::Neg => neg.into(),
            SmtUnOp::Abs => x.lt(Real::from_rational(0, 1)).ite(&neg, &x).into(),
            _ => return Err(WPError::TypeError("expected a numeric unary operator".into())),
        });
    }
    Err(WPError::TypeError(Text::from(format!(
        "{op:?} requires Int or Real, got {}",
        value.get_sort()
    ))))
}

pub(crate) fn order_operand(value: z3::ast::Dynamic) -> Result<z3::ast::Real, WPError> {
    use z3::ast::Ast;
    value
        .as_real()
        .or_else(|| value.as_int().map(|i| i.to_real()))
        .ok_or_else(|| {
            WPError::TypeError(Text::from(format!(
                "ordering comparison over non-numeric sort {}",
                value.get_sort()
            )))
        })
}

pub(crate) fn numeric_ite(
    condition: z3::ast::Bool,
    then_value: z3::ast::Dynamic,
    else_value: z3::ast::Dynamic,
) -> Result<z3::ast::Dynamic, WPError> {
    use z3::ast::Ast;
    let (then_value, else_value) = if then_value.get_sort() != else_value.get_sort() {
        HoareZ3Verifier::coerce_same_sort(then_value, else_value)
            .map_err(|_| WPError::TypeError("ITE branches must have the same sort".into()))?
    } else {
        (then_value, else_value)
    };
    Ok(condition.ite(&then_value, &else_value))
}

/// Variable sort for Z3 translation
#[derive(Debug, Clone)]
pub enum VarSort {
    Int,
    Bool,
    Real,
    BitVec(u32),
    Array(Box<VarSort>, Box<VarSort>),
}

/// Result of Hoare logic verification
#[derive(Debug, Clone)]
pub struct HoareVerificationResult {
    /// Whether the triple is valid
    pub valid: bool,
    /// Counterexample if invalid
    pub counterexample: Option<Map<Text, Text>>,
    /// Proof string if generated
    pub proof: Option<Text>,
}

/// Result of [`HoareZ3Verifier::verify_labeled_formula`]: the
/// validity verdict plus best-effort per-obligation blame.
#[derive(Debug, Clone)]
pub struct LabeledVerificationResult {
    /// Whether the composite formula is valid (negation UNSAT)
    pub valid: bool,
    /// Ids of [`Formula::Labeled`] obligations the counterexample
    /// model evaluates to false. Diagnostic only — an empty list on
    /// an invalid result means the model did not pin any single
    /// label, not that the formula held.
    pub failed_labels: Vec<u64>,
    /// Variable assignment from the counterexample model
    pub counterexample: Map<Text, Text>,
    /// Complete finite prefixes for inputs with an evaluated length. A
    /// missing entry is not evidence for an empty input.
    pub array_values: Map<Text, List<Text>>,
}

/// Diagnostics must not allocate or iterate according to an untrusted model
/// length. Keep the bound local to rendering, outside the proof query.
fn model_elements(model: &z3::Model, array: &z3::ast::Array) -> Option<List<Text>> {
    use z3::ast::{Ast, Int};
    const MAX_ELEMENTS: u64 = 64;
    let sort = array.get_sort();
    if sort.array_domain()?.kind() != z3::SortKind::Int {
        return None;
    }
    let len = z3::FuncDecl::new(crate::vcgen::ARRAY_LENGTH, &[&sort], &z3::Sort::int());
    let n = model.eval(&len.apply(&[array]), false)?.as_int()?.as_u64()?;
    if n > MAX_ELEMENTS {
        return None;
    }
    (0..n).map(|i| {
        let elem = model.eval(&array.select(&Int::from_u64(i)), false)?;
        if let Some(value) = elem.as_bool().and_then(|v| v.as_bool()) {
            return Some(Text::from(value.to_string()));
        }
        let int = elem.as_int()?;
        int.as_i64().map(|v| Text::from(v.to_string()))
            .or_else(|| int.as_u64().map(|v| Text::from(v.to_string())))
    }).collect()
}

/// A false leaf in a satisfied implication is not a violated obligation.
/// Traverse positive scopes only. A model for the outer formula cannot
/// supply a quantified iteration or a shadowed local. Without an actual
/// inner witness, retain the failed VC but give it no source-level blame.
fn refuted_labels(
    root: &Formula,
    mut truth: impl FnMut(&Formula) -> Option<bool>,
    mut exists_satisfiable: impl FnMut(&[crate::vcgen::Variable], &[Formula]) -> Option<bool>,
) -> List<u64> {
    let mut failed = List::new();
    let mut pending = List::new();
    pending.push(root);
    while let Some(node) = pending.pop() {
        match node {
            Formula::Labeled(id, inner) if truth(inner) == Some(false) => {
                failed.push(*id);
                pending.push(inner);
            }
            Formula::And(parts) => pending.extend(parts.iter().rev()),
            Formula::Or(parts) if truth(node) == Some(false) => pending.extend(parts.iter().rev()),
            Formula::Implies(guard, consequent) if truth(guard) == Some(true) => {
                pending.push(consequent);
            }
            Formula::Forall(vars, inner) | Formula::Exists(vars, inner) => {
                let free = inner.free_variables();
                if !vars.iter().any(|var| free.contains(var)) {
                    pending.push(inner);
                } else if matches!(node, Formula::Forall(..)) {
                    // When a universally quantified loop/range VC contains a
                    // labeled obligation `label_inner` whose free variables are
                    // ALL outer-scope variables (disjoint from `vars`), the
                    // outer counterexample model evaluates `label_inner`
                    // directly; blame it iff its enclosing guards are
                    // satisfiable for some iteration witness under that model.
                    let mut body_stack: Vec<(&Formula, Vec<Formula>)> =
                        vec![(inner.as_ref(), Vec::new())];
                    while let Some((sub, ctx_guards)) = body_stack.pop() {
                        match sub {
                            Formula::Labeled(id, label_inner) => {
                                let label_free = label_inner.free_variables();
                                if !vars.iter().any(|v| label_free.contains(v))
                                    && truth(label_inner) == Some(false)
                                    && (ctx_guards.is_empty()
                                        || exists_satisfiable(vars.as_slice(), &ctx_guards)
                                            == Some(true))
                                {
                                    failed.push(*id);
                                    body_stack.push((label_inner, ctx_guards));
                                }
                            }
                            Formula::And(parts) => {
                                for p in parts.iter().rev() {
                                    body_stack.push((p, ctx_guards.clone()));
                                }
                            }
                            Formula::Implies(g, c) => {
                                let mut next_guards = ctx_guards;
                                next_guards.push((**g).clone());
                                body_stack.push((c, next_guards));
                            }
                            _ => {}
                        }
                    }
                }
            }
            Formula::Let(var, _, inner) if !inner.free_variables().contains(var) => {
                pending.push(inner);
            }
            _ => {}
        }
    }
    failed
}

impl HoareVerificationResult {
    /// Create a valid result
    pub fn valid() -> Self {
        Self {
            valid: true,
            counterexample: None,
            proof: None,
        }
    }

    /// Create an invalid result with counterexample
    pub fn invalid(counterexample: Map<Text, Text>) -> Self {
        Self {
            valid: false,
            counterexample: Some(counterexample),
            proof: None,
        }
    }

    /// Add proof to result
    pub fn with_proof(mut self, proof: impl Into<Text>) -> Self {
        self.proof = Some(proof.into());
        self
    }
}

// =============================================================================
// Separation Logic Z3 Integration
// =============================================================================

use crate::separation_logic::{HeapCommand, SepProp, Value};

/// Separation logic verification using Z3 with array theory
///
/// Models heap as Z3 arrays for efficient verification of heap properties.
#[derive(Debug)]
pub struct SeparationLogicZ3Verifier<'ctx> {
    /// Z3 context
    context: &'ctx SmtContext,
    /// Timeout in milliseconds
    timeout_ms: u32,
}

impl<'ctx> SeparationLogicZ3Verifier<'ctx> {
    /// Create a new separation logic verifier
    pub fn new(context: &'ctx SmtContext) -> Self {
        Self {
            context,
            timeout_ms: 30000,
        }
    }

    /// Set verification timeout
    pub fn with_timeout(mut self, timeout_ms: u32) -> Self {
        self.timeout_ms = timeout_ms;
        self
    }

    /// Check a mathematical-integer heap command using the shared exact
    /// partial-heap algebra. Memory safety is a proof obligation, not an
    /// assumption that can make an invalid access disappear.
    pub fn verify_triple(
        &self,
        pre: &SepProp,
        cmd: &HeapCommand,
        post: &SepProp,
    ) -> Result<SepLogicVerificationResult, WPError> {
        use verum_smt::partial_heap::PartialHeap;
        use z3::ast::{Array, Bool, Dynamic, Int};
        let solver = self
            .context
            .solver()
            .map_err(|error| WPError::SmtError(format!("Z3 parameters: {error}").into()))?;
        let mut params = z3::Params::new();
        params.set_u32("timeout", self.timeout_ms);
        solver
            .set_params(&params)
            .map_err(|error| WPError::SmtError(format!("Z3 parameters: {error}").into()))?;
        let before = PartialHeap::new(
            Array::fresh_const("heap_pre", &z3::Sort::int(), &z3::Sort::int()),
            Array::fresh_const("domain_pre", &z3::Sort::int(), &z3::Sort::bool()),
            Int::from_i64(0).into(),
        )
        .map_err(WPError::TypeError)?;
        let mut bindings = Map::new();
        let pre_formula = self.encode_sep_prop(pre, &before, &bindings)?;
        let (after, safe, admissible) = match cmd {
            HeapCommand::Store(address, value) => {
                let address = self.encode_heap_int(&address.0, &bindings)?;
                let value = self.encode_heap_value(value, &bindings)?;
                (
                    before.store(&address, &value).map_err(WPError::TypeError)?,
                    before.owns(&address).map_err(WPError::TypeError)?,
                    Bool::from_bool(true),
                )
            }
            HeapCommand::Free(address) => {
                let address = self.encode_heap_int(&address.0, &bindings)?;
                (
                    before
                        .set_owned(&address, false)
                        .map_err(WPError::TypeError)?,
                    before.owns(&address).map_err(WPError::TypeError)?,
                    Bool::from_bool(true),
                )
            }
            HeapCommand::Load(variable, address) => {
                Self::check_heap_variable(variable)?;
                let address = self.encode_heap_int(&address.0, &bindings)?;
                bindings.insert(
                    variable.smtlib_name(),
                    before.load(&address).map_err(WPError::TypeError)?,
                );
                (
                    before.clone(),
                    before.owns(&address).map_err(WPError::TypeError)?,
                    Bool::from_bool(true),
                )
            }
            HeapCommand::Alloc(variable, value) => {
                Self::check_heap_variable(variable)?;
                let value = self.encode_heap_value(value, &bindings)?;
                let address: Dynamic = Int::fresh_const("allocated_address").into();
                let available = before.owns(&address).map_err(WPError::TypeError)?.not();
                // Existence is necessary for safety; every fresh choice must
                // satisfy the postcondition. An exhausted heap is not success.
                let safe = z3::ast::exists_const(&[&address], &[], &available);
                let after = before
                    .store(&address, &value)
                    .and_then(|h| h.set_owned(&address, true))
                    .map_err(WPError::TypeError)?;
                bindings.insert(variable.smtlib_name(), address);
                (after, safe, available)
            }
        };
        let post_formula = self.encode_sep_prop(post, &after, &bindings)?;
        solver.assert(pre_formula);
        solver.assert(Bool::or(&[
            safe.not(),
            Bool::and(&[admissible, post_formula.not()]),
        ]));
        match solver.check() {
            z3::SatResult::Unsat => Ok(SepLogicVerificationResult::valid()),
            z3::SatResult::Sat => Ok(SepLogicVerificationResult::invalid(
                solver
                    .get_model()
                    .map(|m| self.extract_heap_counterexample(&m, before.values(), after.values()))
                    .unwrap_or_default(),
            )),
            z3::SatResult::Unknown => Err(WPError::Unknown {
                reason: solver
                    .get_reason_unknown()
                    .unwrap_or_else(|| "unknown".into())
                    .into(),
                location: None,
            }),
        }
    }

    fn encode_sep_prop(
        &self,
        prop: &SepProp,
        heap: &verum_smt::partial_heap::PartialHeap,
        bindings: &Map<Text, z3::ast::Dynamic>,
    ) -> Result<z3::ast::Bool, WPError> {
        use z3::ast::{Ast, Dynamic, Int};
        match prop {
            SepProp::Emp => Ok(heap.empty()),
            SepProp::PointsTo(address, value) => heap
                .points_to(
                    &self.encode_heap_int(&address.0, bindings)?,
                    &self.encode_heap_value(value, bindings)?,
                )
                .map_err(WPError::TypeError),
            SepProp::SeparatingConj(left, right) => heap.separate(
                |h| self.encode_sep_prop(left, h, bindings),
                |h| self.encode_sep_prop(right, h, bindings),
            ),
            SepProp::MagicWand(left, right) => heap.wand(
                |h| self.encode_sep_prop(left, h, bindings),
                |h| self.encode_sep_prop(right, h, bindings),
            ),
            SepProp::Pure(formula) => {
                Self::check_heap_formula(formula)?;
                HoareZ3Verifier::new(self.context).translate_formula(formula, bindings)
            }
            SepProp::Predicate(name, args) => {
                let args: Result<List<_>, _> = args
                    .iter()
                    .map(|a| self.encode_heap_int(a, bindings))
                    .collect();
                Ok(heap.relation(name.as_str(), &args?))
            }
            SepProp::Exists(variables, body) | SepProp::Forall(variables, body) => {
                let mut scoped = bindings.clone();
                let mut bounds = List::<Dynamic>::new();
                let mut names = Set::new();
                for variable in variables {
                    Self::check_heap_variable(variable)?;
                    let value: Dynamic = Int::fresh_const("heap_bound").into();
                    if !names.insert(variable.smtlib_name()) {
                        return Err(WPError::TypeError(Text::from(
                            "duplicate heap quantifier binder",
                        )));
                    }
                    scoped.insert(variable.smtlib_name(), value.clone());
                    bounds.push(value);
                }
                let body = self.encode_sep_prop(body, heap, &scoped)?;
                let refs: List<&dyn Ast> = bounds.iter().map(|v| v as &dyn Ast).collect();
                if matches!(prop, SepProp::Exists(..)) {
                    Ok(z3::ast::exists_const(&refs, &[], &body))
                } else {
                    Ok(z3::ast::forall_const(&refs, &[], &body))
                }
            }
            SepProp::FieldPointsTo(..) => Err(WPError::TypeError(Text::from(
                "field points-to requires a declared layout; field names cannot be ignored or hashed into offsets",
            ))),
        }
    }

    fn check_heap_variable(variable: &Variable) -> Result<(), WPError> {
        if variable
            .ty
            .as_ref()
            .is_none_or(|ty| matches!(ty, crate::vcgen::VarType::Int))
        {
            Ok(())
        } else {
            Err(WPError::TypeError(Text::from(
                "mathematical-integer heap requires integer scalar bindings",
            )))
        }
    }

    /// This compatibility frontend has mathematical integer semantics. It
    /// accepts only terms whose existing scalar translation is exact; source
    /// word arithmetic is handled by verum_smt's separate typed frontend.
    fn check_heap_term(expr: &SmtExpr) -> Result<(), WPError> {
        match expr {
            SmtExpr::IntConst(_) => Ok(()),
            SmtExpr::Var(variable) => Self::check_heap_variable(variable),
            SmtExpr::BinOp(SmtBinOp::Add | SmtBinOp::Sub | SmtBinOp::Mul, left, right) => {
                Self::check_heap_term(left)?;
                Self::check_heap_term(right)
            }
            SmtExpr::UnOp(SmtUnOp::Neg | SmtUnOp::Abs, value) => Self::check_heap_term(value),
            SmtExpr::Ite(condition, left, right) => {
                Self::check_heap_formula(condition)?;
                Self::check_heap_term(left)?;
                Self::check_heap_term(right)
            }
            _ => Err(WPError::TypeError(Text::from(
                "unsupported mathematical-integer heap term",
            ))),
        }
    }

    fn check_heap_formula(formula: &Formula) -> Result<(), WPError> {
        match formula {
            Formula::True | Formula::False => Ok(()),
            Formula::Not(body) | Formula::Labeled(_, body) => Self::check_heap_formula(body),
            Formula::And(items) | Formula::Or(items) => {
                for item in items {
                    Self::check_heap_formula(item)?;
                }
                Ok(())
            }
            Formula::Implies(left, right) | Formula::Iff(left, right) => {
                Self::check_heap_formula(left)?;
                Self::check_heap_formula(right)
            }
            Formula::Eq(left, right)
            | Formula::Ne(left, right)
            | Formula::Lt(left, right)
            | Formula::Le(left, right)
            | Formula::Gt(left, right)
            | Formula::Ge(left, right) => {
                Self::check_heap_term(left)?;
                Self::check_heap_term(right)
            }
            _ => Err(WPError::TypeError(Text::from(
                "unsupported pure mathematical-integer heap formula",
            ))),
        }
    }

    fn encode_heap_int(
        &self,
        expr: &SmtExpr,
        bindings: &Map<Text, z3::ast::Dynamic>,
    ) -> Result<z3::ast::Dynamic, WPError> {
        Self::check_heap_term(expr)?;
        Ok(HoareZ3Verifier::new(self.context)
            .translate_expr_as_int(expr, bindings)?
            .into())
    }

    fn encode_heap_value(
        &self,
        value: &Value,
        bindings: &Map<Text, z3::ast::Dynamic>,
    ) -> Result<z3::ast::Dynamic, WPError> {
        match value {
            Value::Int(expr) => self.encode_heap_int(expr, bindings),
            Value::Addr(address) => self.encode_heap_int(&address.0, bindings),
            Value::Symbolic(variable) => {
                self.encode_heap_int(&SmtExpr::Var(variable.clone()), bindings)
            }
            Value::Bool(_) | Value::Struct(..) => Err(WPError::TypeError(Text::from(
                "structured or Boolean heap values require an explicit value representation",
            ))),
        }
    }

    /// Extract counterexample from model
    fn extract_heap_counterexample(
        &self,
        model: &z3::Model,
        heap_pre: &z3::ast::Array,
        heap_post: &z3::ast::Array,
    ) -> HeapCounterexample {
        let mut pre_values = Map::new();
        let mut post_values = Map::new();

        // Sample a few addresses to show counterexample
        for i in 0..5 {
            let addr = z3::ast::Int::from_i64(i);
            if let Some(pre_val) = model.eval(&heap_pre.select(&addr), true) {
                pre_values.insert(
                    Text::from(format!("{}", i)),
                    Text::from(format!("{}", pre_val)),
                );
            }
            if let Some(post_val) = model.eval(&heap_post.select(&addr), true) {
                post_values.insert(
                    Text::from(format!("{}", i)),
                    Text::from(format!("{}", post_val)),
                );
            }
        }

        HeapCounterexample {
            pre_heap: pre_values,
            post_heap: post_values,
        }
    }
}

/// Counterexample for separation logic verification
#[derive(Debug, Clone, Default)]
pub struct HeapCounterexample {
    /// Heap values before command
    pub pre_heap: Map<Text, Text>,
    /// Heap values after command
    pub post_heap: Map<Text, Text>,
}

/// Result of separation logic verification
#[derive(Debug, Clone)]
pub struct SepLogicVerificationResult {
    /// Whether the triple is valid
    pub valid: bool,
    /// Counterexample if invalid
    pub counterexample: Option<HeapCounterexample>,
}

impl SepLogicVerificationResult {
    /// Create a valid result
    pub fn valid() -> Self {
        Self {
            valid: true,
            counterexample: None,
        }
    }

    /// Create an invalid result
    pub fn invalid(counterexample: HeapCounterexample) -> Self {
        Self {
            valid: false,
            counterexample: Some(counterexample),
        }
    }
}
