//! Source values stored in an emitted closure environment.
use verum_ast::{Expr, expr::ClosureParam};
use verum_common::{List, Text};

/// Names whose enclosing value slots are captured by this closure. Module
/// declarations are resolved by the caller and never occupy environment slots.
pub fn closure_input_names(body: &Expr, parameters: &[ClosureParam]) -> List<Text> {
    let mut bound = Vec::with_capacity(parameters.len());
    for (index, parameter) in parameters.iter().enumerate() {
        if !matches!(parameter.pattern.kind, verum_ast::PatternKind::Ident { .. }) {
            bound.push(format!("__closure_arg{index}"));
        }
        collect_pattern_bound_vars(&parameter.pattern, &mut bound);
    }
    let mut analyzer = FreeVarAnalyzer::new(&bound);
    analyzer.visit_expr(body);
    analyzer.free_vars().into_iter().map(Text::from).collect()
}

/// Collects all variables bound by a pattern into the provided Vec.
fn collect_pattern_bound_vars(
    pattern: &verum_ast::Pattern,
    bound_vars: &mut Vec<String>,
) {
    use verum_ast::PatternKind;
    match &pattern.kind {
        PatternKind::Ident { name, .. } => {
            bound_vars.push(name.name.to_string());
        }
        PatternKind::Tuple(elements) => {
            for elem in elements.iter() {
                collect_pattern_bound_vars(elem, bound_vars);
            }
        }
        PatternKind::Paren(inner) => {
            collect_pattern_bound_vars(inner, bound_vars);
        }
        PatternKind::Variant {
            data: Some(data), ..
        } => {
            use verum_ast::VariantPatternData;
            match data {
                VariantPatternData::Tuple(pats) => {
                    for pat in pats.iter() {
                        collect_pattern_bound_vars(pat, bound_vars);
                    }
                }
                VariantPatternData::Record { fields, .. } => {
                    for field in fields.iter() {
                        if let verum_common::Maybe::Some(ref inner) = field.pattern {
                            collect_pattern_bound_vars(inner, bound_vars);
                        } else {
                            bound_vars.push(field.name.name.to_string());
                        }
                    }
                }
            }
        }
        PatternKind::Variant { data: None, .. } => {}
        PatternKind::Or(alts) => {
            // All alternatives should bind the same variables
            if let Some(first) = alts.first() {
                collect_pattern_bound_vars(first, bound_vars);
            }
        }
        PatternKind::Reference { inner, .. } => {
            collect_pattern_bound_vars(inner, bound_vars);
        }
        _ => {}
    }
}

/// Analyzer for finding free variables in an expression.
///
/// Performs a recursive traversal of the AST to identify variables that:
/// - Are referenced (appear in identifier expressions)
/// - Are not locally bound (not parameters, not let-bound within)
pub(crate) struct FreeVarAnalyzer {
    /// Variables bound in the current scope (parameters, let bindings).
    bound: std::collections::HashSet<String>,
    /// Free variables found so far.
    free: std::collections::HashSet<String>,
    /// Scope depth for let binding tracking.
    scope_depth: usize,
}

impl FreeVarAnalyzer {
    /// Creates a new analyzer with the given initially bound variables.
    pub(crate) fn new(bound_vars: &[String]) -> Self {
        let mut bound = std::collections::HashSet::new();
        for var in bound_vars {
            bound.insert(var.clone());
        }
        Self {
            bound,
            free: std::collections::HashSet::new(),
            scope_depth: 0,
        }
    }

    /// Returns the collected free variables in a deterministic order.
    pub(crate) fn free_vars(self) -> Vec<String> {
        let mut vars: Vec<String> = self.free.into_iter().collect();
        vars.sort(); // Deterministic order for consistent bytecode
        vars
    }

    /// Visits an expression.
    pub(crate) fn visit_expr(&mut self, expr: &Expr) {
        use verum_ast::ExprKind;

        match &expr.kind {
            // Variable reference - check if it's free
            ExprKind::Path(path) => {
                use verum_ast::PathSegment;
                if path.segments.len() == 1 {
                    match &path.segments[0] {
                        PathSegment::Name(ident) => {
                            let name = ident.name.to_string();
                            // Skip names starting with uppercase - they are type/variant constructors, not variables
                            // E.g., Some, None, Ok, Err, MyType, etc.
                            let is_type_or_variant = name.chars().next()
                                .map(|c| c.is_uppercase())
                                .unwrap_or(false);
                            if !is_type_or_variant && !self.bound.contains(&name) {
                                self.free.insert(name);
                            }
                        }
                        PathSegment::SelfValue
                            // `self` in a closure needs to be captured from outer scope
                            if !self.bound.contains("self") => {
                                self.free.insert("self".to_string());
                            }
                        _ => {}
                    }
                }
                // Multi-segment paths are module/type paths, not local variables
            }

            // Literals don't reference variables
            ExprKind::Literal(_) => {}

            // Binary/Unary operations
            ExprKind::Binary { left, right, .. } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            ExprKind::Unary { expr, .. } => {
                self.visit_expr(expr);
            }

            // Function/method calls
            ExprKind::Call { func, args, .. } => {
                self.visit_expr(func);
                for arg in args.iter() {
                    self.visit_expr(arg);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.visit_expr(receiver);
                for arg in args.iter() {
                    self.visit_expr(arg);
                }
            }

            // Field/index access
            ExprKind::Field { expr, .. } => {
                self.visit_expr(expr);
            }
            ExprKind::Index { expr, index } => {
                self.visit_expr(expr);
                self.visit_expr(index);
            }
            ExprKind::TupleIndex { expr, .. } => {
                self.visit_expr(expr);
            }

            // Blocks with potential let bindings
            ExprKind::Block(block) => {
                self.visit_block(block);
            }

            // If expression
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.visit_condition(condition);
                self.visit_block(then_branch);
                if let Some(else_expr) = else_branch {
                    self.visit_expr(else_expr);
                }
            }

            // Match expression
            ExprKind::Match { expr, arms } => {
                self.visit_expr(expr);
                for arm in arms.iter() {
                    // Pattern bindings are local to the arm
                    let pattern_bindings = self.extract_pattern_bindings(&arm.pattern);
                    for binding in &pattern_bindings {
                        self.bound.insert(binding.clone());
                    }
                    if let Some(ref guard) = arm.guard {
                        self.visit_expr(guard);
                    }
                    self.visit_expr(&arm.body);
                    // Remove arm-local bindings
                    for binding in pattern_bindings {
                        self.bound.remove(&binding);
                    }
                }
            }

            // Loop expressions
            ExprKind::Loop { body, .. } => {
                self.visit_block(body);
            }
            ExprKind::While {
                condition, body, ..
            } => {
                // While.condition is just an Expr, not IfCondition
                self.visit_expr(condition);
                self.visit_block(body);
            }
            ExprKind::For {
                pattern,
                iter,
                body,
                ..
            } => {
                self.visit_expr(iter);
                // Pattern bindings are local to the for body
                let pattern_bindings = self.extract_pattern_bindings(pattern);
                for binding in &pattern_bindings {
                    self.bound.insert(binding.clone());
                }
                self.visit_block(body);
                for binding in pattern_bindings {
                    self.bound.remove(&binding);
                }
            }

            // Nested closures - captured variables become bound
            ExprKind::Closure { params, body, .. } => {
                let mut nested_bound: Vec<String> = Vec::new();
                for param in params.iter() {
                    if let verum_ast::PatternKind::Ident { name, .. } = &param.pattern.kind {
                        nested_bound.push(name.name.to_string());
                    }
                }
                for binding in &nested_bound {
                    self.bound.insert(binding.clone());
                }
                self.visit_expr(body);
                for binding in nested_bound {
                    self.bound.remove(&binding);
                }
            }

            // Note: Assignment is handled through ExprKind::Binary { op: BinOp::Assign, ... }
            // which is already covered by the Binary case above

            // Tuples and arrays
            ExprKind::Tuple(exprs) => {
                for expr in exprs.iter() {
                    self.visit_expr(expr);
                }
            }
            ExprKind::Array(arr) => {
                use verum_ast::ArrayExpr;
                match arr {
                    ArrayExpr::List(exprs) => {
                        for expr in exprs.iter() {
                            self.visit_expr(expr);
                        }
                    }
                    ArrayExpr::Repeat { value, count } => {
                        self.visit_expr(value);
                        self.visit_expr(count);
                    }
                }
            }

            // Record construction
            ExprKind::Record {
                path: _,
                fields,
                base,
            } => {
                use verum_common::Maybe;
                for field in fields.iter() {
                    if let Maybe::Some(ref value) = field.value {
                        self.visit_expr(value);
                    }
                    // If value is None, it's shorthand syntax { x } - name 'x' is the variable reference
                    // which we need to check as a free variable
                    else {
                        let name = field.name.name.to_string();
                        if !self.bound.contains(&name) {
                            self.free.insert(name);
                        }
                    }
                }
                if let Maybe::Some(base_expr) = base {
                    self.visit_expr(base_expr);
                }
            }

            // Return, break, continue
            ExprKind::Return(Some(expr)) => {
                self.visit_expr(expr);
            }
            ExprKind::Return(None) => {}
            ExprKind::Break {
                value: Some(expr), ..
            } => {
                self.visit_expr(expr);
            }
            ExprKind::Break { value: None, .. } => {}
            ExprKind::Continue { .. } => {}

            // Async/await
            ExprKind::Await(expr) => {
                self.visit_expr(expr);
            }
            ExprKind::Async(block) => {
                self.visit_block(block);
            }

            // Unsafe block - must visit contents for free variables
            ExprKind::Unsafe(block) => {
                self.visit_block(block);
            }

            // Try operator
            ExprKind::Try(expr) => {
                self.visit_expr(expr);
            }

            // Cast
            ExprKind::Cast { expr, .. } => {
                self.visit_expr(expr);
            }

            // Range
            ExprKind::Range { start, end, .. } => {
                if let Some(start_expr) = start {
                    self.visit_expr(start_expr);
                }
                if let Some(end_expr) = end {
                    self.visit_expr(end_expr);
                }
            }

            // Parenthesized
            ExprKind::Paren(inner) => {
                self.visit_expr(inner);
            }

            // Other expressions that may contain nested expressions
            ExprKind::Pipeline { left, right } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            ExprKind::NullCoalesce { left, right } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            ExprKind::OptionalChain { expr, .. } => {
                self.visit_expr(expr);
            }

            // f-string / safe-prefix interpolation: embedded expressions
            // reference enclosing-scope variables, which must be captured
            // when the interpolation appears inside a closure body.
            ExprKind::InterpolatedString { exprs, .. } => {
                for e in exprs.iter() {
                    self.visit_expr(e);
                }
            }

            // ================================================================
            // Blind-spot sweep (register A3(b) close-out): every remaining
            // expression-bearing ExprKind. Each variant that fell into the
            // conservative `_ => {}` silently DROPPED free variables — a
            // var referenced only inside that construct within a closure /
            // async block was never captured and the enclosing fn
            // lenient-stubbed at runtime with "undefined variable: <v>"
            // (first witnesses: `mem_limit` used only inside `select {}`
            // arms in shell/stream.vr; the f-string class above).
            // Scoping discipline mirrors the Match arm: bind pattern vars,
            // visit, unbind.
            // ================================================================
            ExprKind::Select { arms, .. } => {
                for arm in arms.iter() {
                    if let verum_common::Maybe::Some(ref fut) = arm.future {
                        self.visit_expr(fut);
                    }
                    let pattern_bindings = match arm.pattern {
                        verum_common::Maybe::Some(ref p) => self.extract_pattern_bindings(p),
                        verum_common::Maybe::None => Vec::new(),
                    };
                    for binding in &pattern_bindings {
                        self.bound.insert(binding.clone());
                    }
                    if let verum_common::Maybe::Some(ref guard) = arm.guard {
                        self.visit_expr(guard);
                    }
                    self.visit_expr(&arm.body);
                    for binding in pattern_bindings {
                        self.bound.remove(&binding);
                    }
                }
            }
            ExprKind::Spawn { expr, .. } => self.visit_expr(expr),
            ExprKind::ForAwait {
                pattern,
                async_iterable,
                body,
                ..
            } => {
                self.visit_expr(async_iterable);
                let pattern_bindings = self.extract_pattern_bindings(pattern);
                for binding in &pattern_bindings {
                    self.bound.insert(binding.clone());
                }
                self.visit_block(body);
                for binding in pattern_bindings {
                    self.bound.remove(&binding);
                }
            }
            ExprKind::Nursery { body, on_cancel, .. } => {
                self.visit_block(body);
                if let verum_common::Maybe::Some(b) = on_cancel {
                    self.visit_block(b);
                }
            }
            ExprKind::Throw(e)
            | ExprKind::TryBlock(e)
            | ExprKind::Typeof(e)
            | ExprKind::Yield(e) => self.visit_expr(e),
            ExprKind::TryFinally {
                try_block,
                finally_block,
            } => {
                self.visit_expr(try_block);
                self.visit_expr(finally_block);
            }
            ExprKind::TryRecover { try_block, recover }
            | ExprKind::TryRecoverFinally {
                try_block, recover, ..
            } => {
                self.visit_expr(try_block);
                match recover {
                    verum_ast::expr::RecoverBody::MatchArms { arms, .. } => {
                        for arm in arms.iter() {
                            let pattern_bindings =
                                self.extract_pattern_bindings(&arm.pattern);
                            for binding in &pattern_bindings {
                                self.bound.insert(binding.clone());
                            }
                            if let Some(ref guard) = arm.guard {
                                self.visit_expr(guard);
                            }
                            self.visit_expr(&arm.body);
                            for binding in pattern_bindings {
                                self.bound.remove(&binding);
                            }
                        }
                    }
                    verum_ast::expr::RecoverBody::Closure { body, .. } => {
                        // The closure param binds inside; conservative:
                        // visit the body (param shadowing at worst adds
                        // a capture of a same-named outer var).
                        self.visit_expr(body);
                    }
                }
                if let ExprKind::TryRecoverFinally { finally_block, .. } = &expr.kind {
                    self.visit_expr(finally_block);
                }
            }
            ExprKind::Is { expr: e, .. } => self.visit_expr(e),
            ExprKind::DestructuringAssign { pattern, value, .. } => {
                // These names are written in the enclosing scope, including
                // when the assignment is their only use inside a closure.
                for name in self.extract_pattern_bindings(pattern) {
                    if !self.bound.contains(&name) {
                        self.free.insert(name);
                    }
                }
                self.visit_expr(value);
            }
            ExprKind::MapLiteral { entries } => {
                for (k, v) in entries.iter() {
                    self.visit_expr(k);
                    self.visit_expr(v);
                }
            }
            ExprKind::SetLiteral { elements } => {
                for e in elements.iter() {
                    self.visit_expr(e);
                }
            }
            ExprKind::TensorLiteral { data, .. } => self.visit_expr(data),
            ExprKind::StreamLiteral(sl) => match &sl.kind {
                verum_ast::expr::StreamLiteralKind::Elements { elements, .. } => {
                    for e in elements.iter() {
                        self.visit_expr(e);
                    }
                }
                verum_ast::expr::StreamLiteralKind::Range { start, end, .. } => {
                    self.visit_expr(start);
                    if let verum_common::Maybe::Some(e) = end {
                        self.visit_expr(e);
                    }
                }
            },
            ExprKind::Comprehension { expr: e, clauses }
            | ExprKind::SetComprehension { expr: e, clauses }
            | ExprKind::StreamComprehension { expr: e, clauses }
            | ExprKind::GeneratorComprehension { expr: e, clauses } => {
                let mut clause_bindings: Vec<String> = Vec::new();
                for clause in clauses.iter() {
                    self.visit_comprehension_clause(clause, &mut clause_bindings);
                }
                self.visit_expr(e);
                for binding in clause_bindings {
                    self.bound.remove(&binding);
                }
            }
            ExprKind::MapComprehension {
                key_expr,
                value_expr,
                clauses,
            } => {
                let mut clause_bindings: Vec<String> = Vec::new();
                for clause in clauses.iter() {
                    self.visit_comprehension_clause(clause, &mut clause_bindings);
                }
                self.visit_expr(key_expr);
                self.visit_expr(value_expr);
                for binding in clause_bindings {
                    self.bound.remove(&binding);
                }
            }
            ExprKind::Exists { bindings, body, .. }
            | ExprKind::Forall { bindings, body, .. } => {
                let mut bound_here: Vec<String> = Vec::new();
                for qb in bindings.iter() {
                    if let verum_common::Maybe::Some(ref d) = qb.domain {
                        self.visit_expr(d);
                    }
                    let pattern_bindings = self.extract_pattern_bindings(&qb.pattern);
                    for binding in pattern_bindings {
                        self.bound.insert(binding.clone());
                        bound_here.push(binding);
                    }
                }
                self.visit_expr(body);
                for binding in bound_here {
                    self.bound.remove(&binding);
                }
            }
            ExprKind::Meta(block) => self.visit_block(block),
            ExprKind::CopatternBody { arms, .. } => {
                for arm in arms.iter() {
                    self.visit_expr(&arm.body);
                }
            }
            ExprKind::UseContext { handler, body, .. } => {
                self.visit_expr(handler);
                self.visit_expr(body);
            }
            ExprKind::Attenuate { context, .. } => self.visit_expr(context),
            ExprKind::NamedArg { value, .. } => self.visit_expr(value),
            ExprKind::Lift { expr: e } => self.visit_expr(e),
            ExprKind::StageEscape { expr: e, .. } => self.visit_expr(e),
            ExprKind::MetaFunction { args, .. } => {
                for a in args.iter() {
                    self.visit_expr(a);
                }
            }
            ExprKind::InlineAsm { operands, .. } => {
                for op in operands.iter() {
                    match &op.kind {
                        verum_ast::expr::AsmOperandKind::In { expr: e, .. } => {
                            self.visit_expr(e)
                        }
                        verum_ast::expr::AsmOperandKind::Out { place, .. } => {
                            self.visit_expr(place)
                        }
                        _ => {}
                    }
                }
            }
            // Pure type-level / token-level constructs: no runtime
            // expressions to visit. CalcBlock's calculation chain is
            // a proof-layer construct (verified, not captured).
            ExprKind::TypeExpr(_)
            | ExprKind::TypeBound { .. }
            | ExprKind::TypeProperty { .. }
            | ExprKind::Inject { .. }
            | ExprKind::Quote { .. }
            | ExprKind::MacroCall { .. }
            | ExprKind::CalcBlock(_) => {}

            // Note: Let bindings are statements (StmtKind::Let), not expressions
            // Pattern matching "let" in conditions is handled via ConditionKind::Let

            // NO catch-all — deliberately. Every ExprKind is matched
            // explicitly, so adding a new expression kind to verum_ast
            // FAILS THIS MATCH at compile time and forces a decision
            // about its free-variable semantics. The historical
            // conservative `_ => {}` silently dropped captures for 39
            // variant kinds (f-strings, select, comprehensions, …) —
            // whole stdlib fns lenient-stubbed at runtime. Exhaustive
            // matching is the structural fix for that class.
        }
    }

    /// Visits a block, handling let bindings.
    fn visit_block(&mut self, block: &verum_ast::Block) {
        self.scope_depth += 1;
        let mut block_bindings = Vec::new();

        for stmt in block.stmts.iter() {
            self.visit_stmt(stmt, &mut block_bindings);
        }

        if let Some(ref expr) = block.expr {
            self.visit_expr(expr);
        }

        // Remove block-local bindings
        for binding in block_bindings {
            self.bound.remove(&binding);
        }
        self.scope_depth -= 1;
    }

    /// Visits a statement, potentially adding bindings.
    fn visit_stmt(&mut self, stmt: &verum_ast::Stmt, block_bindings: &mut Vec<String>) {
        use verum_ast::StmtKind;

        use verum_common::Maybe;
        match &stmt.kind {
            StmtKind::Let {
                pattern,
                ty: _,
                value,
            } => {
                // Visit initializer first (before binding is in scope)
                if let Maybe::Some(init_expr) = value {
                    self.visit_expr(init_expr);
                }
                // Add pattern bindings
                let bindings = self.extract_pattern_bindings(pattern);
                for binding in &bindings {
                    self.bound.insert(binding.clone());
                    block_bindings.push(binding.clone());
                }
            }
            StmtKind::Expr { expr, .. } => {
                self.visit_expr(expr);
            }
            StmtKind::Item(_) => {
                // Items (functions, types) don't introduce local variable bindings
            }
            _ => {}
        }
    }

    /// Visits a condition (if condition, while condition).
    /// Visits one comprehension clause, accumulating pattern/let
    /// bindings into `bound` (and `bound_out` for caller-side removal
    /// after the element expression is visited). Iterator / condition
    /// / initializer expressions are visited BEFORE their clause's
    /// bindings take effect, mirroring evaluation order.
    fn visit_comprehension_clause(
        &mut self,
        clause: &verum_ast::expr::ComprehensionClause,
        bound_out: &mut Vec<String>,
    ) {
        use verum_ast::expr::ComprehensionClauseKind;
        match &clause.kind {
            ComprehensionClauseKind::For { pattern, iter } => {
                self.visit_expr(iter);
                for binding in self.extract_pattern_bindings(pattern) {
                    self.bound.insert(binding.clone());
                    bound_out.push(binding);
                }
            }
            ComprehensionClauseKind::If(cond) => self.visit_expr(cond),
            ComprehensionClauseKind::Let { pattern, value, .. } => {
                self.visit_expr(value);
                for binding in self.extract_pattern_bindings(pattern) {
                    self.bound.insert(binding.clone());
                    bound_out.push(binding);
                }
            }
        }
    }

    fn visit_condition(&mut self, condition: &verum_ast::IfCondition) {
        use verum_ast::ConditionKind;

        for cond in condition.conditions.iter() {
            match cond {
                ConditionKind::Expr(expr) => {
                    self.visit_expr(expr);
                }
                ConditionKind::Let { pattern, value } => {
                    self.visit_expr(value);
                    // Let condition bindings are only for then branch,
                    // handled at the if expression level
                    let _ = pattern;
                }
            }
        }
    }

    /// Extracts variable names bound by a pattern.
    fn extract_pattern_bindings(&self, pattern: &verum_ast::Pattern) -> Vec<String> {
        let mut bindings = Vec::new();
        self.extract_pattern_bindings_inner(pattern, &mut bindings);
        bindings
    }

    fn extract_pattern_bindings_inner(
        &self,
        pattern: &verum_ast::Pattern,
        bindings: &mut Vec<String>,
    ) {
        use verum_ast::PatternKind;

        match &pattern.kind {
            PatternKind::Ident { name, .. } => {
                bindings.push(name.name.to_string());
            }
            PatternKind::Tuple(patterns) => {
                for p in patterns.iter() {
                    self.extract_pattern_bindings_inner(p, bindings);
                }
            }
            PatternKind::Record { fields, .. } => {
                use verum_common::Maybe;
                for field in fields.iter() {
                    if let Maybe::Some(ref pat) = field.pattern {
                        self.extract_pattern_bindings_inner(pat, bindings);
                    } else {
                        // Shorthand pattern - the field name itself is the binding
                        bindings.push(field.name.name.to_string());
                    }
                }
            }
            PatternKind::Variant { data, .. } => {
                use verum_ast::VariantPatternData;
                use verum_common::Maybe;
                match data {
                    Maybe::Some(VariantPatternData::Tuple(patterns)) => {
                        for p in patterns.iter() {
                            self.extract_pattern_bindings_inner(p, bindings);
                        }
                    }
                    Maybe::Some(VariantPatternData::Record { fields, .. }) => {
                        for field in fields.iter() {
                            if let Maybe::Some(ref pat) = field.pattern {
                                self.extract_pattern_bindings_inner(pat, bindings);
                            } else {
                                // Shorthand pattern - the field name itself is the binding
                                bindings.push(field.name.name.to_string());
                            }
                        }
                    }
                    Maybe::None => {
                        // Unit variant (no data) - no bindings
                    }
                }
            }
            PatternKind::Or(patterns) => {
                // For or patterns, we need all branches to bind the same names
                // Just extract from the first one
                if let Some(first) = patterns.first() {
                    self.extract_pattern_bindings_inner(first, bindings);
                }
            }
            PatternKind::Paren(inner) => {
                self.extract_pattern_bindings_inner(inner, bindings);
            }
            PatternKind::Wildcard
            | PatternKind::Literal(_)
            | PatternKind::Rest
            | PatternKind::Range { .. }
            | PatternKind::Reference { .. }
            | PatternKind::View { .. } => {
                // These don't bind variables (Reference does, but recursively via inner)
            }
            PatternKind::Stream {
                head_patterns,
                rest,
            } => {
                // Stream patterns bind variables from head patterns and optionally the rest
                for p in head_patterns.iter() {
                    self.extract_pattern_bindings_inner(p, bindings);
                }
                if let verum_common::Maybe::Some(rest_ident) = rest {
                    bindings.push(rest_ident.name.to_string());
                }
            }
            _ => {}
        }
    }
}

