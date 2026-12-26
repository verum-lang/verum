//! Set up a function's lexical scope before checking its body and discharge
//! obligations while that scope is still live. Keep these passes out of the
//! expression-checking call stack, including for nested function declarations.
use super::*;

impl TypeChecker {
    pub(super) fn bind_function_generics(
        &mut self,
        func: &FunctionDecl,
        func_type_param_by_name: &Map<Text, TypeVar>,
        func_value_parameters_by_name: &Map<Text, Type>,
    ) -> Result<()> {
        // Process generic parameters (type parameters and meta parameters)
        // Meta system: unified compile-time computation via "meta fn", "meta" parameters, @derive macros, tagged literals, all under single "meta" concept — Meta parameters for compile-time computation
        for generic_param in &func.generics {
            use verum_ast::ty::GenericParamKind;
            match &generic_param.kind {
                GenericParamKind::Type { name, bounds, .. } => {
                    let name_text: Text = name.name.clone();
                    // REUSE the variable the first pass gave this parameter.
                    //
                    // This loop used to mint a second fresh one and redefine
                    // the name with it, so `T` meant one variable in the
                    // SIGNATURE — the parameter types, the declared return
                    // type, and the published scheme, all built above — and a
                    // different variable everywhere in the BODY, which is
                    // resolved after this point. Two variables cannot
                    // contradict each other, which is why
                    // `fn f<T>(t: T) -> Int { t }` type-checked: the body's
                    // `t` was the body's T, free to become Int, while the
                    // declared return stayed the signature's T, untouched.
                    //
                    // Minting is kept only for a parameter the first pass did
                    // not see (it handles `GenericParamKind::Type`; anything
                    // reaching here under another shape still needs a var).
                    let tvar = match func_type_param_by_name.get(&name_text) {
                        Some(existing) => *existing,
                        None => TypeVar::fresh(),
                    };
                    let type_var = Type::Var(tvar);
                    // Add to value environment (for type checking expressions)
                    self.ctx.env.insert_type_parameter_mirror(
                        name.name.clone(),
                        TypeScheme::mono(type_var.clone()),
                    );
                    // ALSO add to type environment (for type name resolution)
                    // This allows T to be used in type positions like: fn foo<T>(x: T) -> T
                    self.ctx.define_type(name_text.clone(), type_var);

                    // Register bounds from generic parameter declaration
                    // Example: fn foo<T: Clone>(x: T) -> T { ... }
                    if !bounds.is_empty() {
                        let protocol_bounds =
                            self.convert_type_bounds_for_receiver(bounds, Some(&Type::Var(tvar)))?;

                        // CRITICAL: Register bounds in type_var_bounds for auto-deref
                        self.register_type_var_bounds(tvar, protocol_bounds.clone());

                        let type_param = crate::context::TypeParam::new(name_text, name.span)
                            .with_bounds(protocol_bounds);
                        self.ctx.env.add_type_param(type_param);
                    }
                }
                GenericParamKind::Meta {
                    name,
                    ty,
                    refinement,
                } => {
                    let meta_ty = func_value_parameters_by_name.get(&name.name).cloned()
                        .ok_or_else(|| TypeError::UniverseBinding {
                            message: "function body lost its declared value binder".into(), span: name.span,
                        })?;

                    // Add to environment
                    self.ctx
                        .env
                        .insert_meta_parameter(name.name.clone(), TypeScheme::mono(meta_ty));
                }
                GenericParamKind::Const { name, ty } => {
                    // Deprecated const generics - convert to meta
                    // Meta system: unified compile-time computation via "meta fn", "meta" parameters, @derive macros, tagged literals, all under single "meta" concept — Migration from const generics
                    self.emit_diagnostic(
                        DiagnosticBuilder::warning()
                            .message(format!(
                                "const generics are deprecated: `{}`\n  \
                                 help: use meta parameters instead\n  \
                                 example: `{}: meta <type>`",
                                name.name, name.name
                            ))
                            // The declaration's own span; without it the
                            // diagnostic renders positionless.
                            .span(span_to_line_col(func.span))
                            .build(),
                    );
                    let meta_ty = func_value_parameters_by_name.get(&name.name).cloned()
                        .ok_or_else(|| TypeError::UniverseBinding {
                            message: "function body lost its declared value binder".into(), span: name.span,
                        })?;
                    self.ctx
                        .env
                        .insert_meta_parameter(name.name.clone(), TypeScheme::mono(meta_ty));
                }
                GenericParamKind::Lifetime { name } => {
                    // Lifetime parameters for borrow checking
                    // Reference validation: ensuring mutable references are exclusive, immutable references allow sharing, no aliasing violations — Lifetime annotations
                    // For now, track lifetime names for future implementation
                    self.emit_diagnostic(
                        DiagnosticBuilder::warning()
                            .message(format!(
                                "lifetime parameter `{}` - lifetimes are implicit in Verum\n  \
                                 note: explicit lifetime bounds will be supported in future versions\n  \
                                 help: remove this parameter for now",
                                name.name
                            ))
                            // The declaration's own span; without it the
                            // diagnostic renders positionless.
                            .span(span_to_line_col(func.span))
                            .build()
                    );
                }
                GenericParamKind::HigherKinded {
                    name,
                    arity,
                    bounds,
                } => {
                    // Higher-kinded type parameters: F<_>: Functor, F<_, _>, etc.
                    // Higher-kinded types (HKTs): type constructors as first-class entities, kind inference (Type -> Type), HKT instantiation — Higher-kinded types
                    //

                    // HKT parameters represent type constructors, not concrete types.
                    // F<_> has kind * -> *, F<_, _> has kind * -> * -> *, etc.
                    //

                    // Example:
                    //  fn map<F<_>: Functor>(x: F<Int>) -> F<Text>
                    //  Here F is a type constructor like List, Maybe, etc.
                    use crate::advanced_protocols::Kind;

                    let name_text: Text = name.name.clone();

                    // Build the kind based on arity: * -> * -> ... -> *
                    let kind = match *arity {
                        0 => Kind::type_kind(),          // Degenerate case
                        1 => Kind::unary_constructor(),  // * -> *
                        2 => Kind::binary_constructor(), // * -> * -> *
                        n => {
                            // For higher arities, build the kind recursively
                            let mut k = Kind::Type;
                            for _ in 0..n {
                                k = Kind::Arrow(Box::new(Kind::Type), Box::new(k));
                            }
                            k
                        }
                    };

                    // Create a type constructor with the appropriate kind
                    let type_constructor = Type::type_constructor(name_text.clone(), *arity, kind);

                    self.ctx.env.insert_type_parameter_mirror(
                        name.name.clone(),
                        TypeScheme::mono(type_constructor.clone()),
                    );
                    self.ctx.define_type(name_text.clone(), type_constructor);

                    // Register bounds if present (e.g., F<_>: Functor)
                    if !bounds.is_empty() {
                        let protocol_bounds =
                            self.convert_type_bounds_to_protocol_bounds(bounds)?;
                        let type_param = crate::context::TypeParam::new(name_text, name.span)
                            .with_bounds(protocol_bounds);
                        self.ctx.env.add_type_param(type_param);
                    }
                }
                GenericParamKind::Context { name } => {
                    // Context parameters for context polymorphism
                    // Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 17.2
                    //

                    // Context parameters allow higher-order functions to propagate contexts
                    // from their callbacks. Example:
                    //  fn map<T, U, using C>(iter: I, f: fn(T) -> U using C) -> MapIter<T, U> using C
                    //

                    // The context variable C is unified with the actual contexts of the callback
                    // and propagated to the outer function's context requirements.

                    let name_text: Text = name.name.clone();

                    // Create a fresh type variable for the context parameter
                    // This will be unified with actual context lists when the function is called
                    let tvar = TypeVar::fresh();
                    let context_var = Type::Var(tvar);

                    // Register in the environment so it can be referenced in function signature
                    self.ctx
                        .env
                        .insert(name.name.clone(), TypeScheme::mono(context_var.clone()));

                    // Also register as a type so it can be used in `using C` clauses
                    self.ctx.define_type(name_text, context_var);
                }
                GenericParamKind::Level { .. } => {
                    // Level binders live in the dedicated lexical universe scope;
                    // they are neither ordinary values nor ordinary types.
                }
                GenericParamKind::KindAnnotated {
                    name,
                    kind: kind_ann,
                    bounds,
                } => {
                    // Kind-annotated HKT parameter: F: Type -> Type
                    // Behaves like HigherKinded: create a typed type constructor with the
                    // annotated kind, register it in the environment and kind_inferer.
                    use crate::advanced_protocols::Kind as AdvKind;
                    let name_text: Text = name.name.clone();

                    // Convert AST kind annotation to kind_inference::Kind
                    let ki_kind = Self::ast_kind_to_infer_kind(kind_ann);

                    // Derive arity from the kind annotation for Type::type_constructor
                    let arity = kind_ann.arity();

                    // Build advanced_protocols::Kind from arity (compatible representation)
                    let adv_kind = match arity {
                        0 => AdvKind::type_kind(),
                        1 => AdvKind::unary_constructor(),
                        2 => AdvKind::binary_constructor(),
                        n => {
                            let mut k = AdvKind::Type;
                            for _ in 0..n {
                                k = AdvKind::Arrow(Box::new(AdvKind::Type), Box::new(k));
                            }
                            k
                        }
                    };

                    let type_constructor =
                        Type::type_constructor(name_text.clone(), arity, adv_kind);

                    self.ctx.env.insert_type_parameter_mirror(
                        name.name.clone(),
                        TypeScheme::mono(type_constructor.clone()),
                    );
                    self.ctx.define_type(name_text.clone(), type_constructor);

                    // Register in kind_inferer with the explicitly declared kind
                    self.kind_inferer
                        .register_type_constructor(name_text.clone(), ki_kind);

                    // Register protocol bounds if present
                    if !bounds.is_empty() {
                        let protocol_bounds =
                            self.convert_type_bounds_to_protocol_bounds(bounds)?;
                        let type_param = crate::context::TypeParam::new(name_text, name.span)
                            .with_bounds(protocol_bounds);
                        self.ctx.env.add_type_param(type_param);
                    }
                }
            }
        }

        // Process where clause constraints: where type T: Clone
        // Generic bounds tracking: type parameters carry protocol constraints (e.g., T: Ord) that are checked at instantiation sites
        if let Some(ref where_clause) = func.generic_where_clause {
            for predicate in &where_clause.predicates {
                use verum_ast::ty::WherePredicateKind;
                match &predicate.kind {
                    WherePredicateKind::Type { ty, bounds } => {
                        // Extract type parameter name from the type
                        if let verum_ast::ty::TypeKind::Path(path) = &ty.kind
                            && let Some(ident) = path.as_ident()
                        {
                            let param_name: Text = ident.name.clone();

                            // A `where` clause is processed AFTER the
                            // body's rigid scope is installed, so a
                            // parameter written `fn f<T>(…) where T: P`
                            // entered that scope looking unbounded. Correct
                            // the flag here, or every `where`-bounded
                            // combinator in `core/` is rejected for using
                            // what its bound promised.
                            if !bounds.is_empty()
                                && let Some(tvar) = func_type_param_by_name.get(&param_name)
                            {
                                self.unifier.mark_rigid_bounded(*tvar);
                            }

                            let subject = self.ast_to_type(ty)?;
                            let protocol_bounds =
                                self.convert_type_bounds_for_receiver(bounds, Some(&subject))?;

                            // CRITICAL FIX: Register bounds in type_var_bounds map for auto-deref
                            // This enables *r to work when r: Ref<T>
                            // Spec: L0-critical/reference_system/reference_tiers/tier_conversion.vr
                            if !protocol_bounds.is_empty() {
                                // Find the TypeVar associated with this type parameter
                                if let Maybe::Some(type_val) = self.ctx.lookup_type(&param_name) {
                                    if let Type::Var(tvar) = type_val {
                                        self.register_type_var_bounds(
                                            *tvar,
                                            protocol_bounds.clone(),
                                        );
                                    }
                                }
                            }

                            // Add or update type parameter with bounds
                            let type_param =
                                crate::context::TypeParam::new(param_name.clone(), predicate.span)
                                    .with_bounds(protocol_bounds);
                            self.ctx.env.add_type_param(type_param);
                        }
                    }
                    _ => {
                        // Other where predicate kinds (Meta, Value, Ensures) handled elsewhere
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn bind_function_parameters(
        &mut self,
        func: &FunctionDecl,
        scoped_inputs: &[usize],
        term_owner: Option<&Text>,
        param_types: &[Type],
    ) -> Result<()> {
        // ============================================================
        // Track Function Parameters for Return Lifetime Validation
        // Return reference validation: ensuring returned references do not outlive their referents via escape analysis — Return lifetime validation
        // ============================================================
        // Clear and populate current_function_params with parameter names.
        // This is used to distinguish local variables from parameters when
        // checking return values for dangling references.
        self.current_function_params.clear();

        // Bind parameters and register their types
        for (i, param) in func.params.iter().enumerate() {
            match &param.kind {
                FunctionParamKind::Regular { pattern, ty, .. } => {
                    let param_ty = if term_owner.is_some() { param_types[i].clone() } else { self.declared_type(ty)? };

                    // A parameter pattern is matched against whatever the
                    // caller passes, so it must ALWAYS match. Measured
                    // 2026-09-03, before this check existed:
                    //
                    //     type Event is Keypress(Int) | Click(Int);
                    //     fn handle(Event.Keypress(code): Event) -> Int { code }
                    //     handle(Event.Click(999))
                    //
                    //   `verum check`  -> clean
                    //   interpreted    -> prints `Variant(27149)`
                    //
                    // i.e. a function declared to return `Int` returned a raw
                    // variant handle. Not a panic and not the payload — a
                    // wrong value of the wrong type, silently. The control
                    // (an irrefutable tuple pattern in the same position)
                    // was accepted then and is accepted now.
                    //
                    // `VERUM_NO_PARAM_PATTERN_CHECK=1` switches this off, so
                    // the radius is an A/B inside one binary.
                    if std::env::var_os("VERUM_NO_PARAM_PATTERN_CHECK").is_none()
                        && let Some(what) = refutable_pattern_kind(pattern)
                    {
                        self.push_diagnostic_for(TypeError::OtherWithCodeSpanned {
                            code: verum_common::Text::from("E429"),
                            msg: verum_common::Text::from(format!(
                                "{} cannot be a parameter pattern — a parameter is \
                                 matched against whatever the caller passes, so it \
                                 must always match\n  \
                                 help: bind the parameter to a name and `match` on it \
                                 in the body",
                                what
                            )),
                            span: param.span,
                        });
                    }
                    if crate::env_flag_set!("VERUM_TRACE_CAPS") {
                        // T0918: what the binding ACTUALLY holds.
                        // Structural, not Display — Display was one of
                        // the two channels under suspicion, and printing
                        // through a suspect channel measures nothing.
                        //
                        // It answered both questions at once and refuted
                        // both hypotheses: the binding carries
                        // `CapabilityRestricted { base: Named{Store},
                        // capabilities: {ReadOnly} }`, and Display prints
                        // it faithfully. The misleading `found 'Store'`
                        // comes from inside the unifier's own deliberate
                        // peel.
                        eprintln!("[caps] param bound as: {:?}", param_ty);
                    }

                    // Track parameter name for return lifetime validation
                    if let verum_ast::pattern::PatternKind::Ident { name, .. } = &pattern.kind {
                        self.current_function_params
                            .insert(verum_common::Text::from(name.name.as_str()));
                    }

                    // Register parameter type in type registry
                    // Extract parameter name for registration
                    if let verum_ast::pattern::PatternKind::Ident { name, .. } = &pattern.kind {
                        self.type_registry.register_var(
                            param.span,
                            name.name.clone(),
                            param_ty.clone(),
                        );
                    }

                    self.bind_parameter_pattern(pattern, &param_ty)?;
                    if scoped_inputs.contains(&i) {
                        self.bind_scoped_parameter(pattern, param.span)?;
                    }
                    if let Some(owner) = term_owner
                        && let verum_ast::PatternKind::Ident { name, mutable: false, by_ref: false, subpattern: None } = &pattern.kind {
                        self.bind_body_term(&name.name, owner, i, param_ty);
                    }
                }
                FunctionParamKind::SelfValue
                | FunctionParamKind::SelfValueMut
                | FunctionParamKind::SelfRef
                | FunctionParamKind::SelfRefMut
                | FunctionParamKind::SelfRefChecked
                | FunctionParamKind::SelfRefCheckedMut
                | FunctionParamKind::SelfRefUnsafe
                | FunctionParamKind::SelfRefUnsafeMut
                | FunctionParamKind::SelfOwn
                | FunctionParamKind::SelfOwnMut => {
                    // Track self as a parameter for return lifetime validation
                    self.current_function_params
                        .insert(verum_common::Text::from("self"));

                    // Bind self parameter using current_self_type
                    if let Maybe::Some(ref self_ty) = self.current_self_type {
                        let param_ty = Self::declared_receiver_reference(&param.kind, self_ty)
                            .unwrap_or_else(|| self_ty.clone());

                        // Register self in the environment
                        self.ctx
                            .env
                            .insert("self", TypeScheme::mono(param_ty.clone()));
                        if let Some(owner) = term_owner
                            && matches!(param.kind, FunctionParamKind::SelfValue | FunctionParamKind::SelfRef | FunctionParamKind::SelfRefChecked) {
                            self.bind_body_term(&"self".into(), owner, i, self_ty.clone());
                        }
                        self.ctx.env.set_binding_loan_region("self", self.borrow_tracker.scope_depth());
                        if self.is_exclusive_owned_component(&param_ty)
                            || self.type_contains_affine(&param_ty)
                        {
                            self.affine_tracker.bind_container("self", param_ty.clone(), param.span);
                        }
                        self.bind_parameter_origin("self", &param_ty, param.span)?;
                        if scoped_inputs.contains(&i) {
                            self.bind_scoped_name(&"self".into(), param.span)?;
                        }
                        if matches!(param.kind, FunctionParamKind::SelfValueMut | FunctionParamKind::SelfOwnMut) {
                            self.ctx.env.mark_mutable_place("self");
                        }

                        // Register in type registry
                        self.type_registry
                            .register_var(param.span, "self".into(), param_ty);
                    } else {
                        return Err(TypeError::Other(
                            "self parameter requires method context (implement block)".into(),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn bind_function_contexts(
        &mut self,
        func: &FunctionDecl,
        context_requirement: Option<&crate::di::requirement::ContextRequirement>,
    ) -> Result<()> {
        // Bind context names to their types in the environment
        // This allows functions using contexts to access them by name
        // e.g., `fn greet() using Logger { Logger.log("hi"); }`
        if let Some(req) = context_requirement {
            for context_ref in req.iter() {
                // An exclusion is recorded in the requirement set below. It
                // must not introduce a local value or materialize a provider.
                if context_ref.is_negative {
                    continue;
                }
                let context_name = &context_ref.name;
                // NAME-COLLISION GUARD (mirrors the one in
                // infer_method_call_inner_impl): if the user defined
                // `type X` or `implement X { ... }` with the same
                // spelling as the context, do NOT shadow the user's
                // type binding in env with the synthetic context
                // Record. Otherwise `let b = X.method(...)` resolves
                // against the context's method signatures instead of
                // the user's impl, producing bogus downstream types.
                // Guard: skip the synthetic context binding only if a USER
                // type (not the context's own placeholder) claims the same
                // name. If `context_name` appears in `context_declarations`
                // it is the context itself — never a user type shadow. This
                // prevents the placeholder `Named { path: Logger }` that
                // `register_stdlib_context_full` leaves in `type_defs` from
                // being mistaken for a user-declared `type Logger`.
                let is_registered_context = self.context_declarations.contains_key(context_name);
                let user_type_shadows_context = if is_registered_context {
                    false
                } else {
                    let has_inherent = self
                        .inherent_methods
                        .read()
                        .get(context_name)
                        .map(|m| !m.is_empty())
                        .unwrap_or(false);
                    let has_type_params = matches!(
                        self.ctx
                            .lookup_type(format!("__type_params_{}", context_name).as_str()),
                        Option::Some(_)
                    );
                    let has_type = matches!(
                        self.ctx.lookup_type(context_name.as_str()),
                        Option::Some(Type::Named { .. })
                            | Option::Some(Type::Record(_))
                            | Option::Some(Type::Variant(_))
                            | Option::Some(Type::Placeholder { .. })
                    );
                    has_inherent || has_type_params || has_type
                };
                if user_type_shadows_context {
                    continue;
                }
                self.materialize_context_value(context_name);
                if let Maybe::Some(context_type) =
                    self.context_resolver.get_context_type(context_name)
                {
                    // ============================================================================
                    // CRITICAL FIX: Apply type arguments for parameterized contexts
                    // ============================================================================
                    // For generic contexts like `Cache<User>`, we need to:
                    // 1. Get the generic context type with Record { get: fn(Text) -> Maybe<T>, ... }
                    // 2. Substitute type arguments (User for T) in all method types
                    // 3. Bind the specialized type to the variable/alias
                    //

                    // Context provision: "provide ContextName = implementation" installs a provider in lexical scope via task-local storage (theta) — Parameterized Contexts
                    // ============================================================================
                    let specialized_type = if !context_ref.type_args.is_empty() {
                        // Build substitution from context type params to concrete args
                        // Get type params from the context definition
                        let type_params_key = format!("__context_type_params_{}", context_name);
                        let type_params: List<verum_common::Text> =
                            match self.ctx.lookup_type(type_params_key.as_str()) {
                                Option::Some(Type::Record(params_map)) => {
                                    params_map.keys().cloned().collect()
                                }
                                _ => {
                                    // Fall back to generic params from declaration
                                    // For single-param contexts like Cache<T>, use "T"
                                    if context_ref.type_args.len() == 1 {
                                        List::from(vec![verum_common::Text::from("T")])
                                    } else {
                                        List::new()
                                    }
                                }
                            };

                        // Build substitution map: T -> User, K -> KeyType, etc.
                        let mut subst_map = indexmap::IndexMap::new();
                        for (param_name, arg_name) in
                            type_params.iter().zip(context_ref.type_args.iter())
                        {
                            // Resolve the type argument name to an actual type
                            let arg_ty = self
                                .ctx
                                .lookup_type(arg_name.as_str())
                                .cloned()
                                .unwrap_or_else(|| {
                                    // If not found, create a Named type for the argument
                                    Type::Named {
                                        path: verum_ast::ty::Path::from_ident(
                                            verum_ast::ty::Ident::new(
                                                arg_name.as_str(),
                                                Span::default(),
                                            ),
                                        ),
                                        args: List::new(),
                                    }
                                });
                            subst_map.insert(param_name.clone(), arg_ty);
                        }

                        // Apply substitution to the context type
                        self.substitute_type_params(context_type, &subst_map)
                    } else {
                        context_type.clone()
                    };

                    // Add the context to the environment as a variable
                    self.ctx.env.insert(
                        context_name.as_str(),
                        TypeScheme::mono(specialized_type.clone()),
                    );

                    // ============================================================================
                    // CRITICAL FIX: Also bind alias as variable if present
                    // ============================================================================
                    // For aliased contexts (`Database as source`) or named contexts (`db: Database`),
                    // the alias should be bound as a variable so it can be used in the function body.
                    //

                    // Example: `fn migrate() using [Database as source, Database as target] { ... }`
                    //  - `source` and `target` should be bound to the Database context type
                    //

                    // Example: `fn handle() using [db: Database, log: Logger] { ... }`
                    //  - `db` and `log` should be bound to Database and Logger respectively
                    //

                    // Context declaration: "context Name { ... }" with method signatures, contexts are NOT types (separate namespace) — 1.2 - Aliased Contexts
                    // Context declaration: "context Name { ... }" with method signatures, contexts are NOT types (separate namespace) — 1 - Named Contexts
                    // ============================================================================
                    if let Maybe::Some(ref alias) = context_ref.alias {
                        self.ctx
                            .env
                            .insert(alias.as_str(), TypeScheme::mono(specialized_type.clone()));
                    }
                }
            }

        }

        // ============================================================
        // Set up current function contexts (ContextChecker integration)
        // Context type system integration: context requirements tracked in function types, checked at call sites — Type System Integration
        // ============================================================
        // Build a ContextSet from the function's context requirements and
        // set it as the current function's available contexts. This enables
        // context satisfaction validation in function calls.
        self.current_source_contexts = func.contexts.iter().cloned().collect();
        if let Some(req) = context_requirement {
            let mut context_set = ContextSet::new();
            for context_ref in req.iter() {
                context_set.add(if context_ref.is_negative {
                    ContextRequirement::negative(context_ref.name.clone(), func.span)
                } else {
                    ContextRequirement::new(context_ref.name.clone(), func.span)
                });
            }
            // Also set up the context checker's required contexts
            self.context_checker.set_required(context_set.clone());
            self.current_function_contexts = Maybe::Some(context_set);
        } else {
            // No context requirements - clear the context checker's required contexts
            self.context_checker.set_required(ContextSet::new());
            self.current_function_contexts = Maybe::None;
        };
        Ok(())
    }

    pub(super) fn discharge_function_obligations(
        &mut self,
        func: &FunctionDecl,
        func_type_param_vars: &[TypeVar],
        ambiguity_mark: usize,
        proto_static_mark: usize,
        overload_mark: usize,
    ) -> Result<()> {
        // AMBIGUITY-E404-1 (T0585): judge this function's ambiguity
        // candidates now that the WHOLE body has constrained what it
        // can. An un-annotated `let` whose normalized type still
        // carries free inference variables is genuinely ambiguous —
        // no later code exists to determine it. E404 per binding;
        // the diagnostic (error severity) fails the check without
        // aborting it, so every ambiguous binding in the function is
        // reported (STMT-RECOVERY-1 discipline).
        let judged: Vec<_> = self.pending_ambiguity.drain(ambiguity_mark..).collect();
        for (bind_name, bind_span, bind_ty) in judged {
            // The candidate was recorded at LET time — every binding the
            // rest of the body established lives in the unifier, so
            // apply BEFORE judging (pre-fix `Maybe.Some(5)` reported
            // `Maybe<_>`: the payload var WAS bound to Int two
            // statements later, the judge just never looked).
            let resolved = self.normalize_type(&self.unifier.apply(&bind_ty));
            let free = resolved.free_vars();
            if free.is_empty() {
                continue;
            }
            // GENERIC-PARAM EXEMPTION (T0148 protocols leg): the
            // enclosing fn's OWN type params are determined BY THE
            // CALLER — rank-1 polymorphism. `three_way_max<T: Ord>`'s
            // `let ab = if a.ge(&b) { a } else { b }` types as T; the
            // judge saw T's var as free and E404'd a perfectly
            // determined binding. A candidate whose free vars all
            // belong to the fn's declared params is not ambiguous.
            // The comparison must run through the UNIFIER. `resolved` is
            // already `apply`d, so its free vars are representatives,
            // while `func_type_param_vars` holds the vars minted when the
            // signature was read. Union-find is free to pick either side
            // as the representative, so raw `p == v` equality answers
            // "is this the declared param" only when the coin landed one
            // way. Measured: `fn f<T>(x: T) -> Int { let y = x; 1 }` and
            // even `let y: T = x;` — an EXPLICIT annotation — were
            // reported "not fully determined by this function" (T0708
            // acceptance; the same E404 read as a protocol-signature
            // defect for days).
            if crate::env_flag_set!("VERUM_TRACE_AMBIG") {
                eprintln!(
                    "[ambig] bind={} resolved={} free={:?} fn_params={:?}",
                    bind_name,
                    resolved,
                    free.iter().map(|v| format!("{v:?}")).collect::<Vec<_>>(),
                    func_type_param_vars
                        .iter()
                        .map(|v| format!("{v:?}"))
                        .collect::<Vec<_>>()
                );
            }
            // The declared-param vars must be read from the ENVIRONMENT at
            // judge time, not from the list minted while the signature was
            // read. Measured: for `fn f<T>(x: T) -> Int { let y = x; 1 }`
            // the trace printed
            //     free=["TypeVar(24186)"]  fn_params=["TypeVar(24185)"]
            // — adjacent ids, i.e. the body-check re-bound `T` to a FRESH
            // var, so comparing against the captured list (or its unifier
            // images) can never match and every generic-typed binding whose
            // type is not pinned by the return type was reported ambiguous.
            // `self.ctx.lookup_type(name)` is what the body actually used.
            let mut param_reprs: List<Type> = func_type_param_vars
                .iter()
                .map(|p| self.unifier.apply(&Type::Var(*p)))
                .collect();
            for generic_param in &func.generics {
                if let verum_ast::ty::GenericParamKind::Type { name, .. } = &generic_param.kind
                {
                    let bound = self.ctx.lookup_type(name.name.as_str()).cloned();
                    if let Some(bound) = bound {
                        param_reprs.push(self.unifier.apply(&bound));
                    }
                }
            }
            // T0741 PROBE: `VERUM_TRACE_AMBIG_FREE=1` prints what this decision
            // sees. Seven candidate causes have been falsified by measurement;
            // this distinguishes the last two — either the declared-parameter
            // list is EMPTY here for an impl method (so the seeding path is not
            // reached), or the decision consults something else entirely.
            if crate::env_flag_set!("VERUM_TRACE_AMBIG_FREE") {
                eprintln!(
                    "[ambig-free] free={} func_type_param_vars={} param_reprs={}",
                    free.len(),
                    func_type_param_vars.len(),
                    param_reprs.len()
                );
            }
            if free.iter().all(|v| {
                let v_repr = self.unifier.apply(&Type::Var(*v));
                self.unifier.is_rigid(*v)
                    || func_type_param_vars.iter().any(|p| p == v)
                    || param_reprs.iter().any(|r| r == &v_repr)
                    // T0741: a var that a TYPE NAME is bound to is a declared
                    // parameter, not an unsolved inference variable.
                    //
                    // `func_type_param_vars` is filled from `func.generics`,
                    // and a method of `implement<T> W<T>` declares no generics
                    // of its own — the block does. Measured with the probes
                    // above: `generics=0`, list empty, and the identical body
                    // written as a generic function has `generics=1` and checks
                    // clean. Consulting the binding instead of the declaration
                    // covers both spellings without threading a carrier through
                    // the passes (two attempts at that carrier were inert).
                    || self
                        .ctx
                        .type_defs
                        .values()
                        .any(|bound| matches!(bound, Type::Var(tv) if tv == v))
            }) {
                continue;
            }
            // SHAPE criterion v2 (T0585/T0701 calibration against BOTH
            // ground truths — the ambiguous_types spec AND the
            // conformance corpus):
            //
            //  E404 (shape undetermined):
            //   * bare var / var-headed application;
            //   * container positions whose free var IS the point of
            //     the value — array/slice element (`[]` → `[_; 0]`),
            //     function param/return (`|x| x` → `fn(_) -> _`),
            //     tuple element;
            //   * a nominal application whose EVERY argument is free
            //     (`Maybe<_>`, `List<_>`, `Item<_>` — nothing about
            //     the instantiation was ever determined).
            //
            //  Defaulted (compiles):
            //   * a nominal application with AT LEAST ONE bound
            //     argument, and a mixed variant body with a bound
            //     payload slot — `try_fold`'s `Ok(Int) | Err(_)`
            //     leaves only the never-constructed Err payload free;
            //     that slot defaults (Never-style) instead of failing
            //     the whole binding.
            fn arg_free(ty: &Type) -> bool {
                !ty.free_vars().is_empty()
            }
            fn shape_undetermined(ty: &Type) -> bool {
                match ty {
                    Type::Var(_) => true,
                    Type::TypeApp { constructor, .. } => {
                        matches!(constructor.as_ref(), Type::Var(_))
                    }
                    Type::Reference { inner, .. }
                    | Type::CheckedReference { inner, .. }
                    | Type::UnsafeReference { inner, .. }
                    | Type::Ownership { inner, .. } => shape_undetermined(inner),
                    Type::Tuple(parts) => parts.iter().any(shape_undetermined),
                    Type::Array { element, .. } | Type::Slice { element } => {
                        arg_free(element)
                    }
                    Type::Function {
                        params,
                        return_type,
                        ..
                    } => params.iter().any(arg_free) || arg_free(return_type),
                    Type::Generic { args, .. } | Type::Named { args, .. }
                        if !args.is_empty() =>
                    {
                        args.iter().all(arg_free)
                    }
                    Type::Variant(slots) => {
                        // Mixed body with any BOUND payload defaults the
                        // free slots; all-free (unit-only counts as
                        // structure, not as a binding fact when every
                        // payload-carrying slot is free) → undetermined.
                        //
                        // Slots are judged by THIS criterion recursively,
                        // not by the blunt any-free-var test: `Maybe.Some(
                        // Result.Ok(text))` judges `Some(Ok(Text) | Err(_))
                        // | None(Unit)` — the Some slot carries a free var
                        // (the never-constructed inner Err payload), but
                        // its own shape is a MIXED variant with a bound
                        // slot, exactly the try_fold shape this judge
                        // documents as defaultable.  The flat `arg_free`
                        // read E404'd it (VCS move_patterns.vr, 19-spec
                        // 'Typecheck unexpectedly failed' cluster).
                        let payload_slots: Vec<&Type> = slots
                            .iter()
                            .map(|(_, p)| p)
                            .filter(|p| !matches!(p, Type::Unit))
                            .collect();
                        !payload_slots.is_empty()
                            && payload_slots.iter().all(|p| shape_undetermined(p))
                    }
                    _ => false,
                }
            }
            if !shape_undetermined(&resolved) {
                continue;
            }
            let e = TypeError::OtherWithCodeSpanned {
                code: Text::from("E404"),
                msg: Text::from(format!(
                    "Ambiguous type for `{}`: the inferred type `{}` is not fully \
                     determined by this function — add a type annotation \
                     (e.g. `let {}: <Type> = …;`)",
                    bind_name,
                    resolved,
                    bind_name,
                )),
                span: bind_span,
            };
            self.push_diagnostic_for(e);
        }

        // PROTO-STATIC-EXISTENTIAL discharge (T0585): every protocol-
        // receiver static call this function made either resolved its
        // implementor var α — verify the impl and stamp the direct
        // call target — or left it free, in which case the binding-
        // level E404 judge above has already reported the ambiguity
        // (the un-annotated `let` shapes are exactly the judged ones;
        // reporting again here would double-count the same defect).
        let proto_discharged: Vec<_> = self
            .pending_protocol_static_calls
            .drain(proto_static_mark..)
            .collect();
        for (call_span, proto_name, method_name, alpha) in proto_discharged {
            let resolved = self.normalize_type(&self.unifier.apply(&Type::Var(alpha)));
            if crate::ctor_trace_enabled() {
                eprintln!(
                    "[ctor-trace] proto-static discharge {}.{} resolved={} span={:?}",
                    proto_name, method_name, resolved, call_span
                );
            }
            if !resolved.free_vars().is_empty() {
                continue;
            }
            let impl_head: Option<Text> = match &resolved {
                Type::Named { path, .. } => {
                    Some(Text::from(path.last_segment_name()))
                }
                Type::Generic { name, .. } => Some(name.clone()),
                // Primitive implementors (`let d: Int = Default.default()`)
                // arrive as dedicated Type variants, not Named — measured
                // on the first landing: `resolved=Int` fell through this
                // match, no stamp was written, and the runtime cascade
                // executed the protocol's bodyless requirement stub.
                other => other.primitive_name().map(Text::from),
            };
            let Some(head) = impl_head else { continue };
            let proto_path = verum_ast::ty::Path::single(verum_ast::Ident::new(
                proto_name.as_str(),
                call_span,
            ));
            let has_impl = matches!(
                self.protocol_checker.read().find_impl(&resolved, &proto_path),
                Maybe::Some(_)
            );
            if crate::ctor_trace_enabled() {
                eprintln!(
                    "[ctor-trace] proto-static impl-check {} : {} -> has_impl={} stamp={}.{}",
                    head, proto_name, has_impl, head, method_name
                );
            }
            if has_impl {
                self.resolved_call_targets.insert(
                    call_span,
                    verum_ast::expr::ResolvedCallTarget::StaticCall {
                        source_method: None,
                        qualified_name: Text::from(format!("{}.{}", head, method_name)),
                        // The syntactic receiver is the PROTOCOL name —
                        // a type-level prefix, not a runtime value.
                        type_prefix_receiver: true,
                        resolver_pinned: true,
                    },
                );
            } else {
                let e = TypeError::ProtocolNotImplemented {
                    ty: head,
                    protocol: proto_name,
                    method: method_name,
                    span: call_span,
                };
                self.push_diagnostic_for(e);
            }
        }

        // PARAMETERIZED-PROTOCOL OVERLOAD discharge (T0585 ERROR-14):
        // by now the body has bound (or failed to bind) each deferred
        // overload's return var.  Resolved → the unique candidate whose
        // return matches gets its codegen key stamped; zero matches is a
        // real type error; several matches — or a still-free var (the
        // binding judge above already reported that shape) — stay
        // unstamped, and the multi-match case reports its own E404.
        let overload_discharged: Vec<_> = self
            .pending_method_overloads
            .drain(overload_mark..)
            .collect();
        for (call_span, head, method_name, alpha, cands) in overload_discharged {
            let resolved_ret =
                self.normalize_type(&self.unifier.apply(&Type::Var(alpha)));
            if crate::ctor_trace_enabled() {
                eprintln!(
                    "[ctor-trace] overload-discharge {}.{} resolved_ret={} cands={}",
                    head,
                    method_name,
                    resolved_ret,
                    cands.len(),
                );
            }
            if !resolved_ret.free_vars().is_empty() {
                continue;
            }
            let matching: Vec<&(usize, Type, Option<crate::context::InstantiatedScheme>)> = cands
                .iter()
                .filter(|(_, r, _)| {
                    let r_applied = self.unifier.apply(r);
                    self.types_compatible(&resolved_ret, &r_applied)
                        || self.types_compatible(&r_applied, &resolved_ret)
                })
                .collect();
            match matching.len() {
                1 => {
                    let (ord, _, instance) = matching[0];
                    if let Some(instance) = instance {
                        self.type_registry.register_call_target(call_span, instance.ty.clone());
                        self.retain_value_instance_obligations(instance, call_span)?;
                    }
                    let qualified = if *ord == 1 {
                        format!("{}.{}", head, method_name)
                    } else {
                        format!("{}.{}#impl{}", head, method_name, ord)
                    };
                    self.resolved_call_targets.insert(
                        call_span,
                        verum_ast::expr::ResolvedCallTarget::StaticCall {
                            source_method: None,
                            qualified_name: Text::from(qualified),
                            type_prefix_receiver: false,
                            resolver_pinned: true,
                        },
                    );
                }
                0 => {
                    let e = TypeError::OtherWithCodeSpanned {
                        code: Text::from("E400"),
                        msg: Text::from(format!(
                            "no implementation of `{}` on `{}` returns `{}` — the \
                             available protocol implementations return: {}",
                            method_name,
                            head,
                            resolved_ret,
                            cands
                                .iter()
                                .map(|(_, r, _)| format!("`{}`", r))
                                .collect::<Vec<_>>()
                                .join(", "),
                        )),
                        span: call_span,
                    };
                    self.push_diagnostic_for(e);
                }
                _ => {
                    let e = TypeError::OtherWithCodeSpanned {
                        code: Text::from("E404"),
                        msg: Text::from(format!(
                            "Ambiguous method `{}` for `{}`: {} protocol \
                             implementations match the expected return `{}` — \
                             disambiguate with a more specific annotation",
                            method_name,
                            head,
                            matching.len(),
                            resolved_ret,
                        )),
                        span: call_span,
                    };
                    self.push_diagnostic_for(e);
                }
            }
        }

        // QTT enforcement: if any parameter was annotated with a
        // non-Omega quantity (via meta-parameter or explicit
        // `Quantity` annotation in the type system), validate
        // that the function body's usage matches the declared
        // quantity. This is a post-inference pass because the
        // body must be fully type-checked before we can walk it
        // for usage counts.
        //

        // For now, this fires only when the function has explicit
        // `meta` parameters (which carry Quantity::Zero semantics)
        // or when future extensions add `linear`/`affine` keywords.
        // In the common case (all params Omega), the check is a
        // no-op and exits immediately.
        // Quantitative Type Theory (QTT)
        // V2 enforcement. Walks the function's parameters + meta-
        // generics, extracts each binding's declared `Quantity` from
        // its `@quantity(...)` attribute (V1 surface from Task C5),
        // walks the body, and validates observed usage against
        // declared quantities per `qtt_usage::check_usage`.
        //

        // Quantity sources:
        //  • Meta-parameter generics (`@meta` etc.) → `Quantity::Zero`
        //  (erased at runtime by definition).
        //  • Regular parameters → read `@quantity(...)` attribute
        //  via `QuantityAttr::from_attribute`. Default is
        //  `Quantity::Omega` (unrestricted) — every
        //  existing function compiles unchanged.
        //

        // Body coverage: walks BOTH block.stmts AND block.expr so
        // mid-block uses contribute to the count, not just the tail.
        {
            // Register meta generics as Zero-quantity (erased).
            let mut qtt_decls = std::collections::HashMap::new();
            for g in &func.generics {
                if let verum_ast::ty::GenericParamKind::Meta { name, .. } = &g.kind {
                    qtt_decls.insert(name.name.clone(), crate::ty::Quantity::Zero);
                }
            }
            // Register regular params, extracting @quantity(...) when
            // present. Default Omega when absent.
            for p in &func.params {
                if let verum_ast::decl::FunctionParamKind::Regular { pattern, .. } = &p.kind {
                    if let verum_ast::pattern::PatternKind::Ident { name, .. } = &pattern.kind {
                        let quantity = extract_quantity_from_attrs(&p.attributes);
                        qtt_decls.insert(name.name.clone(), quantity);
                    }
                }
            }
            // Run QTT validation only when there's something to check —
            // either a meta-generic (Zero) or an explicit @quantity
            // attribute. Pure-Omega parameter sets are no-ops.
            let needs_check = qtt_decls
                .values()
                .any(|q| !matches!(q, crate::ty::Quantity::Omega));
            if needs_check {
                if let verum_common::Maybe::Some(body) = &func.body {
                    if let verum_ast::decl::FunctionBody::Block(block) = body {
                        // V2: walk statements + tail expression to get
                        // full body usage.
                        let tracked: std::collections::HashSet<verum_common::Text> =
                            qtt_decls.keys().cloned().collect();
                        let mut usage = crate::qtt_usage::UsageMap::new();
                        for stmt in block.stmts.iter() {
                            // Walk every Stmt::Expr node + Let initialiser
                            // for usage of tracked bindings.
                            walk_stmt_for_qtt_usage(&tracked, stmt, &mut usage);
                        }
                        if let verum_common::Maybe::Some(tail) = &block.expr {
                            let tail_usage = crate::qtt_walker::walk_expr(&tracked, tail);
                            usage = usage.merge_sequential(tail_usage);
                        }
                        if let Err(violation) = crate::qtt_usage::check_usage(&qtt_decls, &usage) {
                            // V2: surface violations as warnings so
                            // existing test corpus that hasn't migrated
                            // doesn't break. Future minor bump can
                            // promote to a hard error once all in-tree
                            // code is annotated. The diagnostic is
                            // structurally available; downstream
                            // tooling (LSP / `verum verify` reports)
                            // can already key off the `tracing` event.
                            tracing::warn!(
                                "QTT violation in function '{}': {}",
                                func.name.name.as_str(),
                                violation
                            );
                        }
                    }
                }
            }
        }

        // Resolve value-instance obligations while this declaration's local
        // type scope and rigid binders are still available.
        self.discharge_value_obligations()
    }
}
