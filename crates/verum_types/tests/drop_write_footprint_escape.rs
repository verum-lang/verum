//! Regression tests for T4327: account for writes through a borrowed target
//! when an affine local is destroyed (direct literals, returned affine values,
//! constructors, consuming methods, and post-construction field mutations),
//! while preserving observing-only destructors and independently long-lived
//! stored loans.

use verum_ast::{FileId, ItemKind};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::TypeChecker;

fn check_source(source: &str) -> List<Text> {
    let file = FileId::new(1);
    let ast = FastParser::new()
        .parse_module_str(source, file)
        .expect("valid Verum grammar");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let mod_name = "test.drop_footprint";
    checker.set_current_module_path(mod_name);
    let mut registry = ModuleRegistry::new();
    let path = ModulePath::from_str(mod_name);
    let id = ModuleId::new(1);
    let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), file, source.into());
    info.exports = extract_exports_from_module(&ast, id, &path).expect("exports");
    registry.register(info);
    checker.set_module_registry_direct(registry);
    let mut errors = List::new();
    for item in &ast.items {
        if let ItemKind::Type(decl) = &item.kind {
            if let Err(err) = checker.register_type_declaration(decl) {
                errors.push(Text::from(format!("{err:?}")));
            }
        }
    }
    for item in &ast.items {
        if let ItemKind::Function(decl) = &item.kind {
            if let Err(err) = checker.register_function_signature(decl) {
                errors.push(Text::from(format!("{err:?}")));
            }
        }
    }
    for item in &ast.items {
        if let ItemKind::Impl(_) = &item.kind {
            if let Err(err) = checker.check_item(item) {
                errors.push(Text::from(format!("{err:?}")));
            }
        }
    }
    for item in &ast.items {
        if !matches!(&item.kind, ItemKind::Type(_) | ItemKind::Impl(_)) {
            if let Err(err) = checker.check_item(item) {
                errors.push(Text::from(format!("{err:?}")));
            }
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|err| Text::from(format!("{err:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|err| Text::from(format!("{err:?}"))),
    );
    errors
}

fn has_lifetime_rejection(errors: &List<Text>) -> bool {
    errors.iter().any(|e| {
        e.contains("DanglingReference")
            || e.contains("UnknownRecordOrigin")
            || e.contains("Lifetime")
            || e.contains("dangling")
            || e.contains("Borrow")
    })
}

const PRELUDE: &str = r#"
type Drop is protocol {
    fn drop(&mut self);
};

type Slot is Empty | Full(&Int);

type Cell is {
    slot: Slot,
    count: Int,
};
"#;

#[test]
fn returned_affine_guard_whose_drop_writes_local_loan_into_borrowed_cell_is_rejected() {
    let src = format!(
        r#"{PRELUDE}
type affine Guard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for Guard {{
    fn drop(&mut self) {{
        self.target.slot = Slot.Full(self.input);
    }}
}}

implement Cell {{
    fn issue(&mut self, input: &Int) -> Guard {{
        Guard {{ target: self, input: input }}
    }}
}}

fn leak_via_returned_guard() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 42;
        let _guard = cell.issue(&local);
    }}
    cell
}}
"#
    );
    let errors = check_source(&src);
    assert!(
        has_lifetime_rejection(&errors),
        "returned affine Guard whose Drop stores &local into cell must be rejected: {errors:?}"
    );

    let same_scope_src = format!(
        r#"{PRELUDE}
type affine Guard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for Guard {{
    fn drop(&mut self) {{
        self.target.slot = Slot.Full(self.input);
    }}
}}

implement Cell {{
    fn issue(&mut self, input: &Int) -> Guard {{
        Guard {{ target: self, input: input }}
    }}
}}

fn leak_same_scope() -> Cell {{
    let local = 42;
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    let _guard = cell.issue(&local);
    cell
}}
"#
    );
    let same_scope_errors = check_source(&same_scope_src);
    assert!(
        has_lifetime_rejection(&same_scope_errors),
        "returning cell after same-scope loan-writing Guard must be rejected: {same_scope_errors:?}"
    );
}

#[test]
fn free_function_and_constructor_returning_loan_writing_guard_are_rejected() {
    let free_fn_src = format!(
        r#"{PRELUDE}
type affine Guard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for Guard {{
    fn drop(&mut self) {{
        self.target.slot = Slot.Full(self.input);
    }}
}}

fn make_guard(target: &mut Cell, input: &Int) -> Guard {{
    Guard {{ target: target, input: input }}
}}

fn leak_via_free_fn() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 7;
        let _g = make_guard(&mut cell, &local);
    }}
    cell
}}
"#
    );
    let free_errors = check_source(&free_fn_src);
    assert!(
        has_lifetime_rejection(&free_errors),
        "free fn returning loan-writing Guard must be rejected: {free_errors:?}"
    );

    let ctor_src = format!(
        r#"{PRELUDE}
type affine GuardTuple is (&mut Cell, &Int);

implement Drop for GuardTuple {{
    fn drop(&mut self) {{
        self.0.slot = Slot.Full(self.1);
    }}
}}

fn leak_via_tuple_ctor() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 7;
        let _g = GuardTuple(&mut cell, &local);
    }}
    cell
}}
"#
    );
    let ctor_errors = check_source(&ctor_src);
    assert!(
        has_lifetime_rejection(&ctor_errors),
        "newtype/tuple constructor with loan-writing Drop must be rejected: {ctor_errors:?}"
    );
}

#[test]
fn drop_declared_after_caller_and_call_delegating_drop_are_rejected() {
    let later_drop_src = format!(
        r#"{PRELUDE}
type affine LateGuard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Cell {{
    fn issue(&mut self, input: &Int) -> LateGuard {{
        LateGuard {{ target: self, input: input }}
    }}
}}

fn leak_before_drop_decl() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 9;
        let _g = cell.issue(&local);
    }}
    cell
}}

implement Drop for LateGuard {{
    fn drop(&mut self) {{
        self.target.slot = Slot.Full(self.input);
    }}
}}
"#
    );
    let later_errors = check_source(&later_drop_src);
    assert!(
        has_lifetime_rejection(&later_errors),
        "Drop declared after caller must still reject local escape: {later_errors:?}"
    );

    let delegating_drop_src = format!(
        r#"{PRELUDE}
implement Cell {{
    fn store(&mut self, v: &Int) {{
        self.slot = Slot.Full(v);
    }}
}}

type affine CallGuard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for CallGuard {{
    fn drop(&mut self) {{
        self.target.store(self.input);
    }}
}}

implement Cell {{
    fn issue(&mut self, input: &Int) -> CallGuard {{
        CallGuard {{ target: self, input: input }}
    }}
}}

fn leak_via_drop_method_call() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 11;
        let _g = cell.issue(&local);
    }}
    cell
}}
"#
    );
    let call_errors = check_source(&delegating_drop_src);
    assert!(
        has_lifetime_rejection(&call_errors),
        "Drop calling mutating method on borrowed target must fail closed and reject: {call_errors:?}"
    );
}

#[test]
fn post_construction_field_mutation_on_loan_writing_guard_is_rejected() {
    let mutate_input_src = format!(
        r#"{PRELUDE}
type affine Guard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for Guard {{
    fn drop(&mut self) {{
        self.target.slot = Slot.Full(self.input);
    }}
}}

fn leak_via_field_mutation(outer: &Int) -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 99;
        let mut guard = Guard {{ target: &mut cell, input: outer }};
        guard.input = &local;
    }}
    cell
}}
"#
    );
    let errors = check_source(&mutate_input_src);
    assert!(
        has_lifetime_rejection(&errors),
        "mutating guard.input = &local after construction must reject escape into outer cell: {errors:?}"
    );
}

#[test]
fn observing_only_drop_and_long_lived_loan_drop_remain_accepted() {
    let observing_src = format!(
        r#"{PRELUDE}
type affine ObserverGuard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for ObserverGuard {{
    fn drop(&mut self) {{
        let seen = *self.input;
        self.target.count = seen;
    }}
}}

implement Cell {{
    fn observe(&mut self, input: &Int) -> ObserverGuard {{
        ObserverGuard {{ target: self, input: input }}
    }}
}}

fn ok_observing_direct() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 42;
        let _g = ObserverGuard {{ target: &mut cell, input: &local }};
    }}
    cell
}}

fn ok_observing_returned() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 42;
        let _g = cell.observe(&local);
    }}
    cell
}}
"#
    );
    let obs_errors = check_source(&observing_src);
    assert!(
        obs_errors.is_empty(),
        "observing-only / non-loan-writing Drop must remain accepted: {obs_errors:?}"
    );

    let long_lived_src = format!(
        r#"{PRELUDE}
type affine Guard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for Guard {{
    fn drop(&mut self) {{
        self.target.slot = Slot.Full(self.input);
    }}
}}

implement Cell {{
    fn issue(&mut self, input: &Int) -> Guard {{
        Guard {{ target: self, input: input }}
    }}
}}

fn ok_long_lived_parameter(outer: &Int) -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let _g = cell.issue(outer);
    }}
    cell
}}

fn ok_long_lived_outer_local() -> Int {{
    let outer = 123;
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let _g = cell.issue(&outer);
    }}
    cell.count
}}
"#
    );
    let long_errors = check_source(&long_lived_src);
    assert!(
        long_errors.is_empty(),
        "loan-writing Drop storing an independently long-lived loan must remain accepted: {long_errors:?}"
    );
}

#[test]
fn generic_fold_result_and_empty_containers_do_not_trigger_false_drop_writes_while_wrapped_guard_still_rejects() {
    let generic_ok_src = format!(
        r#"{PRELUDE}
type Maybe<T> is None | Some(T);
type Result<T, E> is Ok(T) | Err(E);

type BoxedIter is protocol {{
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
    fn fold_acc<B, F: fn(B, Self.Item) -> B>(mut self, init: B, f: F) -> Result<B, Int> {{
        let mut acc = init;
        while let Maybe.Some(x) = self.next() {{
            acc = f(acc, x);
        }}
        Result.Ok(acc)
    }}
}};
"#
    );
    let generic_errors = check_source(&generic_ok_src);
    assert!(
        generic_errors.is_empty(),
        "generic fold/Result.Ok must not trigger false E312 unverified payload writes: {generic_errors:?}"
    );

    let wrapped_guard_src = format!(
        r#"{PRELUDE}
type Maybe<T> is None | Some(T);
type affine Guard is {{
    target: &mut Cell,
    input: &Int,
}};

implement Drop for Guard {{
    fn drop(&mut self) {{
        self.target.slot = Slot.Full(self.input);
    }}
}}

fn make_maybe_guard(target: &mut Cell, input: &Int) -> Maybe<Guard> {{
    Maybe.Some(Guard {{ target: target, input: input }})
}}

fn leak_via_wrapped_guard() -> Cell {{
    let mut cell = Cell {{ slot: Slot.Empty, count: 0 }};
    {{
        let local = 55;
        let _g = make_maybe_guard(&mut cell, &local);
    }}
    cell
}}
"#
    );
    let wrapped_errors = check_source(&wrapped_guard_src);
    assert!(
        has_lifetime_rejection(&wrapped_errors),
        "Maybe<Guard> wrapping a loan-writing Guard must still be rejected: {wrapped_errors:?}"
    );
}
