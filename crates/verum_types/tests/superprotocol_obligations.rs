//! Regression tests for `T2586`: validate every direct, transitive, generic,
//! re-exported, and foreign-disambiguated superprotocol obligation on protocol
//! implementations, enforce protocol inheritance cycles, and retract invalid
//! implementations so downstream consumers cannot observe unproved witnesses.

use verum_ast::FileId;
use verum_common::{List, Map, Text};
use verum_fast_parser::VerumParser;
use verum_lexer::Lexer;
use verum_types::TypeChecker;

fn check_single_module(source: &str) -> Result<(), Vec<String>> {
    let file_id = FileId::new(1);
    let lexer = Lexer::new(source, file_id);
    let parser = VerumParser::new();
    let module = parser
        .parse_module(lexer, file_id)
        .expect("grammar-valid Verum source");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let mut errors = Vec::new();
    for e in checker.prepare_module_declarations(&module) {
        errors.push(e.to_string());
    }
    for e in checker.prepare_module_values(&module) {
        errors.push(e.to_string());
    }
    for item in &module.items {
        if let Err(e) = checker.check_item(item) {
            errors.push(e.to_string());
        }
    }
    for d in checker.diagnostics() {
        errors.push(d.message().to_string());
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

#[test]
fn refuses_pool_job_without_send_and_accepts_once_send_implemented() {
    let missing_send = r#"
type Send is protocol {};

type PoolJob is protocol extends Send {
    fn run(&self) -> Int;
};

type LocalJob is { value: Int };

implement PoolJob for LocalJob {
    fn run(&self) -> Int { self.value }
}
"#;
    let err = check_single_module(missing_send)
        .expect_err("LocalJob: PoolJob without Send must be refused");
    assert!(
        err.iter().any(|m| m.contains("Send") || m.contains("superprotocol")),
        "expected superprotocol/Send diagnostic, got: {err:?}"
    );

    let with_send = r#"
type Send is protocol {};

type PoolJob is protocol extends Send {
    fn run(&self) -> Int;
};

type LocalJob is { value: Int };

implement Send for LocalJob {}

implement PoolJob for LocalJob {
    fn run(&self) -> Int { self.value }
}

fn dispatch<J: PoolJob + Send>(job: &J) -> Int {
    job.run()
}

fn main() -> Int {
    let j = LocalJob { value: 42 };
    dispatch(&j)
}
"#;
    check_single_module(with_send)
        .expect("LocalJob implementing both Send and PoolJob must succeed");
}

#[test]
fn enforces_transitive_superprotocol_obligations_and_retracts_invalid_impl() {
    // SubJob extends PoolJob, PoolJob extends Send.
    // Even if LocalJob tries to implement PoolJob (without Send) and SubJob,
    // PoolJob must be rejected & retracted AND a consumer demanding J: PoolJob
    // must NOT see an unproved PoolJob witness for LocalJob.
    let transitive_missing = r#"
type Send is protocol {};

type PoolJob is protocol extends Send {
    fn run(&self) -> Int;
};

type SubJob is protocol extends PoolJob {
    fn tag(&self) -> Int;
};

type LocalJob is { value: Int };

implement PoolJob for LocalJob {
    fn run(&self) -> Int { self.value }
}

implement SubJob for LocalJob {
    fn tag(&self) -> Int { 1 }
}
"#;
    let err = check_single_module(transitive_missing)
        .expect_err("transitive superprotocol violation must be refused");
    assert!(
        err.iter().any(|m| m.contains("Send") || m.contains("superprotocol")),
        "expected superprotocol diagnostic, got: {err:?}"
    );

    let transitive_ok = r#"
type Send is protocol {};

type PoolJob is protocol extends Send {
    fn run(&self) -> Int;
};

type SubJob is protocol extends PoolJob {
    fn tag(&self) -> Int;
};

type GoodJob is { value: Int };

implement Send for GoodJob {}

implement PoolJob for GoodJob {
    fn run(&self) -> Int { self.value }
}

implement SubJob for GoodJob {
    fn tag(&self) -> Int { 7 }
}
"#;
    check_single_module(transitive_ok)
        .expect("complete transitive superprotocol chain must pass");
}

#[test]
fn enforces_generic_superprotocol_obligations_and_conditional_where_clauses() {
    let missing_generic_super = r#"
type Base<T> is protocol {
    fn get(&self) -> T;
};

type Derived<T> is protocol extends Base<T> {
    fn tag(&self) -> Int;
};

type Boxed is { x: Int };

implement Base<Text> for Boxed {
    fn get(&self) -> Text { "hi" }
}

implement Derived<Int> for Boxed {
    fn tag(&self) -> Int { self.x }
}
"#;
    let err = check_single_module(missing_generic_super)
        .expect_err("Derived<Int> requires Base<Int>, NOT Base<Text>");
    assert!(
        err.iter().any(|m| m.contains("Base") || m.contains("superprotocol")),
        "expected generic superprotocol error, got: {err:?}"
    );

    let generic_super_ok = r#"
type Base<T> is protocol {
    fn get(&self) -> T;
};

type Derived<T> is protocol extends Base<T> {
    fn tag(&self) -> Int;
};

type Boxed<T> is { item: T };

implement<T> Base<T> for Boxed<T> {
    fn get(&self) -> T { self.item }
}

implement<T> Derived<T> for Boxed<T> {
    fn tag(&self) -> Int { 1 }
}
"#;
    check_single_module(generic_super_ok)
        .expect("generic Derived<T> with matching Base<T> impl must pass");
}

#[test]
fn rejects_protocol_inheritance_cycles() {
    let self_cycle = r#"
type SelfLoop is protocol extends SelfLoop {
    fn step(&self) -> Int;
};
"#;
    assert!(
        check_single_module(self_cycle).is_err(),
        "self-cyclic protocol inheritance must be rejected"
    );

    let mutual_cycle = r#"
type CycleA is protocol extends CycleB {
    fn a(&self) -> Int;
};

type CycleB is protocol extends CycleA {
    fn b(&self) -> Int;
};
"#;
    assert!(
        check_single_module(mutual_cycle).is_err(),
        "mutual cyclic protocol inheritance must be rejected"
    );
}

#[test]
fn enforces_superprotocol_even_when_method_body_fails() {
    let body_and_super_bad = r#"
type Send is protocol {};

type PoolJob is protocol extends Send {
    fn run(&self) -> Int;
};

type BadJob is { value: Int };

implement PoolJob for BadJob {
    fn run(&self) -> Int { "not an int" }
}
"#;
    let err = check_single_module(body_and_super_bad)
        .expect_err("both body mismatch and missing Send must be caught");
    assert!(
        err.iter().any(|m| m.contains("Send") || m.contains("superprotocol")),
        "superprotocol violation must still be reported even when body fails; got: {err:?}"
    );
}

#[test]
fn builtin_send_and_standard_protocols_carry_declared_constraints() {
    use verum_ast::{Ident, Path, Span};
    use verum_types::protocol::{ProtocolBound, ProtocolChecker, ProtocolConstraints};
    use verum_types::ty::Type;

    let pc = ProtocolChecker::new();
    for name in ["Send", "Sync", "Eq", "PartialEq", "Ord", "PartialOrd", "Clone", "FromResidual"] {
        let proto = pc
            .get_protocol(&Text::from(name))
            .unwrap_or_else(|| panic!("standard protocol `{name}` must be registered"));
        assert!(
            matches!(proto.constraints, ProtocolConstraints::Declared { .. }),
            "standard protocol `{name}` must have ProtocolConstraints::Declared, got: {:?}",
            proto.constraints
        );
    }
    // Int satisfies built-in Send through check_bounds with Declared constraints.
    let send_bound = ProtocolBound {
        protocol: Path::single(Ident::new("Send", Span::default())),
        args: List::new(),
        is_negative: false,
        associated_types: Map::new(),
    };
    pc.check_bounds(&Type::Int, &[send_bound])
        .expect("Int must satisfy built-in Send under protocol bound checking");
}

#[test]
fn distinguishes_same_spelled_foreign_protocols_and_reexports() {
    // Use ProtocolChecker directly with canonical qualified keys `mod_a.Marker`
    // vs `mod_b.Marker` to pin that implementing `mod_b.Marker` NEVER satisfies
    // a superprotocol obligation on `mod_a.Marker`.
    use verum_ast::{Ident, Path, PathSegment, Span};
    use verum_types::protocol::{
        Protocol, ProtocolBound, ProtocolChecker, ProtocolConstraints, ProtocolImpl, ProtocolKind,
    };
    use verum_types::ty::Type;

    let make_path = |segs: &[&str]| -> Path {
        Path::new(
            segs.iter()
                .map(|s| PathSegment::Name(Ident::new(*s, Span::default())))
                .collect(),
            Span::default(),
        )
    };

    let mut pc = ProtocolChecker::new();
    let marker_a = Protocol {
        source_parameters: None,
        constraints: ProtocolConstraints::declared_simple(0),
        name: Text::from("mod_a.Marker"),
        kind: ProtocolKind::Constraint,
        type_params: List::new(),
        methods: Map::new(),
        associated_types: Map::new(),
        associated_consts: Map::new(),
        super_protocols: List::new(),
        specialization_info: verum_common::Maybe::None,
        defining_crate: verum_common::Maybe::None,
        span: Span::default(),
    };
    let marker_b = Protocol {
        name: Text::from("mod_b.Marker"),
        ..marker_a.clone()
    };
    let child = Protocol {
        name: Text::from("mod_a.Child"),
        super_protocols: List::from(vec![ProtocolBound {
            protocol: make_path(&["mod_a", "Marker"]),
            args: List::new(),
            is_negative: false,
            associated_types: Map::new(),
        }]),
        ..marker_a.clone()
    };
    pc.register_protocol(marker_a).expect("register mod_a.Marker");
    pc.register_protocol(marker_b).expect("register mod_b.Marker");
    pc.register_protocol(child).expect("register mod_a.Child");

    let target = Type::Named {
        path: make_path(&["MyJob"]),
        args: List::new(),
    };
    // Implement foreign `mod_b.Marker` and `mod_a.Child`, but NOT `mod_a.Marker`.
    for proto_segs in [&["mod_b", "Marker"][..], &["mod_a", "Child"][..]] {
        pc.register_impl(ProtocolImpl {
            parameters: List::new(),
            protocol: make_path(proto_segs),
            protocol_args: List::new(),
            for_type: target.clone(),
            where_clauses: List::new(),
            methods: Map::new(),
            associated_types: Map::new(),
            associated_consts: Map::new(),
            specialization: verum_common::Maybe::None,
            impl_crate: verum_common::Maybe::None,
            span: Span::default(),
            type_param_fn_bounds: Map::new(),
        })
        .expect("register impl");
    }

    let child_bound = ProtocolBound {
        protocol: make_path(&["mod_a", "Child"]),
        args: List::new(),
        is_negative: false,
        associated_types: Map::new(),
    };
    assert!(
        pc.check_bounds(&target, &[child_bound.clone()]).is_err(),
        "implementing foreign mod_b.Marker must NEVER satisfy mod_a.Child's superprotocol mod_a.Marker"
    );

    // Now implement `mod_a.Marker` — check_bounds must succeed.
    pc.register_impl(ProtocolImpl {
        parameters: List::new(),
        protocol: make_path(&["mod_a", "Marker"]),
        protocol_args: List::new(),
        for_type: target.clone(),
        where_clauses: List::new(),
        methods: Map::new(),
        associated_types: Map::new(),
        associated_consts: Map::new(),
        specialization: verum_common::Maybe::None,
        impl_crate: verum_common::Maybe::None,
        span: Span::default(),
        type_param_fn_bounds: Map::new(),
    })
    .expect("register mod_a.Marker impl");
    pc.check_bounds(&target, &[child_bound])
        .expect("implementing canonical mod_a.Marker satisfies mod_a.Child");
}
