//! Regression tests for `ProtocolChecker` per-instance bounded optimistic-impl cache (T0752).
//!
//! Previously `IMPL_OPTIMISTIC_CACHE` lived in a `thread_local!` map keyed by
//! monotonically allocated `checker_id`s and was never freed on `Drop`, leaking
//! full `Type` and `Path` trees forever on long-lived LSP / `vtest` worker
//! threads. Moving the cache onto `ProtocolChecker` guarantees:
//! 1. O(1) reclamation on drop (including across OS threads).
//! 2. Strict cross-checker isolation (`clone_fresh_identity` / fresh checkers).
//! 3. Hard capacity bound within a single long-lived checker.

use verum_ast::{Ident, Path, Span};
use verum_common::{List, Map, Maybe, Text};
use verum_types::protocol::{Protocol, ProtocolChecker, ProtocolImpl, ProtocolKind};
use verum_types::ty::Type;

fn named_type(name: &str) -> Type {
    Type::Named {
        path: Path::single(Ident::new(name, Span::default())),
        args: List::new(),
    }
}

fn proto_path(name: &str) -> Path {
    Path::single(Ident::new(name, Span::default()))
}

fn register_simple_protocol(checker: &mut ProtocolChecker, name: &str) {
    let proto = Protocol {
        source_parameters: None,
        constraints: Default::default(),
        name: Text::from(name),
        kind: ProtocolKind::Constraint,
        type_params: List::new(),
        methods: Map::new(),
        associated_types: Map::new(),
        associated_consts: Map::new(),
        super_protocols: List::new(),
        specialization_info: Maybe::None,
        defining_crate: Maybe::None,
        span: Span::default(),
    };
    let _ = checker.register_protocol(proto);
}

#[test]
fn per_instance_optimistic_cache_reclaims_on_drop_and_isolates_checkers() {
    let proto = proto_path("Displayable");

    // Checker A registers `Foo: Displayable` and caches a positive result.
    let mut checker_a = ProtocolChecker::new_empty();
    register_simple_protocol(&mut checker_a, "Displayable");
    let foo = named_type("Foo");
    let impl_a = ProtocolImpl {
        parameters: List::new(),
        type_param_fn_bounds: Map::new(),
        for_type: foo.clone(),
        protocol: proto.clone(),
        protocol_args: List::new(),
        where_clauses: List::new(),
        methods: Map::new(),
        associated_types: Map::new(),
        associated_consts: Map::new(),
        specialization: Maybe::None,
        impl_crate: Maybe::None,
        span: Span::default(),
    };
    checker_a.register_impl(impl_a).expect("register Foo impl");
    assert!(checker_a.implements_optimistic(&foo, &proto));
    assert_eq!(checker_a.optimistic_cache_len(), 1);

    // Cloned checker with fresh identity starts with an empty cache, and a
    // sibling checker without the impl must NEVER observe checker A's cached true.
    let forked = checker_a.clone_fresh_identity();
    assert_eq!(forked.optimistic_cache_len(), 0);
    assert!(forked.implements_optimistic(&foo, &proto));

    let mut checker_b = ProtocolChecker::new_empty();
    register_simple_protocol(&mut checker_b, "Displayable");
    assert!(
        !checker_b.implements_optimistic(&foo, &proto),
        "checker B without Foo impl must not read stale positive cache from checker A"
    );

    // 500 consecutive create/query/drop cycles on one thread leave every new
    // checker starting at 0 entries (no residual TLS accumulation).
    for i in 0..500 {
        let mut transient = ProtocolChecker::new_empty();
        register_simple_protocol(&mut transient, "Displayable");
        assert_eq!(transient.optimistic_cache_len(), 0);
        let ty = named_type(&format!("EphemeralType{i}"));
        assert!(!transient.implements_optimistic(&ty, &proto));
        assert_eq!(transient.optimistic_cache_len(), 1);
    }

    // Mutating impls invalidates the per-instance cache cleanly.
    checker_a.invalidate_impl_cache();
    assert_eq!(checker_a.optimistic_cache_len(), 0);
}

#[test]
fn single_checker_optimistic_cache_respects_hard_capacity_cap() {
    let mut checker = ProtocolChecker::new_empty();
    register_simple_protocol(&mut checker, "Marker");
    let proto = proto_path("Marker");

    // Query > 8,192 distinct types on one checker -> cache caps & clears instead of growing unboundedly.
    for i in 0..9_000 {
        let ty = named_type(&format!("Type_{i}"));
        assert!(!checker.implements_optimistic(&ty, &proto));
    }
    assert!(
        checker.optimistic_cache_len() <= 8_192,
        "optimistic cache must stay bounded at <= 8192 keys, got {}",
        checker.optimistic_cache_len()
    );
}
