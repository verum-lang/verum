//! T4579: Preserve the origin of a borrowed mapper result collected from an
//! indexed owner, across both indexed comprehensions and genuine `List.push`,
//! and across both inline closures and selected named callbacks (source and
//! mounted modules).
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::TypeChecker;

const LIST_DEF: &str = r#"
    module core.collections.list;
    public type List<T> is { ptr: &unsafe T, len: Int, cap: Int };
    implement<T> List<T> {
        public fn new() -> List<T> { panic("stub") }
        public fn with_capacity(cap: Int) -> List<T> { panic("stub") }
        public fn len(&self) -> Int { self.len }
        public fn as_slice(&self) -> &[T] { &self[..] }
        public fn push(&mut self, value: T) { panic("stub") }
    }
"#;

const MESH_PROVIDER: &str = r#"
    module mesh.distributed;
    mount core.collections.list.List;

    public type ActorState is {
        public value: Int,
        public external: &Int,
    };

    public type ActorHandle<A> is {
        public rank: Int,
        public state: A,
    };

    public type ActorMesh<A> is {
        public tag: Int,
        public handles: List<ActorHandle<A>>,
    };

    implement<A> ActorMesh<A> {
        public fn map_comprehension<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            [f(&self.handles[i].state) for i in 0..self.handles.len()]
        }

        public fn map_slice_comprehension<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            let handles: &[ActorHandle<A>] = self.handles.as_slice();
            [f(&handles[i].state) for i in 0..handles.len()]
        }

        public fn map_push<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            let mut out: List<R> = List.new();
            for i in 0..self.handles.len() {
                out.push(f(&self.handles[i].state));
            }
            out
        }

        public fn map_slice_push<R, F: fn(&A) -> R>(&self, f: F) -> List<R> {
            let handles: &[ActorHandle<A>] = self.handles.as_slice();
            let mut out: List<R> = List.with_capacity(handles.len());
            for i in 0..handles.len() {
                out.push(f(&handles[i].state));
            }
            out
        }

        // Negative control: injects `&self.tag` directly outside the callback.
        public fn map_leaking_self<F: fn(&A) -> &Int>(&self, f: F) -> List<&Int> {
            let mut out: List<&Int> = List.new();
            out.push(&self.tag);
            for i in 0..self.handles.len() {
                out.push(f(&self.handles[i].state));
            }
            out
        }
    }

    public fn borrow_value(s: &ActorState) -> &Int { &s.value }
    public fn read_external(s: &ActorState) -> &Int { s.external }
"#;

fn check_with_modules(client_source: &str, providers: &[(&str, &str)]) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    for (idx, &(path_str, src)) in providers.iter().enumerate() {
        let file_id = FileId::new((idx + 1) as u32);
        let ast = FastParser::new()
            .parse_module_str(src, file_id)
            .unwrap_or_else(|e| panic!("parse provider `{path_str}`: {e:?}"));
        let id = ModuleId::new((idx + 1) as u32);
        let path = ModulePath::from_str(path_str);
        let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), file_id, src.into());
        info.exports = extract_exports_from_module(&ast, id, &path).unwrap();
        registry.register(info);
    }

    let client_ast = FastParser::new()
        .parse_module_str(client_source, FileId::new(100))
        .unwrap_or_else(|e| panic!("parse client: {e:?}"));

    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_module_registry_direct(registry);
    checker.set_current_cog("mesh_client");
    checker.set_current_module_path("mesh_client");

    let mut errors: List<Text> = checker
        .prepare_module_declarations(&client_ast)
        .into_iter()
        .map(|e| Text::from(format!("{e:?}")))
        .collect();
    for item in &client_ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(Text::from(format!("{error:?}")));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| Text::from(d.message())),
    );
    errors
}

fn check_client(body: &str) -> List<Text> {
    check_client_with_provider(body, MESH_PROVIDER)
}

fn check_client_with_provider(body: &str, provider: &str) -> List<Text> {
    let source = format!(
        r#"
        module mesh_client;
        mount core.collections.list.List;
        mount mesh.distributed.{{ActorState, ActorHandle, ActorMesh, borrow_value, read_external}};
        {body}
    "#
    );
    check_with_modules(
        &source,
        &[
            ("core.collections.list", LIST_DEF),
            ("mesh.distributed", provider),
        ],
    )
}

fn is_lifetime_rejection(errors: &List<Text>) -> bool {
    errors.iter().any(|e| {
        e.contains("DanglingReference")
            || e.contains("does not live long enough")
            || e.contains("E312")
            || e.contains("UnverifiedPayloadLoan")
    })
}

const COLLECTORS: [&str; 4] = [
    "map_comprehension",
    "map_slice_comprehension",
    "map_push",
    "map_slice_push",
];

#[test]
fn rejects_escaping_interior_field_reference_across_comprehension_and_push() {
    for collector in COLLECTORS {
        // Inline closure returning interior field reference `&s.value`, returned via `refs[0]`
        let escape_bound = check_client(&format!(
            r#"
            fn escape(ext: &Int) -> &Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs = mesh.{collector}(|s| &s.value);
                refs[0]
            }}
        "#
        ));
        assert!(
            is_lifetime_rejection(&escape_bound),
            "{collector} (closure, refs[0]) must reject dangling escape; got: {escape_bound:#?}"
        );

        // Named callback returning interior field reference `&s.value`
        let escape_named = check_client(&format!(
            r#"
            fn escape(ext: &Int) -> &Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs = mesh.{collector}(borrow_value);
                refs[0]
            }}
        "#
        ));
        assert!(
            is_lifetime_rejection(&escape_named),
            "{collector} (named borrow_value) must reject dangling escape; got: {escape_named:#?}"
        );

        // Opaque callback parameter `f: fn(&ActorState) -> &Int`
        let escape_opaque = check_client(&format!(
            r#"
            fn escape(ext: &Int, f: fn(&ActorState) -> &Int) -> &Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs = mesh.{collector}(f);
                refs[0]
            }}
        "#
        ));
        assert!(
            is_lifetime_rejection(&escape_opaque),
            "{collector} (opaque callback) must reject dangling escape; got: {escape_opaque:#?}"
        );

        // Direct un-bound index `mesh.collector(|s| &s.value)[0]`
        let escape_rvalue = check_client(&format!(
            r#"
            fn escape(ext: &Int) -> &Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                mesh.{collector}(|s| &s.value)[0]
            }}
        "#
        ));
        assert!(
            is_lifetime_rejection(&escape_rvalue),
            "{collector} (rvalue index) must reject dangling escape; got: {escape_rvalue:#?}"
        );

        // Bound to local reference variable `let r = refs[0]; r`
        let escape_alias = check_client(&format!(
            r#"
            fn escape(ext: &Int) -> &Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs = mesh.{collector}(|s| &s.value);
                let r = refs[0];
                r
            }}
        "#
        ));
        assert!(
            is_lifetime_rejection(&escape_alias),
            "{collector} (alias `let r = refs[0]; r`) must reject dangling escape; got: {escape_alias:#?}"
        );
    }
}

#[test]
fn accepts_live_reads_while_owner_lives_across_comprehension_and_push() {
    for collector in COLLECTORS {
        let errs = check_client(&format!(
            r#"
            fn read_live(ext: &Int, opaque: fn(&ActorState) -> &Int) -> Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs1 = mesh.{collector}(|s| &s.value);
                let refs2 = mesh.{collector}(borrow_value);
                let refs3 = mesh.{collector}(opaque);
                *refs1[0] + *refs2[0] + *refs3[0]
            }}
        "#
        ));
        assert!(
            errs.is_empty(),
            "{collector} live read must succeed; got: {errs:#?}"
        );
    }
}

#[test]
fn accepts_stored_longer_lived_external_references_and_rejects_local_stored_ones() {
    for collector in COLLECTORS {
        // Inline closure forwarding `s.external` -> points to outer `ext`, NOT `mesh`
        let ok_closure = check_client(&format!(
            r#"
            fn keep_external(ext: &Int) -> &Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs = mesh.{collector}(|s| s.external);
                refs[0]
            }}
        "#
        ));
        assert!(
            ok_closure.is_empty(),
            "{collector} (closure `|s| s.external`) must accept external ref; got: {ok_closure:#?}"
        );

        // Selected named callback `read_external` -> points to outer `ext`, NOT `mesh`
        let ok_named = check_client(&format!(
            r#"
            fn keep_external_named(ext: &Int) -> &Int {{
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs = mesh.{collector}(read_external);
                refs[0]
            }}
        "#
        ));
        assert!(
            ok_named.is_empty(),
            "{collector} (named `read_external`) must accept external ref; got: {ok_named:#?}"
        );

        // Local external referent stored inside `mesh` MUST STILL BE REJECTED!
        let reject_local_payload = check_client(&format!(
            r#"
            fn escape_local_external() -> &Int {{
                let local = 42;
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: &local }} }}],
                }};
                let refs = mesh.{collector}(|s| s.external);
                refs[0]
            }}
        "#
        ));
        assert!(
            is_lifetime_rejection(&reject_local_payload),
            "{collector} (local stored ref) must still reject; got: {reject_local_payload:#?}"
        );

        // Closure capturing a local reference alongside `s.external` MUST BE REJECTED!
        let reject_captured_local = check_client(&format!(
            r#"
            fn escape_captured(ext: &Int, flag: Bool) -> &Int {{
                let extra = 9;
                let mesh = ActorMesh {{
                    tag: 1,
                    handles: [ActorHandle {{ rank: 0, state: ActorState {{ value: 7, external: ext }} }}],
                }};
                let refs = mesh.{collector}(|s| if flag {{ s.external }} else {{ &extra }});
                refs[0]
            }}
        "#
        ));
        assert!(
            is_lifetime_rejection(&reject_captured_local),
            "{collector} (captured local) must still reject; got: {reject_captured_local:#?}"
        );
    }
}

const RETURN_STORED: &str = r#"
    fn keep_external(ext: &Int) -> &Int {
        let mesh = ActorMesh {
            tag: 1,
            handles: [ActorHandle { rank: 0, state: ActorState { value: 7, external: ext } }],
        };
        let refs = mesh.map_comprehension(read_external);
        refs[0]
    }
"#;

#[test]
fn mapper_evidence_checks_only_the_selected_member() {
    let provider = MESH_PROVIDER.replace(
        "implement<A> ActorMesh<A> {",
        "implement<A> ActorMesh<A> { public fn unrelated(&self) -> Int { false }",
    );
    // Full module checking must still diagnose the unselected sibling.
    let errors = check_with_modules(&provider, &[("core.collections.list", LIST_DEF)]);
    assert!(errors.iter().any(|e| e.contains("Int") && e.contains("Bool")), "{errors:#?}");

    let errors = check_client_with_provider(RETURN_STORED, &provider);
    assert!(errors.is_empty(), "selected generic mapper: {errors:#?}");
    let escape = RETURN_STORED.replace("read_external", "borrow_value");
    let errors = check_client_with_provider(&escape, &provider);
    assert!(is_lifetime_rejection(&errors), "{errors:#?}");
}

#[test]
fn recursive_mapper_cannot_supply_its_own_loan_evidence() {
    let provider = MESH_PROVIDER.replace(
        "out.push(&self.tag);",
        "if self.tag == 0 { return self.map_leaking_self(f); } out.push(&self.tag);",
    );
    assert_ne!(provider, MESH_PROVIDER);
    let escape = RETURN_STORED.replace("map_comprehension", "map_leaking_self");
    let live = escape.replace("-> &Int", "-> Int").replace("refs[0]", "*refs[0]");
    let errors = check_client_with_provider(&live, &provider);
    assert!(errors.is_empty(), "a live read must still type-check: {errors:#?}");
    let errors = check_client_with_provider(&escape, &provider);
    assert!(is_lifetime_rejection(&errors), "{errors:#?}");
}

#[test]
fn negative_control_method_leaking_self_directly_still_rejects_even_with_external_callback() {
    let errs = check_client(
        r#"
        fn escape_leaking(ext: &Int) -> &Int {
            let mesh = ActorMesh {
                tag: 1,
                handles: [ActorHandle { rank: 0, state: ActorState { value: 7, external: ext } }],
            };
            let refs = mesh.map_leaking_self(|s| s.external);
            refs[0]
        }
    "#,
    );
    assert!(
        is_lifetime_rejection(&errs),
        "method pushing `&self.tag` must never be treated as payload-only; got: {errs:#?}"
    );
}

#[test]
fn non_escaping_slice_and_deref_guard_indexing_do_not_trigger_false_e312_or_e310() {
    let source = r#"
        module index_regression;
        mount core.collections.list.List;

        public type Guard<T> is { inner: &mut T };
        public type Deref is protocol {
            type Target;
            fn deref(&self) -> &Self.Target;
        };
        implement<T> Deref for Guard<T> {
            type Target = T;
            fn deref(&self) -> &T { self.inner }
        }

        public type Ordering is Less | Equal | Greater;
        public type Ord is protocol {
            fn cmp(&self, other: &Self) -> Ordering;
        };

        public type WorkProto is protocol {
            fn poll(&mut self) -> Int;
        };

        public type Work<M> is
            | Empty
            | DynWork(M, &dyn WorkProto);

        public type Node<M> is {
            children: Int,
            work: Work<M>,
        };

        public type Graph<M> is {
            nodes: List<Node<M>>,
        };

        implement<M> Graph<M> {
            public fn add(&mut self, parent: Int, work: Work<M>) -> Int {
                let id = self.nodes.len();
                let node = Node { children: 0, work: work };
                let _ = node;
                if parent >= 0 {
                    self.nodes[parent].children = self.nodes[parent].children + 1;
                }
                id
            }
        }

        public type Matrix<T> is { data: List<T> };
        public type Factor<T> is { lu: Matrix<T> };

        public fn factor_of<T>(a: &Matrix<T>) -> Factor<T> {
            let copied: List<T> = [a.data[i] for i in 0..a.data.len()];
            Factor { lu: Matrix { data: copied } }
        }

        public fn reuse_factor_entries<T>(a: &Matrix<T>) -> List<T> {
            let values: List<T> = [a.data[i] for i in 0..a.data.len()];
            let shifted = Matrix { data: values };
            let factor = factor_of(&shifted);
            let coefficients: List<T> = [factor.lu.data[i] for i in 0..factor.lu.data.len()];
            coefficients
        }

        public fn compare_after_write<T: Ord>(values: &mut [T], i: Int, j: Int) -> Bool {
            let _ = values;
            values[i].cmp(&values[j]) is Ordering.Less
        }

        public fn read_slice_twice<T>(coeffs: &[T], n: Int) -> Int {
            let _ = coeffs[n - 1];
            let mut acc = 0;
            let mut i = n - 1;
            while i > 0 {
                i -= 1;
                let _ = coeffs[i];
                acc += 1;
            }
            acc
        }

        public type Item is { id: Int };
        implement Item {
            public fn clone(&self) -> Item { Item { id: self.id } }
        }

        public fn clone_out_of_guard(guard_source: &mut List<Item>, idx: Int) -> Item {
            let guard = Guard { inner: guard_source };
            let slice: &[Item] = guard.inner.as_slice();
            slice[idx].clone()
        }

        public type SpanProc is protocol {
            fn on_end(&self);
        };
        public type SpanItem is {
            id: Int,
            proc: &dyn SpanProc,
        };
        implement SpanItem {
            public fn clone(&self) -> SpanItem { SpanItem { id: self.id, proc: self.proc } }
        }
        public type Tracer is { id: Int };
        implement Tracer {
            public fn make_span(&self, s: SpanItem) -> SpanItem { s }
        }

        public fn push_and_clone_span(tracer: &Tracer, open: &mut List<SpanItem>, seed: SpanItem) -> SpanItem {
            open.push(tracer.make_span(seed));
            open[open.len() - 1].clone()
        }
    "#;
    let errs = check_with_modules(source, &[("core.collections.list", LIST_DEF)]);
    assert!(
        errs.is_empty(),
        "valid slice, List-field, dyn-record, and generic matrix indexing must not trigger E310/E312; got: {errs:#?}"
    );
}
