//! A forwarding method is checked in its declaring module. Its returned
//! place must still belong to the actual receiver at each client call.
use super::registered_errors;
use verum_common::{List, Text};

const STORAGE: &str = "
    public type Cell is { public pointer: &Int, public value: Int };
    public type Part is { public cell: Cell };
    implement Part { public fn select(&mut self) -> &mut Cell { &mut self.cell } }
    implement Cell { public fn update(&mut self) { self.value = 3; } }";

const SERVICE: &str = "
    mount storage.{Part, Cell};
    public type Service is { public first: Part, public other: Part, public hook: fn() };
    implement Service {
        public fn current(&mut self) -> &mut Cell { self.first.select() }
        public fn alternate(&mut self) -> &mut Cell { self.other.select() }
    }";

fn check(storage: &str, service: &str, consumer: &str) -> List<Text> {
    registered_errors([
        ("storage", storage.into()),
        ("service", service.into()),
        ("consumer", consumer.into()),
    ])
}

fn require_only(errors: &List<Text>, expected: &str) {
    assert!(
        matches!(errors.as_slice(), [message] if message.contains(expected)),
        "expected only {expected:?}, got {errors:?}"
    );
}

#[test]
fn repeated_mounted_getter_in_one_item() {
    let calls = "left.current().update();\n".repeat(16);
    let client = format!(
        "mount service.Service;
        fn keep(mut left: Service) -> Service {{ {calls} left }}"
    );
    let errors = check(STORAGE, SERVICE, &client);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_forwarded_write_is_specific_to_the_receiver_and_selected_method() {
    let providers = format!(
        "{SERVICE}
        public type Replica is {{ public first: Part, public other: Part }};
        implement Replica {{
            public fn current(&mut self) -> &mut Cell {{ self.other.select() }}
            public fn alternate(&mut self) -> &mut Cell {{ self.first.select() }}
        }}"
    );
    for (getter, affected, independent) in [
        ("left.current()", "left.first", "left.other"),
        ("right.current()", "right.other", "right.first"),
        ("left.alternate()", "left.other", "right.other"),
        ("right.alternate()", "right.first", "left.first"),
    ] {
        let probe = |place: &str| {
            let client = format!(
                "mount storage.Cell; mount service.{{Service, Replica}};
                fn preserve(mut left: Service, mut right: Replica, write: fn(&mut Cell)) -> &Int {{
                    left.current().update();
                    right.current().update();
                    left.alternate().update();
                    right.alternate().update();
                    left.current().update();
                    write({getter});
                    {place}.cell.pointer
                }}"
            );
            check(STORAGE, &providers, &client)
        };
        let valid = probe(independent);
        assert!(valid.is_empty(), "{getter}: {valid:?}");
        require_only(
            &probe(affected),
            &format!("references stored in `{affected}.cell.pointer` after a possible write"),
        );
    }
}

#[test]
fn identical_declaration_positions_do_not_reuse_a_different_source_body() {
    let client = "mount storage.Cell; mount service.Service;
        fn keep(mut left: Service, write: fn(&mut Cell)) -> &Int {
            left.current().update();
            write(left.alternate());
            left.other.cell.pointer
        }";
    // first/other have equal lengths. The source file IDs and declaration
    // positions therefore coincide even though the selected place changes.
    for (expression, valid) in [
        ("self.first.select()", true),
        ("self.other.select()", false),
        ("self.first.select()", true),
        ("(self.hook)(); self.first.select()", false),
    ] {
        let service = SERVICE.replace("self.other.select()", expression);
        let errors = check(STORAGE, &service, client);
        if valid {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            require_only(
                &errors,
                "references stored in `left.other.cell.pointer` after a possible write",
            );
        }
    }
}

#[test]
fn generic_forwarders_keep_each_concrete_loan_and_result_type() {
    let storage = "public type Holder<T> is { public given: &T };
        implement<T> Holder<T> {
            public fn entry(@noescape &mut self) -> &T { self.given }
        }";
    let service = "mount storage.Holder;
        public type Cursor<T> is { public inner: Holder<T> };
        implement<T> Cursor<T> {
            public fn read(@noescape &mut self) -> &T { self.inner.entry() }
        }";
    for (result, ty, rejection) in [
        ("a", "Int", None),
        ("b", "Bool", None),
        ("c", "Int", Some("`short` does not live long enough")),
        ("d", "Bool", Some("`local_flag` does not live long enough")),
        ("a", "Bool", Some("expected 'Bool', found 'Int'")),
    ] {
        let client = format!(
            "mount storage.Holder; mount service.Cursor;
            fn relay(number: &Int, flag: &Bool) -> &{ty} {{
                let short = 5;
                let local_flag = true;
                let mut a: Cursor<Int> = Cursor {{ inner: Holder {{ given: number }} }};
                let mut b: Cursor<Bool> = Cursor {{ inner: Holder {{ given: flag }} }};
                let mut c: Cursor<Int> = Cursor {{ inner: Holder {{ given: &short }} }};
                let mut d: Cursor<Bool> = Cursor {{ inner: Holder {{ given: &local_flag }} }};
                let first: &Int = a.read();
                let second: &Bool = b.read();
                let third: &Int = c.read();
                let fourth: &Bool = d.read();
                {result}.read()
            }}"
        );
        let errors = check(storage, service, &client);
        if let Some(expected) = rejection {
            require_only(&errors, expected);
        } else {
            assert!(errors.is_empty(), "{result}: {errors:?}");
        }
    }
}
