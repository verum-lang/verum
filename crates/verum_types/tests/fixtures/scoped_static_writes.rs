use super::module_errors;

const SLOTS: &str = "
    type Holder<T> is { value: T };
    type Operations is ();
    implement Operations {
        fn choose<T>(@noescape slot: &mut Holder<T>, @noescape other: &Holder<T>, second: Bool) -> T {
            if second { other.value } else { slot.value }
        }
        fn store(@noescape slot: &mut Holder<&Int>, @noescape other: &Holder<&Int>) {
            slot.value = other.value;
        }
    }";

#[test]
fn a_scoped_static_operation_keeps_the_old_payload_across_a_second_call() {
    let source = format!(
        "{SLOTS}
        fn twice<T>(slot: &mut Holder<T>, other: &Holder<T>) -> T {{
            let first = Operations.choose(slot, other, false);
            drop(Operations.choose(slot, other, true));
            first
        }}
        fn select_external(left: &Int, right: &Int, second: Bool) -> &Int {{
            let mut slot = Holder {{ value: left }};
            let other = Holder {{ value: right }};
            Operations.choose(&mut slot, &other, second)
        }}"
    );
    let errors = module_errors("scoped_static_slots", &source);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_scoped_static_operation_preserves_short_and_exclusive_inputs() {
    let source = format!(
        "{SLOTS}
        fn leak_first(external: &Int) -> &Int {{
            let short_left = 31;
            let mut slot = Holder {{ value: &short_left }};
            let other = Holder {{ value: external }};
            Operations.choose(&mut slot, &other, false)
        }}
        fn write_short(slot: &mut Holder<&Int>) {{
            let short_right = 42;
            let other = Holder {{ value: &short_right }};
            Operations.store(slot, &other);
        }}
        fn overlap(slot: &mut Holder<&Int>) -> &Int {{
            Operations.choose(slot, slot, true)
        }}"
    );
    let errors = module_errors("scoped_static_conflicts", &source);
    for marker in ["short_left", "short_right", "conflicting borrows"] {
        assert!(
            errors.iter().any(|message| message.contains(marker)),
            "missing {marker}: {errors:?}"
        );
    }
}
