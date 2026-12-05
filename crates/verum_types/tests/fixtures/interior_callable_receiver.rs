use super::{list_with_push, registered_errors};

const MIRROR: &str = "public type Mirror is protocol { fn mirror(&self) -> Self; };";

#[test]
fn a_method_borrows_a_projected_inline_element_from_its_list() {
    let list = list_with_push();
    let common = "mount core.collections.list.List; mount provider.Mirror;
        type Pair<T> is { first: T, second: Int };";
    for (element, projection) in [("(T, Int)", "row.0"), ("Pair<T>", "row.first")] {
        let source = format!("{common}
            fn gather<T: Mirror>(rows: &List<{element}>, mut result: List<T>) -> List<T> {{
                let row = &rows[0]; result.push({projection}.mirror()); result
            }}");
        let errors = registered_errors([("core.collections.list", list.clone()),
            ("provider", MIRROR.into()), ("consumer", source.into())]);
        assert!(errors.is_empty(), "{projection}: {errors:?}");
    }
}

#[test]
fn a_projected_mirror_can_return_a_loan_into_the_source_element() {
    let list = list_with_push();
    let common = "mount core.collections.list.List; mount provider.Mirror;
        type Reading is { n: Int, source: &Int };
        implement Mirror for Reading {
            fn mirror(&self) -> Reading { Reading { n: self.n, source: &self.n } }
        }
        fn gather<T: Mirror>(rows: &List<(T, Int)>, mut result: List<T>) -> List<T> {
            let row = &rows[0]; result.push(row.0.mirror()); result
        }";
    let source = format!("{common}
        fn escape(external: &Int) -> List<Reading> {{
            let rows: List<(Reading, Int)> = [(Reading {{n: 73, source: external}}, 0)];
            gather(&rows, [])
        }}");
    let errors = registered_errors([("core.collections.list", list),
        ("provider", MIRROR.into()), ("consumer", source.into())]);
    assert!(errors.iter().any(|message| message.contains("`rows` does not live long enough")), "{errors:?}");
}
