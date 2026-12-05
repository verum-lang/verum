use super::{list_with_push, registered_errors};

const OBJECTS: &str = "
    mount core.collections.list.List;
    type Mirror is protocol { fn mirror(&self) -> Self; };
    type Cursor<T> is { value: &T };
    implement<T> Cursor<T> {
        fn entry(@noescape &mut self) -> &T { self.value }
    }
    fn gather<T: Mirror>(mut cursor: Cursor<T>, mut rows: List<T>) -> List<T> {
        let item: &T = cursor.entry();
        rows.push(item.mirror());
        rows
    }";

#[test]
fn a_copy_from_an_incoming_cursor_keeps_its_borrowed_element() {
    let source = format!(
        "{OBJECTS}
        type Reading is {{ n: Int, source: &Int }};
        implement Mirror for Reading {{
            fn mirror(&self) -> Reading {{ Reading {{ n: self.n, source: &self.n }} }}
        }}
        fn from_external(external: &Reading) -> List<Reading> {{
            gather(Cursor {{value: external}}, [])
        }}"
    );
    let errors = registered_errors([
        ("core.collections.list", list_with_push()),
        ("consumer", source.into()),
    ]);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_copy_from_a_cursor_cannot_outlive_its_source_element() {
    let source = format!(
        "{OBJECTS}
        type Reading is {{ n: Int, source: &Int }};
        implement Mirror for Reading {{
            fn mirror(&self) -> Reading {{ Reading {{ n: self.n, source: &self.n }} }}
        }}
        fn escape(external: &Int) -> List<Reading> {{
            let row = Reading {{n: 73, source: external}};
            gather(Cursor {{value: &row}}, [])
        }}"
    );
    let errors = registered_errors([
        ("core.collections.list", list_with_push()),
        ("consumer", source.into()),
    ]);
    assert!(
        errors
            .iter()
            .any(|message| message.contains("`row` does not live long enough")),
        "{errors:?}"
    );
}
