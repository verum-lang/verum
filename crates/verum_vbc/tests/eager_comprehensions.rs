#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn collectors_share_scoped_filters_bindings_and_borrowed_rows() {
    let image = source::module_with_units(
        "mod.vr",
        r#"
        type Measured is { value:Int };
        fn observe_collectors() -> Int {
            let rows:List<Measured> = [Measured{value:1}, Measured{value:2}, Measured{value:2}];
            let x = 17;
            let values = [x for row in &rows let x:Int = row.value + 1 if x > 2];
            let unique = set{x for row in &rows let x = row.value if x > 1};
            let lookup = {row.value: row.value + 5 for row in &rows if row.value > 1};
            assert(x == 17);
            assert(values.len() == 2);
            assert(values[0] == 3 && values[1] == 3);
            assert(unique.len() == 1);
            assert(lookup.len() == 1);
            assert(lookup.get(2).unwrap() == 7);
            x + rows[0].value
        }
    "#,
        &[
            (
                "collections/set.vr",
                "Set Set<T>.new Set<T>.len Set<T>.insert",
            ),
            ("collections/map.vr", "Map<K,V>.get Map<K,V>.len"),
        ],
    );
    source::check_both_images(image, "core.observe_collectors", 18);
}

#[test]
fn let_values_retire_after_an_emitted_item_and_after_a_filtered_item() {
    let image = source::module_with_units(
        "mod.vr",
        r#"
        mount core.base.protocols.Drop;
        static mut SUM: Int = 0;
        type Guard is { weight: Int };
        implement Drop for Guard {
            fn drop(&mut self) { unsafe { SUM = SUM + self.weight; } }
        }
        fn observe_retirement() -> Int {
            let weights:List<Int> = [2,3,5];
            let values = [guard.weight for n in &weights let guard = Guard { weight:*n } if guard.weight != 3];
            assert(values.len() == 2 && values[0] == 2 && values[1] == 5);
            unsafe { SUM }
        }
    "#,
        &[],
    );
    source::check_both_images(image, "core.observe_retirement", 10);
}

#[test]
fn typed_borrowed_list_comprehension_from_the_language_guide() {
    let image = source::module_with_units(
        "mod.vr",
        r#"
        mount core.collections.list.List;
        type Reading is { value: Int };
        fn doubled(readings: &List<Reading>) -> List<Int> {
            [row.value * 2 for row in readings if row.value > 0]
        }
        fn observe_readings() -> Int {
            let rows: List<Reading> = [Reading { value: 3 }, Reading { value: 0 }];
            let result = doubled(&rows);
            assert(result.len() == 1);
            result[0]
        }
    "#,
        &[],
    );
    source::check_both_images(image, "core.observe_readings", 6);
}
