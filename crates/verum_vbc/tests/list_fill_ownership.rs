//! Replacement consumes the old slot exactly once, including during bulk fills.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn initialized_slots_release_the_displaced_owner_after_installing_each_replacement() {
    let client = r#"
        mount core.collections.list.List;
        mount core.base.protocols.Drop;
        static mut DROPS: Int = 0;
        static mut CREATED: Int = 0;
        type affine Ticket is { weight: Int };
        implement Drop for Ticket {
            fn drop(&mut self) { unsafe { DROPS = DROPS + self.weight; } }
        }
        fn next_ticket() -> Ticket {
            unsafe { CREATED = CREATED + 1; Ticket { weight: CREATED * 10 } }
        }
        fn probe() -> Int {
            let mut xs: List<Ticket> = List.new();
            xs.fill_with(next_ticket);
            assert(unsafe { CREATED == 0 }, "empty list invoked the generator");
            xs.push(Ticket { weight: 1 });
            xs.push(Ticket { weight: 2 });
            xs.set(0, Ticket { weight: 4 });
            assert(unsafe { DROPS == 1 }, "single replacement must release only the old first slot");
            xs.fill_with(next_ticket);
            assert(unsafe { DROPS == 7 }, "fill must release both displaced owners once");
            assert(unsafe { CREATED == 2 }, "fill must generate one value per slot");
            assert(xs[0].weight == 10 && xs[1].weight == 20, "fill lost a generated owner");
            xs.clear();
            assert(unsafe { DROPS == 37 }, "clear must release only the replacements");
            73
        }
    "#;
    let module = source::module_with_units(
        "mod.vr", client, &[
            ("collections/list.vr", "List<T>.set List<T>.fill_with"),
        ],
    );
    source::check_both_images(module, "core.probe", 73);
}

#[test]
fn fill_borrows_the_template_and_clones_once_per_initialized_slot() {
    let client = r#"
        mount core.collections.list.List;
        mount core.base.protocols.Clone;
        static mut CLONES: Int = 0;
        type Mark is { item: Int };
        implement Clone for Mark {
            fn clone(&self) -> Self {
                unsafe { CLONES = CLONES + 1; }
                Mark { item: self.item }
            }
        }
        fn probe() -> Int {
            let template = Mark { item: 73 };
            let mut marks: List<Mark> = List.new();
            marks.fill(&template);
            marks.push(Mark { item: 1 });
            marks.push(Mark { item: 2 });
            marks.fill(&template);
            assert(unsafe { CLONES == 2 });
            assert(template.item == 73 && marks[0].item == 73 && marks[1].item == 73);
            let mut xs: List<Int> = [1, 2, 3, 4];
            xs.fill(0);
            assert_eq(xs.get(0), Maybe.Some(0));
            assert_eq(xs.get(3), Maybe.Some(0));
            template.item
        }
    "#;
    let module = source::module_with_units("mod.vr", client, &[
        ("collections/list.vr", "List<T>.fill List<T>.get"),
        ("base/primitives.vr", "Clone@Int.clone"),
    ]);
    source::check_both_images(module, "core.probe", 73);
}
