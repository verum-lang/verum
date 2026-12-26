//! Real List source bodies and the ordinary interpreter method dispatch surface.
#![cfg(feature = "codegen")]
#[path = "fixtures/list_storage.rs"]
mod list_storage;

#[test]
fn safe_optional_mutation_updates_exact_slots_in_packed_and_record_lists() {
    let client = r#"
        type Item is { value: Int };
        fn probe() -> Int {
            let mut bytes: List<Byte> = [17_u8, 35_u8, 201_u8];
            assert(bytes.get_mut(-1) is Maybe.None);
            assert(bytes.get_mut(3) is Maybe.None);
            match bytes.first_mut() {
                Maybe.Some(b) => *b = *b + 1_u8, Maybe.None => return 1,
            };
            match bytes.get_mut(1) {
                Maybe.Some(b) => *b = *b + 2_u8, Maybe.None => return 2,
            };
            match bytes.last_mut() {
                Maybe.Some(b) => *b = *b + 3_u8, Maybe.None => return 3,
            };
            assert(bytes[0] == 18_u8 && bytes[1] == 37_u8 && bytes[2] == 204_u8);
            let mut records: List<Item> = List.new();
            assert(records.first_mut() is Maybe.None && records.last_mut() is Maybe.None);
            records.push(Item { value: 11 }); records.push(Item { value: 42 });
            match records.last_mut() {
                Maybe.Some(item) => item.value = 73, Maybe.None => return 4,
            };
            assert(records[0].value == 11);
            records[1].value
        }
    "#;
    let module = list_storage::compile(client, false);
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    for image in [module, decoded] {
        let entry = image.find_function_by_name("probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

fn execute(source: &str) -> i64 {
    execute_with_method_names(source, true)
}

fn execute_with_method_names(source: &str, rename_methods: bool) -> i64 {
    try_execute_with_method_names(source, rename_methods)
        .expect("actual source methods")
        .as_i64()
}

fn try_execute_with_method_names(
    source: &str,
    rename_methods: bool,
) -> verum_vbc::interpreter::InterpreterResult<verum_vbc::Value> {
    let vbc = list_storage::compile(source, rename_methods);
    let bytes = verum_vbc::serialize::serialize_module(&vbc).expect("source wire");
    let vbc = verum_vbc::deserialize::deserialize_module(&bytes).expect("source roundtrip");
    assert!(vbc.header.version_minor >= 22);
    let entry = vbc
        .functions
        .iter()
        .find(|f| vbc.get_string(f.name) == Some("probe"))
        .unwrap()
        .id;
    let mut vm = verum_vbc::interpreter::Interpreter::new(verum_common::Shared::new(vbc).into_arc());
    vm.run_global_ctors()?;
    vm.execute_function(entry)
}

#[test]
fn fallible_generic_capacity_preserves_borrowed_elements_across_relocation() {
    let source = r#"fn probe() -> Int {
        let anchor = 73;
        let mut items: List<&Int> = match List<&Int>.try_with_capacity(2) {
            Result.Ok(ready) => ready,
            Result.Err(_) => return 0,
        };
        items.push(&anchor);
        items.reserve(9);
        assert(items.capacity() >= 10);
        assert_eq(items.len(), 1);
        match List<Int>.try_with_capacity(-1) {
            Result.Err(AllocError.CapacityOverflow { requested }) => assert_eq(requested, -1),
            _ => return 0,
        };
        match items.get(0) {
            Maybe.Some(stored) => *stored,
            Maybe.None => 0,
        }
    }"#;
    let module = list_storage::compile(source, false);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module(&bytes).unwrap()] {
        let entry = image.find_function_by_name("probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(
            verum_common::Shared::new(image).into_arc(),
        ).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn actual_list_raw_pointer_access_uses_elements_on_source_and_wire() {
    let module = list_storage::compile(list_storage::LIST_RAW_POINTERS, false);
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module(&wire).unwrap()] {
        let results = ["probe", "generic_probe", "literal_probe", "repeat_probe", "word_probe"].map(|name| {
            let id = image.find_function_by_name(name).unwrap();
            let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(
                verum_common::Shared::new(image.clone()).into_arc(),
            ).unwrap();
            vm.execute_function(id).unwrap_or_else(|error| panic!("{name}: {error}")).try_as_i64()
        });
        assert_eq!(results, [Some(73); 5]);
    }
}

#[test]
fn a_strided_host_byte_list_keeps_its_loans_and_refuses_a_raw_span() {
    use verum_vbc::{Value, interpreter::Interpreter};
    let client = r#"
        mount core.intrinsics.memory.ptr_read;
        fn refuse_shared(xs: &List<Byte>) -> Bool {
            let first = &xs[0];
            let last = &xs[2];
            let refused = try { xs.as_ptr(); false } recover |_| { true };
            refused && *first == 19_u8 && *last == 201_u8
        }
        fn probe(mut xs: List<Byte>) -> Int {
            if !refuse_shared(&xs) { return 1; }
            let refused = try { xs.as_mut_ptr(); false } recover |_| { true };
            if !refused || xs[0] != 19_u8 || xs[1] != 93_u8 || xs[2] != 201_u8 { return 2; }
            let mut packed: List<Byte> = List.with_capacity(xs.len());
            for i in 0..xs.len() { packed.push(xs[i]); }
            if unsafe { ptr_read<Byte>(packed.as_ptr().offset(2)) } == 201_u8 { 73 } else { 3 }
        }
    "#;
    let module = list_storage::compile(client, false);
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap()] {
        let entry = image.find_function_by_name("probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let list = vm.alloc_list(&[19, 93, 201].map(Value::from_i64)).unwrap();
        assert_eq!(vm.execute_function_with_args(entry, &[list]).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn host_lists_are_readable_and_copyable_by_source_programs() {
    use verum_common::Shared;
    use verum_vbc::{Value, interpreter::Interpreter};

    let source = r#"
        fn probe(values: List<Byte>) -> Int {
            if values.len() == 0 { return 17; }
            let mut copy = values;
            copy[0] = 97_u8;
            (values[0] as Int) * 1000 + (copy[0] as Int) + (values[1] as Int)
        }
        fn last_word(words: List<Text>) -> Text { words[words.len() - 1] }
    "#;
    let module = list_storage::compile(source, false);
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    for module in [module, decoded] {
        let find = |name| {
            module.functions.iter()
                .find(|f| module.get_string(f.name) == Some(name))
                .expect("compiled Verum consumer").id
        };
        let byte_probe = find("probe");
        let word_probe = find("last_word");
        let mut vm = Interpreter::try_new_validated(Shared::new(module).into_arc()).unwrap();

        let empty = vm.alloc_list(&[]).unwrap();
        assert!(vm.state.list_elements(empty).unwrap().is_empty());
        assert_eq!(vm.execute_function_with_args(byte_probe, &[empty]).unwrap().as_i64(), 17);
        let values = [Value::from_i64(23), Value::from_i64(241)];
        let objects_before_list = vm.state.heap.object_count();
        let list = vm.alloc_list(&values).unwrap();
        assert_eq!(vm.state.heap.object_count(), objects_before_list + 2);
        assert_eq!(vm.state.list_elements(list).unwrap(), values);
        assert_eq!(vm.execute_function_with_args(byte_probe, &[list]).unwrap().as_i64(), 23_338);

        let words = vm.alloc_string_list(&["short", "heap-backed argument"]).unwrap();
        assert!(vm.state.heap.contains(words.as_ptr()));
        let before = vm.state.list_elements(words).unwrap();
        assert_eq!(vm.read_text(before[0]).as_deref(), Some("short"));
        let last = vm.execute_function_with_args(word_probe, &[words]).unwrap();
        assert_eq!(vm.read_text(last).as_deref(), Some("heap-backed argument"));
        assert!(!vm.state.heap.contains(words.as_ptr()), "the by-value parameter was dropped");
        vm.reset();
        assert_eq!(vm.state.heap.object_count(), 0);
        assert_eq!(vm.state.heap.allocated(), 0);
    }
}

#[test]
fn packed_and_slot_source_methods_preserve_values_and_capacity() {
    for ty in ["Byte", "Int"] {
        let source = format!(
            r#"fn probe()->Int {{
            let mut values:List<{ty}> = List<{ty}>.new();
            values.shrink_to_fit(); values.reserve(3);
            values.checked_push(0); values.checked_push(255); values.checked_push(42);
            values.checked_insert(1,17);
            let removed=values.checked_remove(1);
            values.checked_set(0,7); values.checked_swap(0,2);
            let popped=match values.checked_pop() {{Maybe.Some(x)=>x,Maybe.None=>10000}};
            values.shrink_to_fit(); values.reserve(17);
            let first=match values.checked_get(0) {{Maybe.Some(x)=>x,Maybe.None=>10000}};
            let second=match values.checked_get(1) {{Maybe.Some(x)=>x,Maybe.None=>10000}};
            removed+popped+first+second
        }}"#
        );
        assert_eq!(execute(&source), 321, "{ty}");
    }
}

#[test]
fn list_slice_methods_preserve_both_byte_storage_layouts() {
    let source = r#"
        mount core.intrinsics.memory.list_storage_stride;
        fn triple<T>(a:T,b:T,c:T) -> List<T> {
            let mut items: List<T> = List<T>.new();
            items.push(a); items.push(b); items.push(c); items
        }
        fn check(xs:&mut List<Byte>,width:Int) -> Bool {
            if unsafe { list_storage_stride(xs) } != width { return false; }
            { let bytes = xs.checked_as_mut_slice(); bytes[1] = 73_u8; }
            if xs.checked_as_slice()[1] != 73_u8 { return false; }
            let first = match xs.checked_split_first() {
                Maybe.Some((head, rest)) => *head == 11_u8 && rest.len() == 2 && rest[0] == 73_u8 && rest[1] == 211_u8,
                _ => false,
            };
            let last = match xs.checked_split_last() {
                Maybe.Some((tail, init)) => *tail == 211_u8 && init.len() == 2 && init[0] == 11_u8 && init[1] == 73_u8,
                _ => false,
            };
            first && last && xs[1] == 73_u8
        }
        fn probe() -> Int {
            let mut packed:List<Byte> = List<Byte>.new();
            packed.push(11_u8); packed.push(97_u8); packed.push(211_u8);
            let mut generic = triple(11_u8,97_u8,211_u8);
            let mut literal: List<Byte> = [11_u8,97_u8,211_u8];
            let mut slots: List<Byte> = @list_with_capacity(3);
            slots.push(11_u8); slots.push(97_u8); slots.push(211_u8);
            if check(&mut packed,1) && check(&mut generic,1) &&
                check(&mut literal,1) && check(&mut slots,8) { 73 } else { 0 }
        }
    "#;
    assert_eq!(execute(source), 73);
    assert_eq!(execute_with_method_names(&source.replace("checked_", ""), false), 73);
}
#[test]
fn source_moves_record_values_as_slots() {
    assert_eq!(
        execute(
            r#"type Record is {x:Int,y:Int,z:Int}; fn probe()->Int {
        let mut values:List<Record> = List<Record>.new();
        values.checked_push(Record{x:0,y:11,z:0});
        values.checked_insert(0,Record{x:0,y:37,z:0});
        let removed=values.checked_swap_remove(0);
        let last=values.checked_remove(0);
        values.shrink_to_fit(); values.reserve(4);
        values.checked_push(Record{x:0,y:7,z:0});
        let result=match values.checked_pop() {Maybe.Some(x)=>x.y,Maybe.None=>10000};
        removed.y+last.y+result
    }"#
        ),
        55
    );
}
#[test]
fn source_empty_pop_and_swap_remove_last_do_not_read_empty_storage() {
    for ty in ["Byte", "Int"] {
        assert_eq!(
            execute(&format!(
                r#"fn probe()->Int {{
            let mut values:List<{ty}> = List<{ty}>.new();
            let empty=match values.checked_pop() {{Maybe.None=>1,Maybe.Some(x)=>10000}};
            values.checked_push(255);
            let last=values.checked_swap_remove(0);
            values.shrink_to_fit();
            let again=match values.checked_pop() {{Maybe.None=>2,Maybe.Some(x)=>10000}};
            empty+last+again
        }}"#
            )),
            258,
            "{ty}"
        );
    }
}

#[test]
fn rejected_resize_and_heap_allocation_failure_preserve_the_owner() {
    for (ty, width) in [("Byte", 1), ("Int", 8)] {
        // The interpreter allocator refuses this request before asking the OS
        // for memory. It is inside the wire/storage capacity domain.
        let oom = verum_common::layout::MAX_ALLOCATION_SIZE / width + 1;
        assert_eq!(
            execute(&format!(
                r#"mount core.intrinsics.memory.{{list_storage_resize, list_storage_read}};
                fn probe()->Int {{
            let mut values:List<{ty}> = List<{ty}>.with_capacity(4);
            values.checked_push(37);
            let old_pointer=values.ptr as Int; let old_capacity=values.capacity();
            let a=unsafe {{list_storage_resize(&mut values,0)}};
            let b=unsafe {{list_storage_resize(&mut values,-1)}};
            let c=unsafe {{list_storage_resize(&mut values,{oom})}};
            assert(!a, "below length succeeded"); assert(!b, "negative succeeded"); assert(!c, "OOM succeeded");
            assert(values.len()==1, "length changed"); assert(values.capacity()==old_capacity, "capacity changed");
            assert((values.ptr as Int)==old_pointer, "pointer changed");
            let preserved: {ty} = unsafe {{list_storage_read(&values,0)}};
            preserved as Int
        }}"#
            )),
            37,
            "{ty}"
        );
    }
}

#[test]
fn fallible_source_resize_preserves_owner_and_reports_the_declared_error() {
    let capacity = verum_common::layout::MAX_ALLOCATION_SIZE / 8 + 1;
    assert_eq!(
        execute(&format!(
            r#"fn probe()->Int {{
        let mut values:List<Int> = List<Int>.with_capacity(4);
        values.checked_push(37);
        let pointer=values.ptr as Int;
        let outcome=match values.try_resize_buffer({capacity}) {{
            Result.Err(AllocError.OutOfMemory{{requested}})=>1,
            _=>10000,
        }};
        assert((values.ptr as Int)==pointer && values.capacity()==4 && values.len()==1);
        let grown=match values.try_resize_buffer(8) {{Result.Ok(())=>1,_=>10000}};
        outcome+grown+unsafe{{list_storage_read(&values,0)}}
    }}"#
        )),
        39
    );
}

#[test]
fn source_constructors_use_the_owner_storage_instead_of_element_layout() {
    for ty in ["Byte", "Int"] {
        assert_eq!(
            execute(&format!(
                r#"fn probe()->Int {{
            let mut a:List<{ty}> = List<{ty}>.checked_with_capacity(3);
            a.checked_push(255);
            let attempt: Result<List<{ty}>, AllocError> = List<{ty}>.checked_try_with_capacity(2);
            let mut b:List<{ty}> = match attempt {{Result.Ok(xs)=>xs,_=>List.new()}};
            b.checked_push(42);
            let first=match a.checked_get(0) {{Maybe.Some(x)=>x,_=>10000}};
            let second=match b.checked_get(0) {{Maybe.Some(x)=>x,_=>10000}};
            (first as Int)+(second as Int)
        }}"#
            )),
            297,
            "{ty}"
        );
    }
}

#[test]
fn source_clear_truncate_release_and_regrow_keep_owner_valid() {
    for ty in ["Byte", "Int"] {
        assert_eq!(
            execute(&format!(
                r#"fn probe()->Int {{
            let mut values:List<{ty}> = List<{ty}>.new();
            values.checked_push(255); values.checked_push(42);
            values.checked_truncate(1); values.checked_clear(); values.shrink_to_fit();
            assert(values.len()==0 && values.capacity()==0);
            values.reserve(4); values.checked_push(37);
            match values.checked_get(0) {{Maybe.Some(x)=>x as Int,_=>10000}}
        }}"#
            )),
            37,
            "{ty}"
        );
    }
}

#[test]
fn ordinary_byte_methods_preserve_shrink_regrow_remove_insert() {
    for ty in ["Byte", "Int"] {
        let source = format!(
            r#"fn probe()->Int {{
            let mut values:List<{ty}> = List<{ty}>.new();
            values.push(255 as {ty}); values.push(42 as {ty});
            values.shrink_to_fit(); values.reserve(17);
            values.swap(0,1);
            let removed=values.remove(1);
            values.insert(1,removed);
            let result=(values[0] as Int)*1000+(values[1] as Int);
            values.clear(); values.shrink_to_fit(); values.reserve(2);
            values.push(37 as {ty});
            result+(values[0] as Int)+(values.len()*100000)
        }}"#
        );
        assert_eq!(execute_with_method_names(&source, false), 142292, "{ty}");
    }
}

#[test]
fn ordinary_swap_preserves_byte_owner_fields() {
    assert_eq!(
        execute_with_method_names(
            r#"fn probe()->Int {
        let mut values:List<Byte> = List<Byte>.new();
        values.push(255 as Byte); values.push(42 as Byte);
        values.shrink_to_fit(); values.reserve(17);
        let pointer=values.ptr as Int;
        values.swap(0,1);
        assert(values.len()==2,"swap must preserve length");
        assert(values.capacity()==19,"swap must preserve capacity");
        assert(values.ptr as Int==pointer,"swap must preserve backing");
        (values[0] as Int)*1000+(values[1] as Int)
    }"#,
            false
        ),
        42255
    );
}

#[test]
fn ordinary_reverse_preserves_packed_and_slot_owners() {
    for ty in ["Byte", "Int"] {
        assert_eq!(
            execute_with_method_names(
                &format!(
                    r#"fn probe()->Int {{
            let mut values:List<{ty}> = List<{ty}>.new();
            values.shrink_to_fit(); values.reverse();
            values.push(0 as {ty}); values.push(255 as {ty}); values.push(42 as {ty});
            values.shrink_to_fit(); values.reserve(17);
            let pointer=values.ptr as Int;
            values.reverse();
            assert(values.len()==3,"reverse must preserve length");
            assert(values.capacity()==20,"reverse must preserve capacity");
            assert(values.ptr as Int==pointer,"reverse must preserve backing");
            (values[0] as Int)*1000000+(values[1] as Int)*1000+(values[2] as Int)
        }}"#
                ),
                false
            ),
            42255000,
            "{ty}"
        );
    }
}

#[test]
fn ordinary_reordering_preserves_record_handles_and_owner_metadata() {
    for resize in ["", "values.shrink_to_fit(); values.reserve(17);"] {
        let source = format!(
            r#"type Cell is {{x:Int,y:Int,z:Int}};
        fn probe()->Int {{
            let mut values:List<Cell> = List<Cell>.new();
            values.push(Cell{{x:1,y:11,z:111}});
            values.push(Cell{{x:2,y:37,z:222}});
            values.push(Cell{{x:3,y:99,z:333}});
            {resize}
            let pointer=values.ptr as Int;
            let capacity=values.capacity();
            values.swap(0,1);
            values.swap(1,1);
            values.reverse();
            assert(values.len()==3,"reordering must preserve length");
            assert(values.capacity()==capacity,"reordering must preserve capacity");
            assert(values.ptr as Int==pointer,"reordering must preserve backing");
            assert(values[0].x==3 && values[0].z==333,"whole last record");
            assert(values[1].x==1 && values[1].z==111,"whole first record");
            assert(values[2].x==2 && values[2].z==222,"whole middle record");
            values[0].y*1000000+values[1].y*1000+values[2].y
        }}"#
        );
        assert_eq!(
            execute_with_method_names(&source, false),
            99011037,
            "{resize}"
        );
    }
}

#[test]
fn ordinary_empty_reverse_preserves_null_owner() {
    for ty in ["Byte", "Int"] {
        let source = format!(
            r#"fn probe()->Int {{
            let mut values:List<{ty}> = List<{ty}>.new();
            values.shrink_to_fit();
            assert(values.ptr as Int==0,"released empty backing");
            values.reverse();
            assert(values.len()==0,"empty length");
            assert(values.capacity()==0,"empty capacity");
            assert(values.ptr as Int==0,"empty backing");
            37
        }}"#
        );
        assert_eq!(execute_with_method_names(&source, false), 37, "{ty}");
    }
}

#[test]
fn ordinary_reordering_rejects_malformed_owners_before_access() {
    for ty in ["Byte", "Int"] {
        for (setup, operation, diagnostic) in [
            (
                "values.cap=1;",
                "values.reverse();",
                "no live allocation extent",
            ),
            (
                "values.len=1;",
                "values.reverse();",
                "length exceeds capacity",
            ),
            (
                "values.len=2;",
                "values.swap(0,1);",
                "length exceeds capacity",
            ),
            ("", "values.swap(0,0);", "out of bounds"),
        ] {
            let source = format!(
                r#"fn probe()->Int {{
                let mut values:List<{ty}> = List<{ty}>.new();
                values.shrink_to_fit(); {setup} {operation} 0
            }}"#
            );
            let error = try_execute_with_method_names(&source, false)
                .expect_err("malformed owner or empty swap must be refused")
                .to_string();
            assert!(
                error.contains(diagnostic),
                "{ty}: {setup} {operation}: {error}"
            );
        }
    }
}

#[test]
fn list_clone_runs_the_declared_element_clone_once_per_element() {
    assert_eq!(execute_with_method_names(list_storage::CLONE_ELEMENTS, false), 2);
}

#[test]
fn list_clone_validates_empty_owners_and_preserves_storage_width() {
    for (ty, width) in [("Byte", 1), ("Int", 8)] {
        let source = format!(r#"fn probe() -> Int {{
            let mut values: List<{ty}> = List<{ty}>.new();
            values.push(7 as {ty});
            values.push(255 as {ty});
            let copy = values.clone();
            assert(copy.len() == 2 && copy.capacity() == 2);
            assert(copy[0] as Int == 7 && copy[1] as Int == 255);
            @intrinsic("list_storage_stride", copy)
        }}"#);
        assert_eq!(execute_with_method_names(&source, false), width);
        let damaged = format!(r#"fn probe() -> Int {{
            let mut values: List<{ty}> = List<{ty}>.new();
            values.shrink_to_fit();
            values.cap = 1;
            let copy = values.clone();
            copy.len()
        }}"#);
        let error = try_execute_with_method_names(&damaged, false).unwrap_err().to_string();
        assert!(error.contains("backing has no live allocation extent"), "{error}");
    }
}

#[test]
fn retained_owners_survive_serialization_with_their_declared_cleanup() {
    let module = list_storage::compile(list_storage::RETAIN_OWNERSHIP, false);
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("serialize list operations");
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes).expect("decode list operations");
    for module in [module, decoded] {
        let module = verum_common::Shared::new(module).into_arc();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.clone()).expect("valid source module");
        for name in list_storage::RETAIN_PROBES {
            let entry = module.find_function_by_name(&format!("core.collections.tests.list_retain_ownership.{name}")).unwrap();
            vm.execute_function(entry).unwrap_or_else(|error| panic!("{name}: {error}"));
        }
    }
}

#[test]
fn stripping_checked_pure_writes_from_list_len_is_rejected_at_serialization() {
    let mut module = list_storage::compile("fn probe() -> Int { let xs: List<Int> = [1, 2]; xs.len() }", false);
    verum_vbc::serialize::serialize_module(&module).expect("checked pure module serializes");
    let index = module
        .functions
        .iter()
        .position(|f| {
            module
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".List.len"))
                && f.source_signature.is_some()
        })
        .expect("List.len descriptor with source_signature");
    let func = &mut module.functions[index];
    if let Some(sig) = func.source_signature.as_mut().map(std::sync::Arc::make_mut) {
        if let Some(where_clause) = sig.generic_where_clause.as_mut() {
            where_clause.predicates.retain(|predicate| {
                !matches!(predicate.kind, verum_ast::WherePredicateKind::CheckedPureWrites)
            });
        }
    }
    let error = verum_vbc::serialize::serialize_module(&module)
        .expect_err("unchecked pure List.len must be rejected at serialization");
    assert!(
        error.to_string().contains("lacks checked pure write evidence"),
        "{error}"
    );
}
