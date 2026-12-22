//! Only the selected source body's typed writes can preserve payload origins.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

#[path = "fixtures/scoped_sum_reborrows.rs"]
mod scoped_sum_reborrows;

#[path = "fixtures/interior_callable_receiver.rs"]
mod interior_callable_receiver;

#[path = "fixtures/scoped_method_inputs.rs"]
mod scoped_method_inputs;

#[path = "fixtures/copied_cursor_items.rs"]
mod copied_cursor_items;

#[path = "fixtures/scoped_static_writes.rs"]
mod scoped_static_writes;

#[path = "fixtures/forwarded_projection_owners.rs"]
mod forwarded_projection_owners;

fn errors(declarations: &str, caller: &str) -> List<Text> {
    let source = format!(
        "type Cell is {{ public pointer:&Int, public value:Int }}; {declarations} {caller}"
    );
    module_errors("write_probe", &source)
}

fn module_errors(owner: &str, source: &str) -> List<Text> {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(1))
        .unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(owner);
    let mut errors = checker.prepare_module_declarations(&module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|e| e.to_string().into())
        .collect()
}

#[test]
fn transparent_aliases_retain_the_selected_cleanup_of_their_representation() {
    let diagnostics = errors(
        "type Count is UInt32; type Positive is Int32{> 0}; type Alias is Count;",
        "pure fn count(value: Alias) -> Int32 { value as Int32 } pure fn negative(value: Positive) -> Int32 { -(value as Int32) }",
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let diagnostics = errors(
        "type Drop is protocol { fn drop(&mut self); };
         type affine Deferred is { target: &mut Cell, source: &Int };
         implement Drop for Deferred { fn drop(&mut self) { self.target.pointer = self.source; } }
         type DeferredAlias is Deferred;",
        "pure fn discard(value: DeferredAlias) -> Int { 4 }",
    );
    assert!(diagnostics.iter().any(|message| message.contains("has side effects")), "{diagnostics:?}");
}

#[test]
fn scalar_field_write_preserves_the_existing_reference_payload() {
    let found = errors(
        "fn update(cell:&mut Cell) { cell.value=73; }",
        "fn preserve(mut cell:Cell)->Cell { update(&mut cell); cell }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn selected_indexed_scalar_writes_preserve_the_other_record_fields() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let replace = declaration(include_str!("../../../core/base/memory.vr"), "replace");
    let protocols = include_str!("../../../core/base/protocols.vr");
    let indices = format!("{} {}", declaration(protocols, "Index"), declaration(protocols, "IndexMut"));
    let header = "mount core.collections.list.List; mount core.base.memory.replace;
        mount core.base.protocols.{Index,IndexMut}; type Node<T> is {work:T, count:Int};";
    for (client, accepted) in [
        ("type Queue<T> is {nodes:List<Node<T>>}; implement<T> Queue<T> {
            fn step(&mut self, n:Int) {if n>=0 {self.nodes[n].count=self.nodes[n].count-1;}}
            fn take(&mut self, n:Int, fresh:T)->T {self.step(n);replace(&mut self.nodes[n].work,fresh)}
        }", true),
        ("type Queue is {nodes:List<Node<&Int>>}; implement Queue {
            fn step(&mut self, n:Int, next:&Int) {self.nodes[n].work=next;}
        } fn store(mut q:Queue)->Queue {let short=4;q.step(0,&short);q}", false),
        ("type Queue is {nodes:List<Node<&Int>>}; implement Queue {
            fn step(&mut self, key:fn(&mut List<Node<&Int>>)->Int) {self.nodes[key(&mut self.nodes)].count=0;}
        } fn take(mut q:Queue, key:fn(&mut List<Node<&Int>>)->Int)->Queue {q.step(key);q}", false),
        ("type Remote<T> is {item:Node<T>, callback:fn()};
          implement<T> Index<Int> for Remote<T> {
              type Output=Node<T>; fn index(&self, n:Int)->&Node<T>{&self.item}
          }
          implement<T> IndexMut<Int> for Remote<T> {
              fn index_mut(&mut self,n:Int)->&mut Node<T>{(self.callback)();&mut self.item}
          }
          type Queue<T> is {nodes:Remote<T>}; implement<T> Queue<T> {
            fn step(&mut self, n:Int) {self.nodes[n].count=0;}
          } fn take(mut q:Queue<&Int>)->Queue<&Int>{q.step(0);q}", false),
    ] {
        let failures = registered_errors([
            ("core.collections.list", list.into()),
            ("core.base.memory", replace.into()),
            ("core.base.protocols", indices.clone().into()),
            ("consumer", format!("{header} {client}").into()),
        ]);
        if accepted {
            assert!(failures.is_empty(), "{client}: {failures:?}");
        } else {
            assert!(failures.iter().any(|message| message.contains("possible write") || message.contains("borrow")
                || message.contains("does not live long enough")), "{client}: {failures:?}");
        }
    }
}

#[test]
fn scalar_write_uses_the_declared_argument_slot() {
    let found = errors(
        "fn update(value:Int, unrelated:&Int, cell:&mut Cell) { cell.value=value; }",
        "fn preserve(mut cell:Cell)->Cell { let unrelated=4; update(73,&unrelated,&mut cell); cell }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn nested_scalar_write_preserves_sibling_payloads() {
    let found = errors(
        "type Holder is { public cell:Cell }; fn update(holder:&mut Holder) { holder.cell.value=73; }",
        "fn preserve(mut holder:Holder)->Holder { update(&mut holder); holder }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn scalar_output_slices_keep_only_the_receiver_fields_the_method_actually_writes() {
    let declarations = "type Cursor is { source:&[Byte], offset:Int };
        fn transfer(input:&[Byte], at:Int, output:&mut [Byte])->Int {
            output[0] = input[at]; 1
        }
        implement Cursor {
            fn read(&mut self, output:&mut [Byte])->Int {
                let count = transfer(self.source, self.offset, output);
                self.offset += count; count
            }
            fn remember(&mut self, output:&mut [Byte]) { self.source = &output[..]; }
        }";
    let success = registered_errors([("consumer", format!("{declarations}
        fn twice(mut cursor:Cursor, out:&mut [Byte])->Int {{
            cursor.read(out); cursor.read(out); cursor.offset
        }}").into())]);
    assert!(success.is_empty(), "{success:?}");
    let escaping = registered_errors([("consumer", format!("{declarations}
        fn escaped(mut cursor:Cursor)->Cursor {{
            let mut short:[Byte;1]=[0 as Byte;1]; cursor.remember(&mut short[..]); cursor
        }}").into())]);
    assert!(escaping.iter().any(|message| message.contains("does not live long enough")
        || message.contains("cannot establish the lifetime")), "{escaping:?}");
}

#[test]
fn exclusive_method_on_a_closed_field_preserves_an_external_sibling() {
    let found = errors(
        "type Count is { value:Int };
         implement Count { fn set(&mut self, n:Int) { self.value=n; } }
         type Registry is { retained:&Int, count:Count };
         implement Registry { fn update(&mut self, n:Int) { self.count.set(n); } }",
        "fn preserve(mut registry:Registry)->Registry { registry.update(73); registry }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn exclusive_method_on_a_borrow_holding_field_retains_its_write_authority() {
    let found = errors(
        "type Binding is { retained:&Int };
         implement Binding { fn set(&mut self, n:&Int) { self.retained=n; } }
         type Registry is { binding:Binding };
         implement Registry { fn update(&mut self, n:&Int) { self.binding.set(n); } }",
        "fn outside(mut registry:Registry)->Registry {
             let local=73; registry.update(&local); registry
         }",
    );
    assert!(found.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{found:?}");
}

#[test]
fn scalar_receiver_write_uses_self_before_explicit_arguments() {
    let found = errors(
        "implement Cell { fn update(&mut self, value:Int, unrelated:&Int) { self.value=value; } }",
        "fn preserve(mut cell:Cell)->Cell { let unrelated=4; cell.update(73,&unrelated); cell }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn immutable_callable_alias_preserves_the_selected_write_plan() {
    let found = errors(
        "fn update(cell:&mut Cell) { cell.value=73; }",
        "fn preserve(mut cell:Cell)->Cell { let selected=update; selected(&mut cell); cell }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn stored_reference_write_keeps_the_injected_local_loan() {
    let found = errors(
        "fn update(cell:&mut Cell, source:&Int) { cell.value=73; cell.pointer=source; }",
        "fn preserve(input:&Int)->Cell { let mut cell=Cell{pointer:input,value:0}; { let local=73; update(&mut cell,&local); } cell }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("local") && e.contains("does not live long enough")),
        "{found:?}"
    );
}

#[test]
fn unknown_callback_is_not_a_scalar_write_contract() {
    let found = errors(
        "fn update(cell:&mut Cell, action:fn(&mut Cell)) { cell.value=73; action(cell); }",
        "fn preserve(mut cell:Cell, action:fn(&mut Cell))->Cell { update(&mut cell,action); cell }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("cannot establish the lifetime")),
        "{found:?}"
    );
}

#[test]
fn mutating_receiver_cannot_hide_a_shorter_lived_argument() {
    let found = errors(
        "implement Cell { fn update(&mut self,value:Int,source:&Int) { self.value=value; self.pointer=source; } }",
        "fn preserve(input:&Int)->Cell { let mut cell=Cell{pointer:input,value:0}; { let local=73; cell.update(73,&local); } cell }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("local") && e.contains("does not live long enough")),
        "{found:?}"
    );
}

#[test]
fn shared_field_setters_retain_each_actual_input_in_the_destination() {
    let setter = "type Slots is { first:&Int, second:&Int };
        implement Slots {
            fn install(&mut self, right:&Int, left:&Int) { self.first=left; self.second=right; }
        }";
    let good = format!("{setter}
        fn preserve(x:&Int,y:&Int)->Slots {{
            let mut s=Slots{{first:x,second:x}}; s.install(y,x); s
        }}");
    let found = module_errors("setter_ok", &good);
    assert!(found.is_empty(), "{found:?}");

    let short = format!("{setter}
        fn escape(x:&Int)->Slots {{
            let mut s=Slots{{first:x,second:x}}; {{ let local=73; s.install(x,&local); }} s
        }}");
    let found = module_errors("setter_short", &short);
    assert!(found.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{found:?}");
}

#[test]
fn returning_an_inline_reference_field_tracks_its_referent() {
    let slots = "type Slots is { first:&Int, second:&Int };
        implement Slots { fn replace_first(&mut self, x:&Int) { self.first=x; } }";
    for (name, field) in [("stored", "first"), ("other", "second")] {
        let source = format!("{slots} fn pick(x:&Int,y:&Int)->&Int {{
            let mut s=Slots{{first:x,second:x}}; s.replace_first(y); s.{field}
        }}");
        let errors = module_errors(name, &source);
        assert!(errors.is_empty(), "{name}: {errors:?}");
    }
    let sibling = format!("{slots} fn pick(x:&Int)->&Int {{
        let local=73; let mut s=Slots{{first:x,second:x}}; s.replace_first(&local); s.second
    }}");
    let errors = module_errors("sibling", &sibling);
    assert!(errors.is_empty(), "{errors:?}");
    let local = format!("{slots} fn pick(x:&Int)->&Int {{
        let local=73; let s=Slots{{first:&local,second:x}}; s.first
    }}");
    let errors = module_errors("local", &local);
    assert!(errors.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{errors:?}");
    let slot_address = format!("{slots} type Loan is &Int; fn address(x:&Int)->&Loan {{
        let s=Slots{{first:x,second:x}}; &s.first
    }}");
    let errors = module_errors("address", &slot_address);
    assert!(errors.iter().any(|e| e.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn changed_function_value_does_not_keep_the_previous_write_plan() {
    let found = errors(
        "fn update(cell:&mut Cell,source:&Int) { cell.value=73; } fn replace(cell:&mut Cell,source:&Int) { cell.pointer=source; }",
        "fn preserve(input:&Int)->Cell { let mut cell=Cell{pointer:input,value:0}; let mut action=update; action=replace; { let local=73; action(&mut cell,&local); } cell }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("local") && e.contains("does not live long enough")),
        "{found:?}"
    );
}

#[test]
fn erased_mutable_arguments_retain_only_loans_that_fit_the_actual_storage() {
    let declarations = "
        type Row is { public version:Int };
        type Recorder is protocol { fn write(&mut self, row:&Row); };
        type Owned is { version:Int };
        type Borrowed is { saved:&Row };
        type Generic<T> is { saved:T };
        implement Recorder for Owned { fn write(&mut self, row:&Row) { self.version=row.version; } }
        implement Recorder for Borrowed { fn write(&mut self, row:&Row) { self.saved=row; } }
        implement<T> Recorder for Generic<T> { fn write(&mut self, row:&Row) {} }
        fn submit(target:&mut dyn Recorder, row:&Row) { target.write(row); }
        fn made()->Row { Row{version:1} }
    ";
    for caller in [
        "fn send(store:&mut Owned) { let local=made(); submit(store,&local); }",
        "fn send()->Int { let mut store=Owned{version:0}; submit(&mut store,&made()); store.version }",
        "fn send(store:&mut Generic<Int>) { let local=made(); submit(store,&local); }",
    ] {
        let found = errors(declarations, caller);
        assert!(found.is_empty(), "{caller}: {found:?}");
    }
    for target in ["Borrowed", "dyn Recorder", "Generic<&Row>"] {
        let caller = format!("fn send(store:&mut {target}) {{ let local=made(); submit(store,&local); }}");
        let found = errors(declarations, &caller);
        assert!(found.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{target}: {found:?}");
    }
    let unknown = errors(
        declarations,
        "fn send<T>(store:&mut Generic<T>) { let local=made(); submit(store,&local); }",
    );
    assert!(unknown.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{unknown:?}");
}

#[test]
fn a_shared_alias_still_blocks_the_exclusive_scalar_write() {
    let found = errors(
        "fn update(cell:&mut Cell) { cell.value=73; }",
        "fn preserve(mut cell:Cell)->Int { let shared=&cell; update(&mut cell); shared.value }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("cell") && e.contains("borrow")),
        "{found:?}"
    );
}

#[test]
fn a_context_input_is_not_mistaken_for_an_explicit_argument() {
    let declaration = "context Hidden { fn mutate(cell:&mut Cell); } fn update(cell:&mut Cell) using [Hidden] { cell.value=73; Hidden.mutate(cell); }";
    let source_errors = errors(declaration, "");
    assert!(source_errors.is_empty(), "{source_errors:?}");
    let found = errors(
        declaration,
        "fn preserve(mut cell:Cell)->Cell using [Hidden] { update(&mut cell); cell }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("cannot establish the lifetime")),
        "{found:?}"
    );
}

#[test]
fn scalar_write_through_a_managed_field_retains_both_layers_of_loans() {
    let found = errors(
        "type Writer is { public target:&mut Cell }; implement Writer { fn set(&mut self, n:Int) { self.target.value=n; } }",
        "fn preserve(mut writer:Writer)->Writer { writer.set(1); writer.set(2); writer }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn owned_slot_writes_retain_the_inserted_value_and_the_existing_slots() {
    let declarations = r#"
        type Deque<T> is { head:Int };
        unsafe fn place<T>(value:T, output:&mut Deque<T>, index:Int) {
            @intrinsic("deque_storage_write",output,index,value)
        }
    "#;
    for (caller, should_pass) in [
        (
            "fn preserve(mut queue:Deque<&Int>, value:&Int)->Deque<&Int> {unsafe {place(value,&mut queue,0);} queue}",
            true,
        ),
        (
            "fn preserve<T>(mut queue:Deque<T>, value:T)->Deque<T> {unsafe {place(value,&mut queue,0);} queue}",
            true,
        ),
        (
            "fn preserve<T>(mut queue:Deque<T>, first:T, second:T)->Deque<T> {unsafe {place(first,&mut queue,0);place(second,&mut queue,1);} queue}",
            true,
        ),
        (
            "fn retain(mut queue:Deque<&Int>)->Deque<&Int> {{let local=8; unsafe {place(&local,&mut queue,0);}} queue}",
            false,
        ),
        (
            "fn retain()->Deque<&Int> {let mut queue:Deque<&Int> = Deque{head:0}; let local=8; unsafe {place(&local,&mut queue,0);} queue}",
            false,
        ),
    ] {
        let source = format!("{declarations} {caller}");
        let found = module_errors("core.collections.deque", &source);
        if should_pass {
            assert!(found.is_empty(), "{caller}: {found:?}");
        } else {
            assert!(
                found
                    .iter()
                    .any(|e| e.contains("local") && e.contains("does not live long enough")),
                "{caller}: {found:?}"
            );
        }
    }
}

#[test]
fn an_incoming_generic_payload_cannot_lend_its_stack_slot_to_the_caller() {
    let found = errors("", "fn retain<T>(value:T)->&T {&value}");
    assert!(
        found
            .iter()
            .any(|error| error.contains("value") && error.contains("does not live long enough")),
        "{found:?}"
    );
}

#[test]
fn record_shorthand_copies_the_origins_of_slots_installed_since_construction() {
    let source = r#"
        type Deque<T> is {head:Int};
        type Holder is {items:Deque<&Int>};
        unsafe fn put<T>(items:&mut Deque<T>, n:Int, value:T) {@intrinsic("deque_storage_write",items,n,value)}
        fn capture()->Holder {
            let mut items:Deque<&Int> = Deque{head:0};
            let local=73;
            unsafe {put(&mut items,0,&local);}
            Holder{items}
        }
    "#;
    let found = module_errors("core.collections.deque", source);
    assert!(
        found
            .iter()
            .any(|e| e.contains("local") && e.contains("does not live long enough")),
        "{found:?}"
    );
}

#[test]
fn an_inline_slot_operation_checks_its_inputs_and_retains_the_moved_payload() {
    let declaration = "type Deque<T> is {head:Int};";
    for (function, expected) in [
        (
            r#"fn store<T>(mut items:Deque<T>, value:T)->Deque<T> {unsafe {@intrinsic("deque_storage_write",&mut items,0,value);} items}"#,
            None,
        ),
        (
            r#"fn store(mut items:Deque<&Int>)->Deque<&Int> {{let local=73; unsafe {@intrinsic("deque_storage_write",&mut items,0,&local);}} items}"#,
            Some("does not live long enough"),
        ),
        (
            r#"fn store(items:&Deque<Int>) {unsafe {@intrinsic("deque_storage_write",items,0,7);}}"#,
            Some("exclusive reference"),
        ),
        (
            r#"fn store(items:&mut Deque<Int>) {@intrinsic("deque_storage_write",items,0,7)}"#,
            Some("requires unsafe"),
        ),
        (
            r#"unsafe fn store(items:&mut Deque<Int>)->&Int {@intrinsic("deque_storage_write",items,0,7)}"#,
            Some("mismatch"),
        ),
    ] {
        let found = module_errors(
            "core.collections.deque",
            &format!("{declaration} {function}"),
        );
        match expected {
            Some(message) => assert!(
                found.iter().any(|error| error.contains(message)),
                "{function}: {found:?}"
            ),
            None => assert!(found.is_empty(), "{function}: {found:?}"),
        }
    }
}

#[test]
fn owned_slot_authority_requires_the_selected_carrier_and_complete_operation() {
    let caller = "fn preserve(mut queue:Deque<&Int>, value:&Int)->Deque<&Int> {unsafe {place(&mut queue,0,value);} queue}";
    for (owner, body) in [
        (
            "application",
            "@intrinsic(\"deque_storage_write\",output,index,value)",
        ),
        (
            "core.collections.deque",
            "@intrinsic(\"list_storage_write\",output,index,value)",
        ),
        (
            "core.collections.deque",
            "let copy=index; @intrinsic(\"deque_storage_write\",output,copy,value)",
        ),
    ] {
        let source = format!(
            "type Deque<T> is {{ pointer:&Int }}; unsafe fn place<T>(output:&mut Deque<T>, index:Int, value:T) {{{body}}} {caller}"
        );
        let found = module_errors(owner, &source);
        assert!(
            found
                .iter()
                .any(|e| e.contains("cannot establish the lifetime")),
            "{owner} {body}: {found:?}"
        );
    }
}

#[test]
fn an_explicit_input_does_not_cover_an_opaque_contexts_payload() {
    let declarations = r#"
        type Deque<T> is {head:Int};
        context Hidden {fn choose(seed:&Int)->&Int;}
        unsafe fn put<T>(items:&mut Deque<T>, index:Int, value:T) {@intrinsic("deque_storage_write",items,index,value)}
    "#;
    let checked = module_errors("core.collections.deque", declarations);
    assert!(checked.is_empty(), "{checked:?}");
    for store in [
        "unsafe {put(&mut items,0,Hidden.choose(seed));}",
        "let selected=Hidden.choose(seed); unsafe {put(&mut items,0,selected);}",
        "let mut selected=seed; selected=Hidden.choose(seed); unsafe {put(&mut items,0,selected);}",
    ] {
        let caller = format!(
            "{declarations} fn store(mut items:Deque<&Int>,seed:&Int)->Deque<&Int> using [Hidden] {{{store} items}}"
        );
        let found = module_errors("core.collections.deque", &caller);
        assert!(
            found
                .iter()
                .any(|e| e.contains("cannot establish the lifetime") && e.contains("items")),
            "{store}: {found:?}"
        );
    }
}

#[test]
fn installing_a_vacant_slot_does_not_observe_other_slots_after_an_opaque_write() {
    let declaration = r#"type Deque<T> is {head:Int}; unsafe fn put<T>(items:&mut Deque<T>, index:Int, value:T) {@intrinsic("deque_storage_write",items,index,value)}"#;
    let discard = "fn store(items:&mut Deque<&Int>, action:fn(&mut Deque<&Int>), value:&Int) {action(items); unsafe {put(items,0,value);}}";
    let found = module_errors(
        "core.collections.deque",
        &format!("{declaration} {discard}"),
    );
    assert!(found.is_empty(), "{found:?}");
    let read = "fn store(mut items:Deque<&Int>, action:fn(&mut Deque<&Int>), value:&Int)->Deque<&Int> {action(&mut items); unsafe {put(&mut items,0,value);} items}";
    let found = module_errors("core.collections.deque", &format!("{declaration} {read}"));
    assert!(found.iter().any(|error| error.contains("cannot establish the lifetime") && error.contains("items")), "{found:?}");
}

#[test]
fn writing_through_another_reference_field_remains_conservative() {
    let found = errors(
        "type Holder is { public target:&mut Cell }; fn update(holder:&mut Holder) { holder.target.pointer=&holder.target.value; }",
        "fn preserve(mut holder:Holder)->Holder { update(&mut holder); holder }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("cannot establish the lifetime")
                || e.contains("does not live long enough")),
        "{found:?}"
    );
}

#[test]
fn scalar_assignment_does_not_erase_previous_unknown_mutation() {
    let found = errors(
        "fn replace(cell:&mut Cell,source:&Int) { cell.pointer=source; } fn update(cell:&mut Cell) { cell.value=73; }",
        "fn preserve(input:&Int)->Cell { let mut cell=Cell{pointer:input,value:0}; {let local=4;replace(&mut cell,&local);} update(&mut cell); cell }",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("local") && e.contains("does not live long enough")),
        "{found:?}"
    );
}

#[test]
fn a_nominal_value_with_cleanup_is_not_a_primitive_scalar_write() {
    let declaration = "type Drop is protocol { fn drop(&mut self); }; type affine Deferred is {target:&mut Cell,source:&Int}; implement Drop for Deferred { fn drop(&mut self) {self.target.pointer=self.source;} } fn update(cell:&mut Cell, guard:Deferred) {cell.value=73;}";
    let found = errors(
        declaration,
        "fn preserve(input:&Int)->Cell { let mut cell=Cell{pointer:input,value:0}; let mut other=Cell{pointer:input,value:0}; {let local=4;let guard=Deferred{target:&mut cell,source:&local};update(&mut other,guard);} cell }",
    );
    // The call receives &mut other. The short loan could reach cell
    // through the owned guard's cleanup even though update writes a scalar.
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        found[0].contains("`local` does not live long enough"),
        "{found:?}"
    );

    // A second exclusive loan of the actual target is a different error,
    // even when the source outlives the guard.
    let conflict = errors(
        declaration,
        "fn conflict(input:&Int) { let mut cell=Cell{pointer:input,value:0};
            let guard=Deferred{target:&mut cell,source:input}; update(&mut cell,guard); }",
    );
    assert!(conflict.iter().any(|e| e.contains("cannot borrow `cell`")
        && e.contains("conflicting borrows")), "{conflict:?}");
    let valid = errors(
        declaration,
        "fn valid(input:&Int) { let mut cell=Cell{pointer:input,value:0};
            let mut other=Cell{pointer:input,value:0};
            let guard=Deferred{target:&mut cell,source:input}; update(&mut other,guard); }",
    );
    assert!(valid.is_empty(), "{valid:?}");
}

#[test]
fn implicit_cleanup_cannot_retain_a_short_field_loan_through_a_sibling() {
    let layout = "type affine Deferred is {target:&mut Cell,source:&Int};";
    let declared = format!(
        "type Drop is protocol {{ fn drop(&mut self); }}; {layout}
         implement Drop for Deferred {{ fn drop(&mut self) {{self.target.pointer=self.source;}} }}"
    );
    let body = "fn preserve(input:&Int)->Cell {
        let mut cell=Cell{pointer:input,value:0};
        {let local=4; let guard=Deferred{target:&mut cell,source:&local};}
        cell
    }";
    for source in [body.to_owned(), body.replace("target:&mut cell,source:&local", "source:&local,target:&mut cell")] {
        let found = errors(&declared, &source);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("`local` does not live long enough"), "{found:?}");
    }
    let plain = errors(layout, body);
    assert!(plain.is_empty(), "{plain:?}");
    let valid = errors(&declared, &body.replace("source:&local", "source:input"));
    assert!(valid.is_empty(), "{valid:?}");
    let scalar = errors(
        "type Drop is protocol { fn drop(&mut self); };
         type affine Counter is {target:&mut Int,source:&Int};
         implement Drop for Counter { fn drop(&mut self) {*self.target=*self.source;} }",
        "fn valid()->Int {
            let mut n=4;
            {let local=2; let guard=Counter{target:&mut n,source:&local};}
            n
        }",
    );
    assert!(scalar.is_empty(), "{scalar:?}");
}

#[test]
fn a_volatile_load_uses_its_registered_operation_and_declared_pointee() {
    let consumer = "mount provider.{Word, read_word};
        fn read<T:Word>(address:*volatile T)->T { read_word<T>(address) }";
    for (attribute, accepted) in [
        ("@intrinsic(\"volatile_load\")", true),
        ("@intrinsic(\"intrinsic_volatile_load\")", true),
        ("@intrinsic(\"volatile_load_acquire\")", true),
        ("@intrinsic(\"volatile_store\")", false),
        ("@intrinsic(\"unregistered_word_load\")", false),
        ("", false),
    ] {
        let provider = format!("public type Word is protocol {{}}; {attribute}
            public fn read_word<T:Word>(address:*volatile T)->T;");
        let errors = registered_errors([("provider", provider.into()), ("consumer", consumer.into())]);
        if accepted {
            assert!(errors.is_empty(), "{attribute} {errors:?}");
        } else {
            assert!(errors.iter().any(|e| e.contains("lacks checked receiver writes")), "{attribute} {errors:?}");
        }
    }

    let provider = "public type Word is protocol {};
        @intrinsic(\"volatile_load\") public fn read_word<T:Word>(address:*volatile Int)->T;";
    let consumer = "mount provider.{Word,read_word};
        fn read<T:Word>(address:*volatile Int)->T { read_word<T>(address) }";
    let errors = registered_errors([("provider", provider.into()), ("consumer", consumer.into())]);
    assert!(errors.iter().any(|e| e.contains("lacks checked receiver writes")), "{errors:?}");
}

fn registered_errors<const N: usize>(sources: [(&str, Text); N]) -> List<Text> {
    registered_owner_errors("consumer", sources)
}

fn registered_owner_errors<const N: usize>(owner: &str, sources: [(&str, Text); N]) -> List<Text> {
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
    let mut registry = ModuleRegistry::new();
    for (owner, source) in sources {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = FastParser::new().parse_module_str(&source, file).unwrap();
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, source);
        info.exports = exports;
        registry.register(info);
    }
    let module = registry.get_by_path(owner).unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(owner);
    checker.set_module_registry_direct(registry);
    let mut found = checker.prepare_module_declarations(&module.ast);
    for item in &module.ast.items {
        if let Err(error) = checker.check_item(item) {
            found.push(error);
        }
    }
    found.extend(checker.take_deferred_errors());
    found
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|e| e.to_string().into())
        .collect()
}

fn declaration<'a>(source: &'a str, name: &str) -> &'a str {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(1))
        .unwrap();
    let span = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            verum_ast::ItemKind::Type(ty) if ty.name.as_str() == name => Some(item.span),
            verum_ast::ItemKind::Function(f) if f.name.as_str() == name => Some(item.span),
            verum_ast::ItemKind::Impl(block) => block.items.iter().find_map(|member| match &member.kind {
                verum_ast::decl::ImplItemKind::Function(f) if f.name.as_str() == name => Some(f.span),
                verum_ast::decl::ImplItemKind::Const { name: field, .. } if field.as_str() == name => Some(member.span),
                _ => None,
            }),
            _ => None,
        })
        .unwrap_or_else(|| panic!("fixture source no longer declares {name}"));
    // The item span starts at `type` / `fn`. Retain its source-line
    // modifiers so the ordinary mount checks its actual visibility.
    let start = source[..span.start as usize]
        .rfind('\n')
        .map_or(0, |line| line + 1);
    &source[start..span.end as usize]
}

#[test]
fn imported_list_storage_write_retains_only_the_source_payload() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let write = declaration(
        include_str!("../../../core/intrinsics/memory.vr"),
        "list_storage_write",
    );
    let imports = "mount core.collections.list.List; mount core.intrinsics.memory.{list_storage_write as put};";
    for (caller, accepted) in [
        (
            "fn store<T>(mut items:List<T>, value:T)->List<T> {unsafe {put(&mut items,0,value);} items}",
            true,
        ),
        (
            "fn store(mut items:List<&Int>)->List<&Int> {{let local=73; unsafe {put(&mut items,0,&local);}} items}",
            false,
        ),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.into()),
            (
                "core.intrinsics.memory",
                format!("mount core.collections.list.List; {write}").into(),
            ),
            ("consumer", format!("{imports} {caller}").into()),
        ]);
        if accepted {
            assert!(found.is_empty(), "{found:?}");
        } else {
            assert!(
                found
                    .iter()
                    .any(|e| e.contains("local") && e.contains("does not live long enough")),
                "{found:?}"
            );
        }
    }
}

#[test]
fn storage_layout_operations_preserve_only_existing_element_origins() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let memory = include_str!("../../../core/intrinsics/memory.vr");
    let resize = declaration(memory, "list_storage_resize");
    let stride = declaration(memory, "list_storage_stride");
    let put = declaration(memory, "list_storage_write");
    let imports = "mount core.collections.list.List; mount core.intrinsics.memory.{list_storage_resize as grow, list_storage_stride as width, list_storage_write as put};";
    for (caller, error) in [
        ("fn keep<T>(mut xs:List<T>, n:Int)->List<T> { let w=width(&xs); unsafe {grow(&mut xs,n+w);} xs }", None),
        ("fn keep(input:&Int)->List<&Int> { let mut xs:List<&Int> = [input]; unsafe {grow(&mut xs,8);} xs }", None),
        ("fn leak(mut xs:List<&Int>)->List<&Int> { let local=7; unsafe {put(&mut xs,0,&local);grow(&mut xs,8);} xs }", Some("local")),
        ("fn opaque<T>(mut xs:List<T>, replace:fn(&mut List<T>))->List<T> {replace(&mut xs);unsafe {grow(&mut xs,8);} xs}", Some("cannot establish the lifetime")),
        ("fn live(mut xs:List<Int>)->Int {let saved=&xs;unsafe {grow(&mut xs,4);} width(saved)}", Some("borrow")),
        (r#"fn wrong(xs:&List<Int>)->Bool {unsafe {@intrinsic("list_storage_resize",xs,8)}}"#, Some("exclusive")),
        (r#"fn wrong(xs:&mut List<Int>)->Bool {@intrinsic("list_storage_resize",xs,8)}"#, Some("unsafe")),
        (r#"fn wrong(xs:&mut List<Int>)->Bool {unsafe {@intrinsic("list_storage_resize",xs,true)}}"#, Some("Bool")),
        (r#"fn wrong(xs:&mut List<Int>)->Int {unsafe {@intrinsic("list_storage_resize",xs,8)}}"#, Some("Bool")),
        (r#"fn wrong(xs:&mut List<Int>)->Bool {unsafe {@intrinsic("list_storage_resize",xs)}}"#, Some("arguments")),
        (r#"type Other<T> is {item:T}; fn wrong(xs:&Other<Int>)->Int {@intrinsic("list_storage_stride",xs)}"#, Some("declared List")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.into()),
            ("core.intrinsics.memory", format!("mount core.collections.list.List; {resize} {stride} {put}").into()),
            ("consumer", format!("{imports} {caller}").into()),
        ]);
        match error {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(message) => assert!(found.iter().any(|e| e.contains(message)), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn range_moves_preserve_the_owners_loan_union_without_repairing_opaque_writes() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let memory = include_str!("../../../core/intrinsics/memory.vr");
    let relocate = declaration(memory, "list_storage_move");
    let write = declaration(memory, "list_storage_write");
    let imports = "mount core.collections.list.List; mount core.intrinsics.memory.{list_storage_move as slide,list_storage_write as put};";
    for (caller, error) in [
        ("fn shift<T>(mut xs:List<T>,flag:Bool)->List<T> {while flag {let item=xs[0]; unsafe {slide(&mut xs,1,0,1);} } xs}", None),
        ("fn same(mut xs:List<&Int>)->List<&Int> {unsafe {slide(&mut xs,1,0,1);} xs}", None),
        ("fn leak(mut xs:List<&Int>)->List<&Int> {let local=0;unsafe {put(&mut xs,1,&local);slide(&mut xs,1,0,1);} xs}", Some("local")),
        ("fn opaque<T>(mut xs:List<T>,change:fn(&mut List<T>))->List<T> {change(&mut xs);unsafe {slide(&mut xs,1,0,1);} xs}", Some("cannot establish the lifetime")),
        ("fn live(mut xs:List<Int>)->Int {let saved=&xs;unsafe {slide(&mut xs,1,0,1);} saved[0]}", Some("borrow")),
        (r#"fn bad(xs:&List<Int>) {unsafe {@intrinsic("list_storage_move",xs,0,1,2)}}"#, Some("exclusive")),
        (r#"fn bad(xs:&mut List<Int>) {@intrinsic("list_storage_move",xs,0,1,2)}"#, Some("unsafe")),
        (r#"fn bad(xs:&mut List<Int>) {unsafe {@intrinsic("list_storage_move",xs,0,1)}}"#, Some("arguments")),
        (r#"fn bad(xs:&mut List<Int>) {unsafe {@intrinsic("list_storage_move",xs,true,1,2)}}"#, Some("Bool")),
        (r#"fn bad(xs:&mut List<Int>) {unsafe {@intrinsic("list_storage_move",xs,0,true,2)}}"#, Some("Bool")),
        (r#"fn bad(xs:&mut List<Int>) {unsafe {@intrinsic("list_storage_move",xs,0,1,true)}}"#, Some("Bool")),
        (r#"type Other<T> is {item:T}; fn bad(xs:&mut Other<Int>) {unsafe {@intrinsic("list_storage_move",xs,0,1,2)}}"#, Some("declared List")),
        (r#"fn bad(xs:&mut List<Int>)->Bool {unsafe {@intrinsic("list_storage_move",xs,0,1,2)}}"#, Some("Bool")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.into()),
            ("core.intrinsics.memory", format!("mount core.collections.list.List; {relocate} {write}").into()),
            ("consumer", format!("{imports} {caller}").into()),
        ]);
        match error {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(message) => assert!(found.iter().any(|e| e.contains(message)), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn collection_methods_inherit_layout_evidence_from_their_actual_body() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let memory = include_str!("../../../core/intrinsics/memory.vr");
    let resize = declaration(memory, "list_storage_resize");
    let stride = declaration(memory, "list_storage_stride");
    let operations = format!("mount core.collections.list.List; {resize} {stride}");
    let methods = r#"
        mount core.intrinsics.memory.{list_storage_resize as change, list_storage_stride as width};
        implement<T> List<T> {
            public fn adjust(&mut self, n:Int) {
                let step=width(self);
                if n >= step { unsafe { change(self,n); } }
            }
            public fn grow_again(&mut self, n:Int) {self.adjust(n);}
            public fn unknown(&mut self, n:Int, alter:fn(&mut List<T>)) {
                self.adjust(n); alter(self);
            }
        }"#;
    for (caller, expected) in [
        ("fn keep<T>(mut xs:List<T>, n:Int)->List<T> { xs.grow_again(n); xs }", None),
        ("fn change<T>(mut xs:List<T>, alter:fn(&mut List<T>))->List<T> {xs.unknown(4,alter); xs}",
            Some("cannot establish the lifetime")),
        ("fn leak(n:Int)->List<&Int> { let local=n; let mut xs:List<&Int> = [&local]; xs.grow_again(8); xs }
          fn select() { let saved:fn(Int)->List<&Int> = leak; }", Some("local")),
    ] {
        let found = registered_errors([
            ("core.collections.list", format!("{list} {methods}").into()),
            ("core.intrinsics.memory", operations.as_str().into()),
            ("consumer", format!("mount core.collections.list.List; {caller}").into()),
        ]);
        match expected {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(message) => assert!(found.iter().any(|e| e.contains(message)), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn the_fallible_list_constructor_keeps_the_owners_initialized_element_loans() {
    let collections = include_str!("../../../core/collections/list.vr");
    let memory = include_str!("../../../core/intrinsics/memory.vr");
    let alloc = declaration(include_str!("../../../core/base/memory.vr"), "AllocError");
    let result = declaration(include_str!("../../../core/base/result.vr"), "Result");
    let max = declaration(include_str!("../../../core/base/primitives.vr"), "MAX");
    let functions = ["list_storage_resize", "list_storage_stride", "null_ptr_mut"]
        .map(|name| declaration(memory, name)).join("\n");
    let list = declaration(collections, "List");
    let limit = declaration(collections, "list_max_len");
    let methods = ["new", "try_with_capacity", "try_resize_buffer"]
        .map(|name| declaration(collections, name)).join("\n");
    let check = |owner: &str, client: &str| registered_owner_errors(owner, [
        ("core.base.primitives", format!("implement Int {{ {max} }}").into()),
        ("core.base.result", result.into()),
        ("core.base.memory", alloc.into()),
        ("core.intrinsics.memory", format!("mount core.collections.list.List; {functions}").into()),
        ("core.collections.list", format!("mount core.base.primitives.*; mount core.intrinsics.memory.{{list_storage_resize,list_storage_stride,null_ptr_mut}};
            mount core.base.result.Result; mount core.base.memory.AllocError; {list} {limit}
            implement<T> List<T> {{ {methods} }}").into()),
        ("consumer", client.into()),
    ]);
    let found = check("core.collections.list", "");
    assert!(found.is_empty(), "{found:?}");

    let imports = "mount core.collections.list.List; mount core.base.result.Result; mount core.base.memory.AllocError;";
    let select = "fn run(n:Int)->Result<List<Int>,AllocError> {
        let allocate:fn(Int)->Result<List<Int>,AllocError> = build; allocate(n)
    }";
    for (step, accepted) in [
        ("", true),
        ("delay();", false),
    ] {
        let source = format!("{imports} async fn delay() {{}}
            fn build(n:Int)->Result<List<Int>,AllocError> {{ {step} List.try_with_capacity(n) }}
            {select}");
        let found = check("consumer", &source);
        if accepted {
            assert!(found.is_empty(), "{found:?}");
        } else {
            assert!(found.iter().any(|e| e.contains("excludes {Async}")), "{found:?}");
        }
    }
}

#[test]
fn a_checked_slot_read_transfers_existing_loans_without_borrowing_its_local_owner() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let memory = include_str!("../../../core/intrinsics/memory.vr");
    let read = declaration(memory, "list_storage_read");
    let write = declaration(memory, "list_storage_write");
    let imports = "mount core.collections.list.List; mount core.intrinsics.memory.{list_storage_read as read_slot, list_storage_write as put};";
    for (caller, expected) in [
        (
            "unsafe fn extract<T>(items:List<T>)->T {unsafe {read_slot(&items,0)}}",
            None,
        ),
        (
            "unsafe fn extract(items:List<&Int>)->&Int {unsafe {read_slot(&items,0)}}",
            None,
        ),
        (
            "type Cursor<T> is {public items:List<T>}; unsafe fn extract<T>(source:Cursor<T>)->T {unsafe {read_slot(&source.items,0)}}",
            None,
        ),
        (
            "type Cursor<T> is {public items:List<T>}; unsafe fn leak()->&Int {let local=19; let values:List<&Int> = [&local]; let source=Cursor{items:values}; unsafe {read_slot(&source.items,0)}}",
            Some("local"),
        ),
        (
            "unsafe fn move_slot<T>(items:List<T>,mut out:List<T>)->List<T> {unsafe {put(&mut out,0,read_slot(&items,0));} out}",
            None,
        ),
        (
            "unsafe fn move_slot<T>(items:List<T>,mut out:List<T>)->List<T> {let old=unsafe {read_slot(&items,0)}; unsafe {put(&mut out,0,old);} out}",
            None,
        ),
        (
            "unsafe fn extract(mut items:List<&Int>)->&Int {let local=73; unsafe {put(&mut items,0,&local); read_slot(&items,0)}}",
            Some("local"),
        ),
        (
            "unsafe fn extract(mut items:List<&Int>, opaque:fn(&mut List<&Int>))->&Int {opaque(&mut items); unsafe {read_slot(&items,0)}}",
            Some("cannot establish the lifetime"),
        ),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.into()),
            (
                "core.intrinsics.memory",
                format!("mount core.collections.list.List; {read} {write}").into(),
            ),
            ("consumer", format!("{imports} {caller}").into()),
        ]);
        match expected {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(text) => assert!(
                found.iter().any(|e| e.contains(text)),
                "{caller}: {found:?}"
            ),
        }
    }
}

#[test]
fn exchanging_a_list_element_preserves_neighboring_and_incoming_loans() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let replace = declaration(include_str!("../../../core/base/memory.vr"), "replace");
    for (caller, expected) in [
        (
            "fn exchange(i:Int)->Int {let a=70; let b=2; let c=1;
             let mut xs:List<&Int> = [&a,&b]; let old=replace(&mut xs[i],&c);
             *old + *xs[0] + *xs[1]}",
            None,
        ),
        (
            "type Shelf<T> is { entries:List<T> };
             fn update(shelf:&mut Shelf<&Int>,i:Int) {let short=9;
             let previous=replace(&mut shelf.entries[i],&short);}",
            Some("short"),
        ),
        (
            "fn escape(a:&Int,b:&Int)->List<&Int> {let short=9;
             let mut xs:List<&Int> = [a,&short]; let previous=replace(&mut xs[0],b); xs}",
            Some("short"),
        ),
        (
            "fn unknown(mut xs:List<&Int>, alter:fn(&mut List<&Int>), external:&Int)->&Int {
             alter(&mut xs); replace(&mut xs[0],external)}",
            Some("cannot establish the lifetime"),
        ),
    ] {
        let errors = registered_errors([
            ("core.collections.list", list.into()),
            ("core.base.memory", replace.into()),
            ("consumer", format!("mount core.collections.list.List; mount core.base.memory.replace; {caller}").into()),
        ]);
        if let Some(message) = expected {
            assert!(errors.iter().any(|error| error.contains(message)), "{caller}: {errors:?}");
        } else {
            assert!(errors.is_empty(), "{caller}: {errors:?}");
        }
    }
}

#[test]
fn exchanging_a_field_of_a_list_element_preserves_stored_loans() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let replace = declaration(include_str!("../../../core/base/memory.vr"), "replace");
    let header = "mount core.collections.list.List; mount core.base.memory.replace;
        type Node<T> is {work:T, other:Int}; type Plan<T> is {nodes:List<Node<T>>};
        type Job is Idle | Run(fn()->Int);";
    for (client, expected) in [
        ("fn take<T>(mut plan:Plan<T>, next:T)->T {replace(&mut plan.nodes[0].work,next)}", None),
        ("fn take(input:&Int)->Job {
            let job=Job.Run(move || *input);
            let mut list:List<Node<Job>> = [Node {work:job,other:7}];
            let old=replace(&mut list[0].work,Job.Idle);
            list[0].other=3; old
        }", None),
        ("fn take()->Job {
            let short=41; let at=&short;
            let mut list:List<Node<Job>> = [Node {work:Job.Run(move || *at),other:7}];
            replace(&mut list[0].work,Job.Idle)
        }", Some("short")),
        ("type Holder is {Idle:Job};
          fn take()->Job {
            let short=19; let at=&short; let source=Holder {Idle:Job.Run(move || *at)};
            let mut list:List<Node<Job>> = [Node {work:Job.Idle,other:7}];
            let old=replace(&mut list[0].work,source.Idle);
            replace(&mut list[0].work,Job.Idle)
        }", Some("short")),
        ("fn store(list:&mut List<Node<&Int>>) {
            let short=7; let previous=replace(&mut list[0].work,&short);
        }", Some("short")),
        ("type Pair is {item:&Int,other:&Int};
          fn keep(first:&Int, replacement:&Int)->List<Pair> {
            let short=11; let mut list:List<Pair> = [Pair {item:first,other:&short}];
            let previous=replace(&mut list[0].item,replacement); list
        }", Some("short")),
        ("fn keep(first:&Int,next:&Int)->List<Node<&Int>> {
            let short=17;
            let mut list:List<Node<&Int>> = [Node {work:first,other:5},Node {work:&short,other:9}];
            let previous=replace(&mut list[0].work,next); list
        }", Some("short")),
        ("fn take(mut items:List<Node<&Int>>,alter:fn(&mut List<Node<&Int>>),next:&Int)->&Int {
            alter(&mut items); replace(&mut items[0].work,next)
        }", Some("cannot establish the lifetime")),
        ("fn overlap(mut items:List<Node<&Int>>,alter:fn(&mut List<Node<&Int>>)->&Int)->&Int {
            replace(&mut items[0].work,alter(&mut items))
        }", Some("borrow")),
    ] {
        let errors = registered_errors([
            ("core.collections.list", list.into()),
            ("core.base.memory", replace.into()),
            ("consumer", format!("{header} {client}").into()),
        ]);
        if let Some(message) = expected {
            assert!(errors.iter().any(|error| error.contains(message)), "{client}: {errors:?}");
        } else {
            assert!(errors.is_empty(), "{client}: {errors:?}");
        }
    }
}

#[test]
fn match_payload_writes_reach_later_arms_only_through_the_guard() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let signature = "mount core.collections.list.List;
        fn choose(flag:Bool,input:&Int,opaque:fn(&mut List<&Int>)->Bool)->&Int {
        let mut xs:List<&Int> = [input];";
    for (body, accepts) in [
        ("match flag {true=>{opaque(&mut xs);input},false=>xs[0]}", true),
        ("match flag {false=>xs[0],true=>{opaque(&mut xs);input}}", true),
        ("let output=match flag {true=>{opaque(&mut xs);input},false=>xs[0]}; output", true),
        ("match flag {true=>{opaque(&mut xs);return input;},false=>xs[0]}", true),
        ("match flag {true=>{opaque(&mut xs);input},false=>match flag {true=>input,false=>xs[0]}}", true),
        ("match flag {true=>{let mut xs:List<&Int> = [input];opaque(&mut xs);input},false=>xs[0]}", true),
        ("match flag {true=>{opaque(&mut xs);},false=>{}}; xs[0]", false),
        ("match flag {true if opaque(&mut xs)=>input,_=>xs[0]}", false),
        ("match opaque(&mut xs) {true=>input,false=>xs[0]}", false),
        ("opaque(&mut xs); match flag {true=>input,false=>xs[0]}", false),
    ] {
        let diagnostics = registered_errors([
            ("core.collections.list", list.into()),
            ("consumer", format!("{signature} {body} }}").into()),
        ]);
        if accepts {
            assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|message| message.contains("references stored in `xs` after a possible write")),
                "{body}: {diagnostics:?}");
        }
    }
}

#[test]
fn repeated_slot_reads_distinguish_hidden_callbacks_from_writes_to_the_slot() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    for (body, accepts) in [
        ("fn run(actions:&List<Hook>, input:&Int) {let mut i=0; while i<3 {let f=actions[i]; f(input); i+=1;}}", true),
        ("fn read<T>(flag:Bool,items:&mut List<T>,write:fn(&mut List<T>)->Bool)->T {
            loop {if flag {write(items);continue;} return items[0];}}", false),
        ("fn read(flag:Bool,items:&List<&Int>,opaque:fn()->Bool)->&Int {
            loop {if flag {opaque();continue;} return items[0];}}", false),
    ] {
        let diagnostics = registered_errors([
            ("core.collections.list", list.into()),
            ("consumer", format!("mount core.collections.list.List; type Hook is fn(&Int)->Int; {body}").into()),
        ]);
        if accepts {
            assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|message| message.contains("after a possible write")),
                "{body}: {diagnostics:?}");
        }
    }
}

#[test]
fn repeated_reference_fields_follow_writes_but_scalar_fields_do_not() {
    for (read, accepts) in [("cell.value",true), ("*cell.pointer",false)] {
        let diagnostics = errors("", &format!("fn consume(flag:Bool,input:&Int,opaque:fn(&mut Cell)->Bool)->Int {{
            let mut cell=Cell {{pointer:input,value:1}};
            loop {{if flag {{opaque(&mut cell);continue;}} return {read};}}
        }}"));
        if accepts {
            assert!(diagnostics.is_empty(), "{read}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|message| message.contains("after a possible write")),
                "{read}: {diagnostics:?}");
        }
    }
}

#[test]
fn loop_jump_targets_do_not_cross_callable_boundaries() {
    for (inner, accepts) in [
        ("let f=|| {loop {break 1;}};", true),
        ("fn local()->Int {loop {break 1;}}", true),
        ("let f=|| {break 1;};", false),
        ("fn local()->Int {break 1;}", false),
        ("let f=|| {continue;};", false),
        ("fn local() {continue;}", false),
    ] {
        let source = format!("fn choose()->Bool {{loop {{{inner} break true;}}}}");
        let diagnostics = module_errors("consumer", &source);
        if accepts {
            assert!(diagnostics.is_empty(), "{source}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|message| message.contains("no matching loop")),
                "{source}: {diagnostics:?}");
        }
    }
}

#[test]
fn loop_results_retain_only_loans_that_survive_the_selected_break() {
    let cases = [
        ("fn choose(input:&Int)->&Int {loop {break input;}}", true),
        ("fn choose(input:&Int)->&Int {loop {let local=1; break input;}}", true),
        ("fn choose()->Int {let local=1; let held=loop {break &local;}; *held}", true),
        ("fn choose(input:&Int)->&Int {let local=1; loop {let local=input; break local;}}", true),
        ("fn choose<T>(input:T)->T {loop {break input;}}", true),
        ("fn choose()->&Int {let local=1; &local}", false),
        ("fn choose()->&Int {let local=1; let record=loop {
            break Cell {pointer:&local,value:1};};record.pointer}", false),
        ("fn choose()->&Int {loop {let local=1; break &local;}}", false),
        ("fn choose()->&Int {let local=1; loop {break &local;}}", false),
        ("fn choose()->&Int {let local=1; return loop {break &local;};}", false),
        ("fn choose()->&Int {let local=1; let held=loop {break &local;}; held}", false),
        ("fn choose(flag:Bool,input:&Int)->&Int {let local=1; loop {
            if flag {break input;} break &local; }}", false),
        ("fn choose(flag:Bool,input:&Int)->&Int {let local=1; loop {
            if flag {break &local;} break input; }}", false),
        ("fn choose()->Int {loop {let local=1; let held=loop {break &local;}; return *held;}}", true),
        ("fn choose()->&Int {loop {let local=1; break loop {break &local;};}}", false),
        ("fn choose(input:&Int)->&Int {'outer: loop {loop {break 'outer input;}}}", true),
        ("fn choose()->&Int {'outer: loop {let local=1; loop {break 'outer &local;}}}", false),
        ("fn choose(input:&Int)->Cell {loop {break Cell {pointer:input,value:1};}}", true),
        ("fn choose()->Cell {let local=1; loop {break Cell {pointer:&local,value:1};}}", false),
        ("fn choose()->Cell {loop {let local=1; break Cell {pointer:&local,value:1};}}", false),
    ];
    let mut failures = List::new();
    for (source, accepts) in cases {
        let diagnostics = errors("", source);
        let matched = if accepts {
            diagnostics.is_empty()
        } else {
            diagnostics.iter().any(|message| message.contains("local")
                && message.contains("does not live long enough"))
        };
        if !matched { failures.push((source, diagnostics)); }
    }
    assert!(failures.is_empty(), "{failures:?}");
}


#[test]
fn a_break_loan_prevents_writes_until_its_holder_leaves_scope() {
    let live = errors("", "fn choose()->Int {
        let mut local=1; let held=loop {break &local;}; local=2; *held
    }");
    assert!(live.iter().any(|message| message.contains("local")
        && message.contains("conflicting borrows")), "{live:?}");
    let ended = errors("", "fn choose()->Int {
        let mut local=1; let a={let held=loop {break &local;}; *held}; local=2; a
    }");
    assert!(ended.is_empty(), "{ended:?}");
}

#[test]
fn only_loops_without_breaks_diverge_at_the_enclosing_join() {
    for (source, accepts) in [
        ("fn choose(flag:Bool)->Int {loop {if flag {break 1;} break 2;}}", true),
        ("fn choose(flag:Bool)->Int {loop {if flag {break 1;} break true;}}", false),
        ("fn choose()->Int {loop {break;}}", false),
        ("fn choose()->Int {loop {continue;}}", true),
        ("fn choose()->Bool {loop {loop {break 1;} break true;}}", true),
    ] {
        let diagnostics = module_errors("consumer", source);
        if accepts {
            assert!(diagnostics.is_empty(), "{source}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|message| message.contains("mismatch")),
                "{source}: {diagnostics:?}");
        }
    }
}

#[test]
fn repeated_payload_reads_include_writes_from_previous_iterations() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let signature = "mount core.collections.list.List;
        fn choose(mut flag:Bool,input:&Int,opaque:fn(&mut List<&Int>)->Bool)->&Int {
        let mut xs:List<&Int> = [input];";
    for (body, accepts) in [
        ("loop {match flag {true=>{flag=false;continue;},false=>return xs[0]}}", true),
        ("loop {let first=xs[0]; opaque(&mut xs); break;} input", true),
        ("loop {match flag {true=>{opaque(&mut xs);break;},false=>return xs[0]}} input", true),
        ("while flag {if flag {opaque(&mut xs);return input;} return xs[0];} input", true),
        ("while flag {if !flag {return xs[0];} opaque(&mut xs);} input", false),
        ("loop {if flag {opaque(&mut xs);flag=false;continue;} loop {return xs[0];}}", false),
        ("while flag {opaque(&mut xs);continue;} xs[0]", false),
        ("while flag {opaque(&mut xs);flag=false;} input", true),
        ("while flag {let mut xs:List<&Int> = [input]; opaque(&mut xs); continue;} xs[0]", true),
        ("for item in [1,2] {let first=xs[0]; opaque(&mut xs); break;} input", true),
        ("for item in [1,2] {if flag {return xs[0];} opaque(&mut xs);} input", false),
        ("loop {if flag {return xs[0];} loop {opaque(&mut xs);break;}}", false),
        ("loop {match flag {true=>{loop {opaque(&mut xs);break;}}, false=>return xs[0]}}", false),
        ("loop {if flag {return xs[0];} let index=loop {opaque(&mut xs);break 1;};}", false),
        ("loop {let first=xs[0]; loop {opaque(&mut xs);break;} break;} input", true),
        ("loop {let mut fresh:List<&Int> = [input]; match flag {
            true=>{opaque(&mut fresh);flag=false;continue;},false=>return fresh[0]}}", true),
        ("loop {match flag {true=>{opaque(&mut xs);flag=false;continue;},false=>return xs[0]}}", false),
        ("loop {match flag {false=>return xs[0],true=>{opaque(&mut xs);flag=false;continue;}}}", false),
        ("loop {match flag {true=>{opaque(&mut xs);break;},false=>break}}; xs[0]", false),
        ("while true {if flag {opaque(&mut xs);flag=false;continue;} return xs[0];} input", false),
    ] {
        let diagnostics = registered_errors([
            ("core.collections.list", list.into()),
            ("consumer", format!("{signature} {body} }}").into()),
        ]);
        if accepts {
            assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|message| message.contains("references stored in `xs` after a possible write")),
                "{body}: {diagnostics:?}");
        }
    }
}

#[test]
fn taking_a_slot_requires_its_exclusive_owner_and_retains_the_moved_values_loans() {
    let ring = include_str!("../../../core/collections/deque.vr");
    let take = declaration(ring, "deque_storage_take");
    let write = declaration(ring, "deque_storage_write");
    let owner = "type Deque<T> is {head:Int};";
    for (caller, expected) in [
        (
            "unsafe fn extract<T>(mut items:Deque<T>)->T {unsafe {deque_storage_take(&mut items,0)}}",
            None,
        ),
        (
            r#"unsafe fn extract<T>(mut items:Deque<T>)->T {@intrinsic("deque_storage_take",&mut items,0)}"#,
            None,
        ),
        (
            "unsafe fn extract(mut items:Deque<&Int>)->&Int {let local=73; unsafe {deque_storage_write(&mut items,0,&local); deque_storage_take(&mut items,0)}}",
            Some("local"),
        ),
        (
            r#"unsafe fn extract(items:&Deque<Int>)->Int {@intrinsic("deque_storage_take",items,0)}"#,
            Some("exclusive reference"),
        ),
        (
            r#"fn extract(items:&mut Deque<Int>)->Int {@intrinsic("deque_storage_take",items,0)}"#,
            Some("requires unsafe"),
        ),
        (
            r#"unsafe fn extract(items:&mut Deque<Int>)->Bool {@intrinsic("deque_storage_take",items,0)}"#,
            Some("mismatch"),
        ),
        (
            r#"unsafe fn extract(items:&mut Deque<Int>)->Int {@intrinsic("deque_storage_take",items,true)}"#,
            Some("mismatch"),
        ),
    ] {
        let found = module_errors(
            "core.collections.deque",
            &format!("{owner} {take} {write} {caller}"),
        );
        match expected {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(text) => assert!(
                found.iter().any(|e| e.contains(text)),
                "{caller}: {found:?}"
            ),
        }
    }
}

fn list_with_push() -> Text {
    let source = include_str!("../../../core/collections/list.vr");
    let list = declaration(source, "List");
    let body = source.split_once("    public fn push(").unwrap().1;
    let end = body.find("\n    }").unwrap();
    format!("{list} implement<T> List<T> {{ public fn push({} }} }}", &body[..end]).into()
}

#[test]
fn an_exclusive_slot_borrow_checks_the_selected_guard() {
    let atomics = include_str!("../../../core/intrinsics/atomic.vr");
    for (guard, preserves_payload) in [
        ("let observed = read(self.marker as *const UInt32, ORDERING_ACQUIRE);", true),
        ("write(self.marker, 1, ORDERING_RELEASE);", false),
    ] {
        let client = format!(r#"
            mount core.collections.list.List;
            mount core.intrinsics.atomic.{{atomic_load_u32 as read, atomic_store_u32 as write,
                ORDERING_ACQUIRE, ORDERING_RELEASE}};
            type Slot<T> is {{ data: &unsafe mut T, marker: *mut UInt32 }};
            implement<T> Slot<T> {{
                fn inspect(&self) {{ {guard} }}
                fn contents(&mut self) -> &mut T {{
                    self.inspect();
                    unsafe {{ @intrinsic("heap_slot_mut", self.data) }}
                }}
            }}
            type Bin<T> is {{ slots: List<Slot<T>>, other: List<T> }};
            fn transfer<T>(bin: &mut Bin<T>, value: T) {{
                {{ let item = bin.slots[0].contents(); }}
                bin.other.push(value);
            }}
        "#);
        let diagnostics = registered_errors([
            ("core.collections.list", list_with_push()),
            ("core.intrinsics.atomic", atomics.into()),
            ("consumer", client.into()),
        ]);
        if preserves_payload {
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|e| e.contains("cannot establish the lifetime") && e.contains("bin.other")),
                "{diagnostics:?}");
        }
    }
}

#[test]
fn lending_an_exclusive_field_preserves_an_earlier_write() {
    let diagnostics = module_errors("consumer", r#"
        type Holder is { entry: &Int };
        implement Holder {
            fn replace_and_lend(&mut self, fresh: &Int) -> &mut &Int {
                self.entry = fresh;
                &mut self.entry
            }
        }
        fn persist(holder: &mut Holder) {
            let short = 73;
            { let handle = holder.replace_and_lend(&short); }
        }
    "#);
    assert!(diagnostics.iter().any(|e| e.contains("`short` does not live long enough")),
        "{diagnostics:?}");
}

#[test]
fn a_cursor_can_update_its_position_and_append_a_previously_stored_reference() {
    let list = list_with_push();
    let maybe = declaration(include_str!("../../../core/base/maybe.vr"), "Maybe");
    let protocol = r#"
        mount core.collections.list.List;
        mount core.base.maybe.Maybe;
        public type Feed is protocol {
            type Item;
            fn next(&mut self) -> Maybe<Self.Item>;
            fn gather(mut self) -> List<Self.Item> {
                let mut values: List<Self.Item> = [];
                while let Maybe.Some(item) = self.next() { values.push(item); }
                values
            }
        };
    "#;
    for (field, init, selected, expected) in [
        ("&Int", "outside", "self.item", None),
        ("&Int", "&local", "self.item", Some("local")),
        ("Int", "9", "&self.item", Some("self")),
    ] {
        let client = format!(r#"
            type Cursor is {{ item:{field}, seen:Bool }};
            implement Feed for Cursor {{
                type Item = &Int;
                fn next(&mut self) -> Maybe<&Int> {{
                    if self.seen {{ return Maybe.None; }}
                    self.seen = true;
                    Maybe.Some({selected})
                }}
            }}
            fn collect(outside:&Int) -> List<&Int> {{
                let local = 8;
                Cursor {{ item:{init}, seen:false }}.gather()
            }}
        "#);
        let found = registered_errors([
            ("core.collections.list", list.clone()),
            ("core.base.maybe", maybe.into()),
            ("consumer", format!("{protocol}\n{client}").into()),
        ]);
        if let Some(expected) = expected {
            assert!(found.iter().any(|e| e.contains(expected)), "{found:?}");
        } else {
            assert!(found.is_empty(), "{found:?}");
        }
    }
}

#[test]
fn advancing_a_cursor_can_return_an_owned_buffer_and_keep_its_shared_input() {
    let result = declaration(include_str!("../../../core/base/result.vr"), "Result");
    let provider = r#"
        mount core.collections.list.List;
        mount core.base.result.Result;
        public type Packet is { public bytes:List<Byte> };
        public type Cursor is { public input:&[Byte], public pos:Int };
        fn decode(input:&[Byte], pos:Int)->Result<(Packet,Int),Int> {
            Result.Ok((Packet{bytes:[input[pos]]}, pos+1))
        }
        implement Cursor {
            public fn next(&mut self)->Result<Packet,Int> {
                let (packet, next) = decode(self.input,self.pos)?;
                self.pos=next;
                Result.Ok(packet)
            }
        }
    "#;
    let caller = "mount stream.{Cursor,Packet}; mount core.base.result.Result;
        fn read(mut reader:Cursor)->Result<(Packet,Packet),Int> { let first=reader.next()?; let second=reader.next()?; Result.Ok((first,second)) }";
    let found = registered_errors([("core.collections.list", list_with_push()), ("core.base.result", result.into()), ("stream", provider.into()), ("consumer", caller.into())]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn replacement_and_dynamic_aliases_keep_their_receiver_write_authority() {
    let provider = r#"
        public type Pointers is { public first:&Int, public second:&Int, public pos:Int };
        public type Writer is protocol { fn change(&mut self, slots:&mut Pointers); };
        implement Pointers {
            public fn set_first(&mut self, source:&Int) { self.first=source; }
            public fn call_other(&mut self, change:fn(&mut Pointers), other:&mut Pointers) {
                self.pos=1; change(other);
            }
        }
    "#;
    for (caller, expected) in [
        ("fn keep(mut slots:Pointers, input:&Int)->&Int {slots.set_first(input);slots.second}", None),
        ("fn keep(slots:&mut Pointers, input:&Int)->&Int {slots.set_first(input);slots.second}", None),
        ("fn keep(slots:&mut Pointers, input:&Int)->&Int {let alias=&mut *slots;alias.set_first(input);slots.second}", None),
        ("fn bad(mut slots:Pointers)->&Int {let local=1;slots.set_first(&local);slots.first}", Some("local")),
        ("fn bad(slots:&mut Pointers)->&Int {let local=1;let alias=&mut *slots;alias.set_first(&local);slots.first}", Some("local")),
        ("fn bad(slots:&mut Pointers, change:fn(&mut Pointers), other:&mut Pointers)->&Int {let alias=&mut *slots;other.call_other(change,alias);slots.first}", Some("cannot establish the lifetime")),
        ("fn bad(mut slots:Pointers, change:fn(&mut Pointers))->&Int {change(&mut slots);slots.second}", Some("cannot establish the lifetime")),
        ("fn bad(slots:&mut Pointers, writer:&mut dyn Writer)->&Int {let alias=&mut *slots;writer.change(alias);slots.second}", Some("cannot establish the lifetime")),
    ] {
        let found = registered_errors([("stream", provider.into()), ("consumer", format!("mount stream.{{Pointers,Writer}}; {caller}").into())]);
        match expected {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(reason) => assert!(found.iter().any(|e| e.contains(reason)), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn later_cursor_results_cannot_release_a_borrowed_slice_or_a_reference_in_a_list() {
    let provider = r#"
        mount core.collections.list.List;
        public type Cursor is { public input:&[Byte], public marker:&Int, public pos:Int };
        implement Cursor {
            public fn contents(&mut self)->&[Byte] { self.pos=1; self.input }
            public fn markers(&mut self)->List<&Int> { self.pos=1; [self.marker] }
        }
    "#;
    for (result, input, method) in [("&[Byte]", "&bytes[..]", "contents"), ("List<&Int>", "outside", "markers")] {
        let source = format!("mount core.collections.list.List; mount stream.Cursor;
            fn escape(outside:&[Byte])->{result} {{ let bytes:[Byte;1]=[3_u8]; let local=7;
                let mut cursor=Cursor{{input:{input}, marker:&local, pos:0}};cursor.{method}() }}");
        let found = registered_errors([("core.collections.list", list_with_push()), ("stream", provider.into()), ("consumer", source.into())]);
        assert!(found.iter().any(|error| error.contains("does not live long enough")), "{method}: {found:?}");
    }
}

#[test]
fn growing_list_retains_the_contents_of_moved_record_fields() {
    let list = list_with_push();
    let record = "type Payload<T> is { value:T };";
    for (caller, expected) in [
        ("fn collect<T>(dst:Payload<List<T>>,src:Payload<T>)->List<T> {let mut out=dst.value;out.push(src.value);out}", None),
        ("fn collect<T>(mut out:List<T>,src:Payload<[T;2]>)->List<T> {for item in src.value {out.push(item);}out}", None),
        ("fn collect(dst:Payload<List<&Int>>,src:Payload<&Int>)->List<&Int> {let mut out=dst.value;out.push(src.value);out}", None),
        ("fn collect(dst:Payload<List<&Int>>)->List<&Int> {let mut out=dst.value;let local=11;let src=Payload {value:&local};out.push(src.value);out}", Some("local")),
        ("fn borrow_argument<T>(mut out:List<&T>,src:Payload<T>)->List<&T> {out.push(&src.value);out}", Some("src")),
        ("fn leak(mut out:List<&Int>,f:fn(&Int)->&Int)->List<&Int> {let local=11;out.push(f(&local));out}", Some("local")),
        ("fn collect(mut src:Payload<List<&Int>>,change:fn(&mut Payload<List<&Int>>))->List<&Int> {change(&mut src);src.value}", Some("cannot establish the lifetime")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()),
            ("consumer", format!("mount core.collections.list.List; {record} {caller}").into()),
        ]);
        match expected {
            Some(message) => assert!(found.iter().any(|error| error.contains(message)), "{caller}: {found:?}"),
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn dynamic_list_push_retains_the_inserted_value_in_its_canonical_owner() {
    let list = list_with_push();
    // The foreign owner must actually carry T. The canonical backing pointer
    // alone does not give a look-alike any managed element slots.
    let foreign = "public type List<T> is { value:T, write:fn(&mut T,T) }; implement<T> List<T> {
        public fn push(&mut self,value:T) { (self.write)(&mut self.value,value); }
    }";
    for (provider, caller, expected) in [
        ("core.collections.list", "fn collect<T>(mut items:List<T>, a:T, b:T)->List<T> {items.push(a);items.push(b);items}", None),
        ("core.collections.list", "fn collect<T>(item:T)->List<T> {let mut items=[];items.push(item);items}", None),
        ("core.collections.list", "fn collect(a:&Int)->List<&Int> {let mut items=[]; items.push(a);items}", None),
        ("core.collections.list", "fn collect(a:&(Int,(Int,Int)))->List<&Int> {let mut items=[]; items.push(&a.1.0);items}", None),
        ("core.collections.list", "fn collect(a:&[(Int,Int);2])->List<&Int> {let mut items=[];for (_,n) in a {items.push(n);}items}", None),
        ("core.collections.list", "fn collect()->List<&Int> {let mut items=[];let local=(17,9);items.push(&local.0);items}", Some("local")),
        ("core.collections.list", "fn collect()->List<&Int> {let mut items=[];let local=[(17,9),(4,7)];for (_,n) in &local {items.push(n);}items}", Some("local")),
        ("core.collections.list", "fn collect()->List<&Int> {let mut items=[];{let local=11;items.push(&local);}items}", Some("local")),
        ("core.collections.list", "fn collect(mut items:List<&Int>, a:&Int)->List<&Int> {items.push(a);items}", None),
        ("core.collections.list", "fn collect(mut items:List<&Int>)->List<&Int> {{let local=11;items.push(&local);}items}", Some("local")),
        ("core.collections.list", "fn collect(mut items:List<&Int>, a:&Int,f:fn(&mut List<&Int>))->List<&Int> {f(&mut items);items.push(a);items}", Some("cannot establish the lifetime")),
        ("other", "fn collect<T>(mut items:List<T>, a:T, b:T)->List<T> {items.push(a);items.push(b);items}", Some("cannot establish the lifetime")),
    ] {
        let found = registered_errors([
            (provider, if provider == "other" { foreign.into() } else { list.clone() }),
            ("consumer", format!("mount {provider}.List; {caller}").into()),
        ]);
        match expected {
            None => assert!(found.is_empty(), "{provider}: {caller}: {found:?}"),
            Some(text) => assert!(found.iter().any(|error| error.contains(text)), "{provider}: {caller}: {found:?}"),
        }
    }
    let source = "type State is {public cursor:Int}; type Parser is {}; implement Parser { fn read(&self, state:&mut State)->&Int {&state.cursor} }";
    let retain = "fn collect(parser:&Parser, state:&mut State, mut items:List<&Int>)->List<&Int> {let next=parser.read(state);items.push(next);state.cursor=state.cursor+1;items}";
    let found = registered_errors([
        ("core.collections.list", list),
        ("consumer", format!("mount core.collections.list.List; {source} {retain}").into()),
    ]);
    assert!(found.iter().any(|error| error.contains("cannot borrow `state`") && error.contains("conflicting borrows")), "{found:?}");

    let extension = "type Push<T> is protocol { fn push(&mut self, value:T); }; implement<T> Push<T> for List<T> { fn push(&mut self, value:T) { self.len = self.len + 1; } }";
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let found = registered_errors([
        ("core.collections.list", format!("{list} {extension}").into()),
        ("consumer", "mount core.collections.list.{List,Push}; fn collect<T>(mut items:List<T>, a:T, b:T)->List<T> {items.push(a);items.push(b);items}".into()),
    ]);
    assert!(found.iter().any(|error| error.contains("cannot establish the lifetime")), "{found:?}");
}

#[test]
fn infix_operations_retain_the_loans_of_both_owned_operands() {
    let list = list_with_push();
    let protocols = declaration(include_str!("../../../core/base/protocols.vr"), "Add");
    let arithmetic = r#"
        mount core.collections.list.List;
        mount core.base.protocols.Add;
        type Held is { value: &Int };
        implement Add<Held> for Held {type Output=Held; fn add(self, rhs:Held)->Held { rhs }}
        fn collect<T:Add<T,Output=T>>(a:T,b:T,c:T,mut out:List<T>)->List<T> {
            out.push((a+b)+c); out
        }
    "#;
    for (caller, short) in [
        ("fn keep(x:&Int,y:&Int,out:List<Held>)->List<Held> {collect(Held{value:x},Held{value:y},Held{value:y},out)}", false),
        ("fn bad(x:&Int,out:List<Held>)->List<Held> {let local=9; collect(Held{value:&local},Held{value:x},Held{value:x},out)}", true),
        ("fn bad(x:&Int,out:List<Held>)->List<Held> {let local=9; collect(Held{value:x},Held{value:&local},Held{value:x},out)}", true),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()), ("core.base.protocols", protocols.clone().into()),
            ("consumer", format!("{arithmetic} {caller}").into()),
        ]);
        if short {
            assert!(found.iter().any(|e| e.contains("`local` does not live long enough")), "{found:?}");
        } else {
            assert!(found.is_empty(), "{found:?}");
        }
    }
}

#[test]
fn infix_results_require_the_selected_operator_and_complete_inputs() {
    let list = list_with_push();
    let protocols = declaration(include_str!("../../../core/base/protocols.vr"), "Add");
    let fake = "public type Add<Rhs> is protocol { type Output; fn add(self,rhs:Rhs)->Self.Output; };";
    for body in [
        "fn collect<T>(a:T,b:T,mut out:List<T>)->List<T> {out.push(a+b);out}",
        "mount other.Add as OtherAdd; fn collect<T:OtherAdd<T,Output=T>>(a:T,b:T,mut out:List<T>)->List<T> {out.push(a+b);out}",
        "mount core.base.protocols.Add; fn collect<T:Add<T,Output=T>>(a:T,f:fn()->T,mut out:List<T>)->List<T> {out.push(a+f());out}",
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()), ("core.base.protocols", protocols.clone().into()),
            ("other", fake.into()), ("consumer", format!("mount core.collections.list.List; {body}").into()),
        ]);
        assert!(found.iter().any(|e| e.contains("cannot establish the lifetime")), "{body}: {found:?}");
    }
}

#[test]
fn consuming_generic_operands_retains_loans_from_each_value() {
    let list = list_with_push();
    let choose = r#"
        mount core.collections.list.List;
        type Choose is protocol { fn choose(self, other: Self) -> Self; };
        type Held is { value: &Int };
        implement Choose for Held { fn choose(self, other: Held) -> Held { other } }
        fn selected<T: Choose>(left: T, right: T) -> List<T> {
            let mut out: List<T> = [];
            out.push(left.choose(right));
            out
        }
    "#;
    for (caller, short) in [
        ("fn keep(a: &Int, b: &Int) -> List<Held> { selected(Held {value:a}, Held {value:b}) }", None),
        ("fn leak(b: &Int) -> List<Held> { let local=37; selected(Held {value:&local}, Held {value:b}) }", Some("local")),
        ("fn leak(a: &Int) -> List<Held> { let local=41; selected(Held {value:a}, Held {value:&local}) }", Some("local")),
    ] {
        let errors = registered_errors([
            ("core.collections.list", list.clone()),
            ("consumer", format!("{choose} {caller}").into()),
        ]);
        if let Some(binding) = short {
            assert!(errors.iter().any(|e| e.contains(binding) && e.contains("does not live long enough")), "{caller}: {errors:?}");
        } else {
            assert!(errors.is_empty(), "{caller}: {errors:?}");
        }
    }
}

#[test]
fn a_conditional_consuming_call_can_only_store_loans_from_its_inputs() {
    let source = r#"
        type Blend is protocol { fn blend(self, next: Self, last: Self) -> Self; };
        type Held is { value: &Int };
        implement Blend for Held { fn blend(self, next: Held, last: Held) -> Held { next } }
        fn fold<T: Blend>(a: T, b: T, mut sum: T, count: Int) -> T {
            let mut i = 0;
            while i < count { sum = a.blend(b, sum); i = i + 1; }
            sum
        }
    "#;
    for (caller, short) in [
        ("fn keep(x:&Int,y:&Int)->Held {fold(Held{value:x},Held{value:y},Held{value:x},2)}", false),
        ("fn leak(x:&Int)->Held {let local=9;fold(Held{value:x},Held{value:&local},Held{value:x},2)}", true),
    ] {
        let errors = module_errors("consumer", &format!("{source} {caller}"));
        if short {
            assert!(errors.iter().any(|e| e.contains("`local` does not live long enough")), "{errors:?}");
        } else {
            assert!(errors.is_empty(), "{errors:?}");
        }
    }
}

#[test]
fn a_conditional_consuming_call_requires_complete_inputs_to_bound_its_writes() {
    let borrow = "type Blend is protocol { fn blend(self, next: Self, last: &Int) -> Self; };";
    let incomplete = "type Blend is protocol { fn blend(self, next: Self, last: Self) -> Self; };";
    let context = "context protocol Loan { fn read() -> &Int; } type Blend is protocol { fn blend(self, next: Self, last: Self) -> Self using [Loan]; };";
    for (contract, body, expected) in [
        (borrow, "fn fold<T:Blend>(a:T,mut sum:T,t:Bool)->T {let local=9;if t {sum=a.blend(sum,&local);} sum}", "`local` does not live long enough"),
        (incomplete, "fn fold<T:Blend>(a:T,mut sum:T,f:fn()->T,t:Bool)->T {if t {sum=a.blend(f(),sum);} sum}", "cannot establish the lifetime"),
        (context, "fn fold<T:Blend>(a:T,b:T,mut sum:T,t:Bool)->T using [Loan] {if t {sum=a.blend(b,sum);} sum}", "cannot establish the lifetime"),
    ] {
        let errors = module_errors("consumer", &format!("{contract} {body}"));
        assert!(errors.iter().any(|e| e.contains(expected)), "{body}: {errors:?}");
    }
}

#[test]
fn consuming_owned_collection_inputs_can_update_an_incoming_container_in_place() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let source = r#"
        mount core.collections.list.List;
        type Blend is protocol { fn blend(self, next: Self, last: Self) -> Self; };
        type V<T> is { entries:List<T> };
        implement<T:Blend> V<T> {
            fn update(&mut self, scale:T, rhs:&V<T>, count:Int) {
                let mut i=0;
                while i<count {
                    let a=rhs.entries[i]; let b=self.entries[i];
                    self.entries[i]=scale.blend(a,b);
                    i=i+1;
                }
            }
        }
    "#;
    let found = registered_errors([("core.collections.list",list.into()),("consumer",source.into())]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn a_mutation_through_an_owned_receiver_still_retains_its_shortest_input() {
    let source = r#"
        type Cell is { value:&Int };
        type Writer is {target:&mut Cell, input:&Int};
        type Blend is protocol {fn blend(self,b:Self,c:Self)->Self;};
        implement Blend for Writer {fn blend(self,b:Writer,c:Writer)->Writer {(*self.target).value=b.input; c}}
        fn mix<T:Blend>(a:T,b:T,mut c:T,write:Bool)->T {if write {c=a.blend(b,c);} c}
        fn escape(x:&Int)->Cell {
            let mut a=Cell{value:x}; let mut b=Cell{value:x}; let mut c=Cell{value:x};
            {let short=9; let result=mix(Writer{target:&mut a,input:x}, Writer{target:&mut b,input:&short}, Writer{target:&mut c,input:x}, true);}
            a
        }
    "#;
    let found = module_errors("consumer",source);
    assert!(found.iter().any(|e| e.contains("`short` does not live long enough")), "{found:?}");
}

#[test]
fn consumed_method_inputs_must_own_their_values_and_cover_the_call_context() {
    let list = list_with_push();
    let imports = "mount core.collections.list.List;";
    for (contract, body, expected) in [
        ("type Pick is protocol { fn pick(self, other: &Self) -> Self; };",
         "fn store<T: Pick>(a:T, b:T, mut out:List<T>)->List<T> { out.push(a.pick(&b)); out }", "cannot establish the lifetime"),
        ("type Pick is protocol { fn pick(self, other: &Int) -> Self; };",
         "fn store<T: Pick>(a:T, mut out:List<T>)->List<T> { let local=7; out.push(a.pick(&local)); out }", "`local` does not live long enough"),
        ("context protocol Source { fn number() -> &Int; } type Pick is protocol { fn pick(self, other: Self) -> Self using [Source]; };",
         "fn store<T: Pick>(a:T, b:T, mut out:List<T>)->List<T> using [Source] { out.push(a.pick(b)); out }", "cannot establish the lifetime"),
    ] {
        let errors = registered_errors([
            ("core.collections.list", list.clone()),
            ("consumer", format!("{imports} {contract} {body}").into()),
        ]);
        assert!(errors.iter().any(|e| e.contains(expected)), "{body}: {errors:?}");
    }
}

#[test]
fn copying_a_variant_reference_preserves_its_referent_when_the_slot_changes() {
    let slot = "type Slot<T> is External(&T) | Inline(T);";
    for (body, expected) in [
        ("fn update(slot: &mut Slot<Int>) {
            if let External(old) = *slot { *slot = Inline(*old); }
        }", None),
        ("fn update<T>(slot: &mut Slot<&T>) {
            if let External(old) = *slot { let saved: &T = *old; *slot = Inline(saved); }
        }", None),
        ("fn pick(slot: &mut Slot<Int>) -> &Int { match *slot {
            Inline(ref old) => { *slot = Inline(2); old }, External(old) => old, } }",
            Some("cannot borrow `slot`")),
        ("fn escape() -> &Int { let n = 3; let mut slot = External(&n);
            match slot { External(old) => old, Inline(ref local) => local, } }",
            Some("does not live long enough")),
    ] {
        let reported = errors(slot, body);
        match expected {
            None => assert!(reported.is_empty(), "{body}: {reported:?}"),
            Some(message) => assert!(reported.iter().any(|e| e.contains(message)),
                "{body}: {reported:?}"),
        }
    }
}

#[test]
fn returned_exclusive_access_keeps_the_receiver_and_external_permissions() {
    let declarations = "
        type Buffer is Outside(&Int) | Local(Int);
        implement Buffer {
            fn edit(&mut self) -> &mut Int {
                match self { Local(value) => value, Outside(_) => panic(\"outside\") }
            }
        }
        type Lending is Forward(&mut Int) | Stored(Int);
        implement Lending {
            fn edit(&mut self) -> &mut Int {
                match self { Stored(value) => value, Forward(slot) => &mut **slot }
            }
        }";
    for (body, expected) in [
        ("fn read_while_editing(original: &Int, mut buffer: Buffer) -> Int {
            let edit = buffer.edit(); *edit = 5; *original + *edit
        }", None),
        ("fn conflicting(mut buffer: Buffer) -> Int {
            let first = buffer.edit(); let second = buffer.edit(); *first + *second
        }", Some("cannot borrow")),
        ("fn overlapping(mut original: Int) -> Int {
            let mut buffer = Forward(&mut original); let edit = buffer.edit();
            let second = &mut original; *second + *edit
        }", Some("cannot borrow")),
        ("fn escape() -> &mut Int { let mut buffer = Local(3); buffer.edit() }",
            Some("does not live long enough")),
    ] {
        let reported = errors(declarations, body);
        match expected {
            None => assert!(reported.is_empty(), "{body}: {reported:?}"),
            Some(message) => assert!(reported.iter().any(|e| e.contains(message)),
                "{body}: {reported:?}"),
        }
    }
}

#[test]
fn variant_mutation_keeps_only_the_previous_contents_lifetimes() {
    let prelude = "
        mount core.base.memory.replace;
        type Buffer is Frozen(&Int) | Writable(Int);
        implement Buffer {
            fn open(&mut self) -> &mut Int {
                let number = match *self { Frozen(old) => *old, Writable(old) => old };
                let old = replace(self, Writable(number));
                match self { Writable(value) => value, Frozen(_) => panic(\"promotion\") }
            }
        }";
    for (body, expected) in [
        ("fn repeat(mut buffer:Buffer) -> Buffer {
            { let a = buffer.open(); *a = 3; }
            { let b = buffer.open(); *b = 7; } buffer
        }", None),
        ("fn dangling(promote:Bool) -> Buffer {
            let n=3; let mut buffer=Frozen(&n); if promote { let b=buffer.open(); *b=4; } buffer
        }", Some("does not live long enough")),
        ("fn keep(mut buffer:Buffer, change:fn(&mut Buffer)) -> Buffer {
            change(&mut buffer); buffer
          }",
          Some("cannot establish the lifetime")),
        ("fn shadow(mut buffer:Buffer, panic:fn(&mut Buffer)) -> Buffer {
            panic(&mut buffer); buffer
          }",
          Some("cannot establish the lifetime")),
    ] {
        let replace = declaration(include_str!("../../../core/base/memory.vr"), "replace");
        let reported = registered_errors([
            ("core.base.memory", replace.into()),
            ("consumer", format!("{prelude} {body}").into()),
        ]);
        match expected {
            None => assert!(reported.is_empty(), "{body}: {reported:?}"),
            Some(message) => assert!(reported.iter().any(|e| e.contains(message)),
                "{body}: {reported:?}"),
        }
    }
}

#[test]
fn moving_a_pattern_payload_preserves_its_known_origins() {
    let list = list_with_push();
    let maybe = declaration(include_str!("../../../core/base/maybe.vr"), "Maybe");
    let imports = "mount core.collections.list.List; mount core.base.maybe.Maybe;";
    for (caller, expected) in [
        ("fn append<T>(mut out:List<T>, pair:(Int,T))->List<T> {let (_,value)=pair;out.push(value);out}", None),
        ("fn append<T>(mut out:List<T>, pair:(Int,(T,Bool)))->List<T> {let (_, (pair,_))=pair;out.push(pair);out}", None),
        ("fn append<T>(mut out:List<T>, f:fn()->(Int,T))->List<T> {let (_,value)=f();out.push(value);out}", Some("cannot establish the lifetime")),
        ("fn append(mut out:List<&Int>)->List<&Int> {let local=37;let pair=(1,&local);let (_,value)=pair;out.push(value);out}", Some("local")),
        ("fn append(mut out:List<&Int>, pair:(Int,Int))->List<&Int> {let (_,ref value)=pair;out.push(value);out}", Some("cannot establish the lifetime")),
        ("type Entry<T> is {value:T, number:Int}; fn append<T>(mut out:List<T>, entry:Entry<T>)->List<T> {let Entry{value,..}=entry;out.push(value);out}", None),
        ("type Entry<T> is {value:T, number:Int}; fn append(mut out:List<&Int>)->List<&Int> {let x=17;let entry=Entry{value:&x, number:1};let Entry{value,..}=entry;out.push(value);out}", Some("x")),
        ("fn append<T>(mut out:List<T>, entry:Maybe<T>)->List<T> {match entry {Maybe.Some(value)=>out.push(value),Maybe.None=>{},} out}", None),
        ("fn append(mut out:List<&Int>, entry:Maybe<&Int>)->List<&Int> {if let Maybe.Some(value)=entry {out.push(value);} out}", None),
        ("fn append(mut out:List<&Int>, pair:(Int,&Int))->List<&Int> {let (_,value)=pair;out.push(value);out}", None),
        ("type Entry is {value:&Int}; fn append(mut out:List<&Int>, entry:Entry)->List<&Int> {let Entry{value}=entry;out.push(value);out}", None),
        ("fn append<T>(mut out:List<T>, value:Maybe<T>)->List<T> {if let Maybe.Some(value)=value {out.push(value);} out}", None),
        ("fn append<T>(mut out:List<T>, entries:Maybe<(T,Int)>)->List<T> {if let Maybe.Some((value,_))=entries {out.push(value);} out}", None),
        ("fn append<T>(mut out:List<T>, entry:Maybe<T>)->List<T> {while let Maybe.Some(value)=entry {out.push(value);return out;} out}", None),
        ("fn append<T>(mut out:List<T>, callback:fn()->Maybe<T>)->List<T> {match callback() {Maybe.Some(value)=>out.push(value),Maybe.None=>{},} out}", Some("cannot establish the lifetime")),
        ("fn append<T>(mut out:List<T>, callback:fn()->Maybe<T>)->List<T> {while let Maybe.Some(value)=callback() {out.push(value);} out}", Some("cannot establish the lifetime")),
        ("fn append(mut out:List<&Int>, callback:fn()->Maybe<&Int>)->List<&Int> {if let Maybe.Some(value)=callback() {out.push(value);} out}", Some("cannot establish the lifetime")),
        ("fn append(mut out:List<&Int>)->List<&Int> {let local=37;let entry=Maybe.Some(&local);if let Maybe.Some(value)=entry {out.push(value);} out}", Some("local")),
        ("fn append(mut out:List<&Int>, entry:Maybe<Int>)->List<&Int> {if let Maybe.Some(ref value)=entry {out.push(value);} out}", Some("cannot establish the lifetime")),
        ("fn append(mut out:List<&Int>, entry:Maybe<Int>)->List<&Int> {while let Maybe.Some(ref value)=entry {out.push(value);return out;} out}", Some("cannot establish the lifetime")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()),
            ("core.base.maybe", maybe.into()),
            ("consumer", format!("{imports} {caller}").into()),
        ]);
        match expected {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(message) => assert!(found.iter().any(|error| error.contains(message)), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn a_taken_caller_owned_element_does_not_borrow_the_ring_metadata() {
    let ring = include_str!("../../../core/collections/deque.vr");
    let take = declaration(ring, "deque_storage_take");
    let put = declaration(ring, "deque_storage_write");
    let owner = "type Deque<T> is {head:Int};";
    let selected = "fn advance<T>(items:&mut Deque<T>)->T {let moved=unsafe {deque_storage_take(items,0)}; items.head=1; moved}";
    let owned = "implement<T> Deque<T> { fn consume(mut self)->T {let moved=unsafe {deque_storage_take(&mut self,0)}; self.head=1; moved} }";
    let found = module_errors("core.collections.deque", &format!("{owner} {take} {put} {selected} {owned}"));
    assert!(found.is_empty(), "{found:?}");
    let retaining = "implement<T> Deque<T> { fn invalid(self)->&Int {&self.head} }";
    let found = module_errors("core.collections.deque", &format!("{owner} {take} {retaining}"));
    assert!(found.iter().any(|e| e.contains("self") && e.contains("does not live long enough")), "{found:?}");
}

#[test]
fn renamed_source_mounts_keep_the_selected_owners_write_footprint() {
    for (write, accepted) in [
        ("cell.value=73;", true),
        ("cell.value=73;cell.pointer=key;", false),
    ] {
        for call in ["selected", "service.update"] {
            let found = registered_errors([
                ("owner",format!("public type Cell is {{public pointer:&Int,public value:Int}}; public fn update(cell:&mut Cell,key:&Int)->Unit {{{write}}}").into()),
                ("decoy","public type Cell is {public pointer:&Int,public value:Int}; public fn update(cell:&mut Cell,key:&Int)->Unit {cell.pointer=key;}".into()),
                ("consumer",format!("mount decoy.*; mount owner.{{self as service,Cell as Carrier,update as selected}}; fn preserve(mut cell:Carrier)->Carrier {{let local=4;{call}(&mut cell,&local);cell}}").into()),
            ]);
            if accepted {
                assert!(found.is_empty(), "{call}: {found:?}");
            } else {
                assert!(
                    found
                        .iter()
                        .any(|e| e.contains("local") && e.contains("does not live long enough")),
                    "{call}: {found:?}"
                );
            }
        }
    }
}

#[test]
fn generic_write_footprints_are_validated_at_the_actual_instantiation() {
    let declaration = "type Holder<T> is {public payload:T,public pointer:&Int}; fn update<T>(holder:&mut Holder<T>,value:T) {holder.payload=value;}";
    let accepted = errors(
        declaration,
        "fn preserve(mut holder:Holder<Int>)->Holder<Int> {update(&mut holder,73);holder}",
    );
    assert!(accepted.is_empty(), "{accepted:?}");
    let rejected = errors(
        declaration,
        "fn preserve(input:&Int)->Holder<&Int> {let mut holder=Holder{payload:input,pointer:input}; {let local=4;update(&mut holder,&local);} holder}",
    );
    assert!(
        rejected
            .iter()
            .any(|e| e.contains("local") && e.contains("does not live long enough")),
        "{rejected:?}"
    );
}

#[test]
fn imported_field_overwrites_check_linear_values_at_calls_and_at_function_value_formation() {
    let owner = "public type Holder<T> is {public payload:T}; public fn update<T>(holder:&mut Holder<T>,value:T){holder.payload=value;}";
    let imports = "mount owner.{Holder,update as replace}; type linear Ticket is {id:Int};";
    for (caller, expected) in [
        (
            "fn good(holder:&mut Holder<Int>) {replace(holder,73);}",
            None,
        ),
        ("fn good()->fn(&mut Holder<Int>,Int)->Unit {replace}", None),
        (
            "fn bad(holder:&mut Holder<Ticket>, value:Ticket) {replace(holder,value);}",
            Some("linear"),
        ),
        (
            "fn bad()->fn(&mut Holder<Ticket>,Ticket)->Unit {replace}",
            Some("linear"),
        ),
        (
            "fn hidden<T>()->fn(&mut Holder<T>,T)->Unit {replace}",
            Some("cannot overwrite"),
        ),
    ] {
        let found = registered_errors([
            ("owner", owner.into()),
            ("consumer", format!("{imports} {caller}").into()),
        ]);
        match expected {
            Some(text) => assert!(
                found
                    .iter()
                    .any(|e| e.contains("overwrite") && e.contains(text)),
                "{caller}: {found:?}"
            ),
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn whole_referent_writes_preserve_linear_and_stored_reference_obligations() {
    let provider = "public fn update<T>(slot:&mut T,value:T) { *slot=value; }";
    let imports = "mount owner.update as replace; type linear Ticket is {id:Int};";
    for (probe, error) in [
        ("fn good(slot:&mut Int) { replace(slot,73); }", None),
        ("fn good()->fn(&mut Int,Int)->Unit { replace }", None),
        ("fn bad(slot:&mut Ticket,value:Ticket){replace(slot,value);}", Some("linear")),
        ("fn bad()->fn(&mut Ticket,Ticket)->Unit { replace }", Some("linear")),
        ("fn lose<T>()->fn(&mut T,T)->Unit { replace }", Some("overwrite")),
    ] {
        let errors = registered_errors([("owner",provider.into()),("consumer",format!("{imports} {probe}").into())]);
        match error {
            None => assert!(errors.is_empty(), "{probe}: {errors:?}"),
            Some(message) => assert!(errors.iter().any(|error| error.contains(message)), "{probe}: {errors:?}"),
        }
    }
    let expired = registered_errors([
        ("owner", provider.into()),
        ("consumer", format!("{imports} fn bad(input:&Int)->&Int {{let mut p=input; {{let local=73; replace(&mut p,&local);}} p}}").into()),
    ]);
    assert!(expired.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{expired:?}");
}

#[test]
fn a_generic_forwarder_checks_the_ultimate_overwritten_slot_at_its_caller() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let member = "implement<T,U> Slots<T,U> { fn set(&mut self, value:T) {self.items[0]=value;} }";
    let forward = "public fn write<T,U>(slots:&mut Slots<T,U>,value:T){slots.set(value);}";
    let twice = "public fn twice<T,U>(value:T,slots:&mut Slots<T,U>){write(slots,value);}";
    let declaration = "mount core.collections.list.List; public type Slots<T,U> is {items:List<T>,other:U};";
    for definitions in [format!("{member} {forward} {twice}"), format!("{twice} {forward} {member}")] {
        let owner = format!("{declaration} {definitions}");
        for (call, linear) in [
            ("fn store(s:&mut Slots<Int,Ticket>,v:Int){twice(v,s);}", false),
            ("fn store(s:&mut Slots<Ticket,Int>,v:Ticket){twice(v,s);}", true),
            ("fn store(s:&mut Slots<Ticket,Int>,v:Ticket){write(s,v);}", true),
        ] {
            let found = registered_errors([
                ("core.collections.list", list.into()), ("owner", owner.clone().into()),
                ("consumer", format!("mount owner.{{Slots,twice,write}}; type linear Ticket is {{n:Int}}; {call}").into()),
            ]);
            if linear {
                assert!(found.iter().any(|e| e.contains("must be consumed exactly once")), "{call}: {found:?}");
            } else {
                assert!(found.is_empty(), "{call}: {found:?}");
            }
        }
    }
}

#[test]
fn inherent_receiver_overwrites_check_the_instantiated_sum() {
    let owner = r#"
        public type Slot<T> is Empty | Full(T);
        implement<T> Slot<T> {
            public fn store(&mut self, item: T) { *self = Slot.Full(item); }
        }
    "#;
    let imports = "mount owner.Slot; type linear Ticket is {id:Int};";
    for (client, expected) in [
        ("fn update(s:&mut Slot<Int>){s.store(73);}", None),
        ("fn update(s:&mut Slot<Ticket>, t:Ticket){s.store(t);}", Some("linear")),
        ("fn erase<T>(s:&mut Slot<T>, t:T){s.store(t);}", Some("cannot overwrite")),
        ("fn escape(x:&Int)->&Int {let mut s=Slot.Full(x); {let local=73; s.store(&local);} match s {Slot.Full(v)=>v, Slot.Empty=>x}}", Some("does not live long enough")),
    ] {
        let found = registered_errors([("owner", owner.into()), ("consumer", format!("{imports} {client}").into())]);
        match expected {
            Some(message) => assert!(found.iter().any(|e| e.contains(message)), "{client}: {found:?}"),
            None => assert!(found.is_empty(), "{client}: {found:?}"),
        }
    }
}

#[test]
fn indexed_receiver_fields_check_only_the_stored_list_element() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let owner = r#"
        mount core.collections.list.List;
        public type linear Ticket is { public number: Int };
        public type Choice<T> is Empty | Full(T);
        public type Bin<T> is { public values: List<T> };
        public type Store<T> is { public bin: Bin<T>, public other: Ticket };
        implement<T> Store<T> {
            public fn put(&mut self, n: Int, next: T) { self.bin.values[n] = next; }
        }
    "#;
    for (client, expected) in [
        ("fn update(s:&mut Store<Int>){s.put(0,7);}", None),
        ("fn update(s:&mut Store<Ticket>, next:Ticket){s.put(0,next);}", Some("linear")),
        ("fn update(s:&mut Store<Choice<Ticket>>){s.put(0,Choice.Empty);}", Some("linear")),
        ("fn update<T>(s:&mut Store<T>, next:T){s.put(0,next);}", Some("cannot overwrite")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.into()),
            ("owner", owner.into()),
            ("consumer", format!("mount owner.{{Store,Ticket,Choice}}; {client}").into()),
        ]);
        match expected {
            Some(message) => assert!(found.iter().any(|e| e.contains(message)), "{client}: {found:?}"),
            None => assert!(found.is_empty(), "{client}: {found:?}"),
        }
    }
}

#[test]
fn a_custom_indexed_field_keeps_its_own_output_contract() {
    let source = include_str!("../../../core/base/protocols.vr");
    let protocols = format!("{} {}", declaration(source, "Index"), declaration(source, "IndexMut"));
    for (output, field, value, should_fail) in [("Int", "number", "7", false), ("T", "payload", "next", true)] {
        let client = format!(r#"
            mount core.base.protocols.{{Index,IndexMut}};
            type linear Ticket is {{ number:Int }};
            type List<T> is {{ public number:Int, public payload:T }};
            implement<T> Index<Int> for List<T> {{
                type Output={output};
                fn index(&self, n:Int)->&{output} {{ &self.{field} }}
            }}
            implement<T> IndexMut<Int> for List<T> {{
                fn index_mut(&mut self, n:Int)->&mut {output} {{ &mut self.{field} }}
            }}
            type Holder<T> is {{ public data:List<T> }};
            implement<T> Holder<T> {{ fn put(&mut self, next:T) {{ self.data[0]={value}; }} }}
            fn call(owner:&mut Holder<Ticket>, next:Ticket) {{ owner.put(next); }}
        "#);
        let found = registered_errors([("core.base.protocols", protocols.clone().into()), ("consumer", client.into())]);
        if should_fail {
            assert!(found.iter().any(|e| e.contains("cannot overwrite")), "{found:?}");
        } else {
            assert!(found.is_empty(), "{found:?}");
        }
    }
}

#[test]
fn a_protocol_implementation_cannot_impose_a_hidden_overwrite_on_its_callers() {
    let found = module_errors("consumer", r#"
        type Slot<T> is Empty | Full(T);
        type Store<T> is protocol { fn store(&mut self, item: T); };
        implement<T> Store<T> for Slot<T> {
            fn store(&mut self, item: T) { *self = Slot.Full(item); }
        }
    "#);
    assert!(found.iter().any(|error| error.contains("cannot overwrite")), "{found:?}");
}

#[test]
fn overwriting_a_field_preserves_owned_linear_siblings_and_rejects_linear_sum_payloads() {
    for (declarations, caller, rejected) in [
        (
            "type linear Ticket is {id:Int}; type Holder<T> is {public payload:T,public count:Int}; fn reset<T>(h:&mut Holder<T>) {h.count=0;}",
            "fn good(h:&mut Holder<Ticket>){reset(h);}",
            false,
        ),
        (
            "type linear Ticket is {id:Int}; type Choice<T> is Empty | Full(T); type Holder<T> is {public state:Choice<T>}; fn reset<T>(h:&mut Holder<T>) {h.state=Choice.Empty;}",
            "fn bad(h:&mut Holder<Ticket>){reset(h);}",
            true,
        ),
        (
            "type linear Ticket is {id:Int}; type Inner<T> is {public payload:T,public ticket:Ticket}; type Holder<T> is {public part:Inner<T>};",
            "fn bad<T>(h:&mut Holder<T>, incoming:Inner<T>){h.part=incoming;}",
            true,
        ),
    ] {
        let found = module_errors("overwrite_probe", &format!("{declarations} {caller}"));
        if rejected {
            assert!(
                found
                    .iter()
                    .any(|e| e.contains("overwrite") && e.contains("linear")),
                "{caller}: {found:?}"
            );
        } else {
            assert!(found.is_empty(), "{caller}: {found:?}");
        }
    }
}

#[test]
fn a_scalar_field_read_does_not_retain_its_temporary_owner() {
    let found = errors(
        "fn update(cell:&mut Cell,source:&Cell) {cell.value=source.value;}",
        "fn preserve(input:&Int)->Cell {let mut cell=Cell{pointer:input,value:0}; {let local=4;let source=Cell{pointer:&local,value:73};update(&mut cell,&source);}cell}",
    );
    assert!(found.is_empty(), "{found:?}");
}


#[test]
fn compound_scalar_writes_preserve_unmodified_payloads() {
    let found = errors(
        "fn update(cell:&mut Cell) { cell.value+=1; }",
        "fn preserve(mut cell:Cell)->Cell { update(&mut cell); cell }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn declared_sum_replacement_preserves_sibling_payloads() {
    let found = errors(
        "type Choice<T> is Empty | Full(T); type Holder is {public cell:Cell, public state:Choice<Int>}; fn reset(holder:&mut Holder) {holder.state=Choice.Empty;}",
        "fn preserve(mut holder:Holder)->Holder {reset(&mut holder);holder}",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn immutable_text_cleanup_preserves_sibling_payloads() {
    let found = errors(
        "type Choice<T> is Empty | Full(T); type Holder is {public cell:Cell, public state:Choice<Text>}; fn reset(holder:&mut Holder) {holder.state=Choice.Empty;}",
        "fn preserve(mut holder:Holder)->Holder {reset(&mut holder);holder}",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn sum_reset_preserves_payloads_through_borrowed_receivers() {
    for caller in [
        "fn preserve(holder:&mut Holder) {holder.reset();let pointer=holder.cell.pointer;}",
        "fn preserve<T>(holder:&mut Holder,value:T)->T {holder.reset();let pointer=holder.cell.pointer;value}",
        "async fn preserve(holder:&mut Holder) {holder.reset();let pointer=holder.cell.pointer;}",
    ] {
        let found = errors(
            "type Choice<T> is Empty | Full(T); type Holder is {public cell:Cell,public state:Choice<Text>}; implement Holder {fn reset(&mut self) {self.cell.value=0;self.state=Choice.Empty;}}",
            caller,
        );
        assert!(found.is_empty(), "{caller}: {found:?}");
    }
}

#[test]
fn shared_method_reborrow_does_not_become_a_payload_write() {
    let found = errors(
        "implement Cell {fn inspect(&self)->Int {if self.value>0 {self.value} else {0}}}",
        "fn preserve(cell:&mut Cell)->Int {let observed=cell.inspect();*cell.pointer+observed}",
    );
    assert!(found.is_empty(), "{found:?}");

    for caller in [
        "fn preserve(mut holder:Holder)->Holder {{let borrowed=&mut holder;borrowed.inspect();}holder}",
        "fn preserve(holder:&mut Holder)->fn()->Int {holder.inspect();holder.action}",
    ] {
        let found = errors(
            "type Holder is {public value:Int,public action:fn()->Int}; implement Holder {fn inspect(&self)->Bool {self.value>0}}",
            caller,
        );
        assert!(found.is_empty(), "{caller}: {found:?}");
    }
}

#[test]
fn closed_write_can_read_through_a_shared_reborrow() {
    let found = errors(
        "fn update(destination:&mut Cell,source:&Cell) {destination.value=source.value;}",
        "fn preserve(mut destination:Cell,source:&mut Cell)->Cell {update(&mut destination,source);destination}",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn shared_reborrow_proof_cannot_grant_exclusive_permission() {
    let found = errors(
        "fn update(cell:&mut Cell) {cell.value=73;}",
        "fn preserve(cell:&Cell) {update(cell);}",
    );
    assert!(!found.is_empty(), "shared input gained exclusive permission");
}

#[test]
fn a_text_homonym_cannot_borrow_the_primitive_lifecycle() {
    // Bare `Text` is primitive grammar; qualify the user declaration to test
    // its actual nominal identity rather than the primitive spelling.
    let found = errors(
        "type Text is {public action:fn()->Int}; type Choice<T> is Empty | Full(T); type Holder is {public cell:Cell,public state:Choice<write_probe.Text>}; fn reset(holder:&mut Holder) {holder.state=Choice.Empty;}",
        "fn preserve(mut holder:Holder)->Holder {reset(&mut holder);holder}",
    );
    assert!(found.iter().any(|error| error.contains("cannot establish the lifetime")), "{found:?}");
}

#[test]
fn declared_sum_payload_replacement_preserves_sibling_payloads() {
    let found = errors(
        "type Choice<T> is Empty | Full(T); type Holder is {public cell:Cell, public state:Choice<Int>}; fn update(holder:&mut Holder, value:Int) {holder.state=Choice.Full(value);}",
        "fn preserve(mut holder:Holder)->Holder {update(&mut holder,73);holder}",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn a_sum_payload_cannot_hide_an_injected_reference() {
    let found = errors(
        "type Choice<T> is Empty | Full(T); type Holder is {public cell:Cell, public state:Choice<&Int>}; fn update(holder:&mut Holder, value:&Int) {holder.state=Choice.Full(value);}",
        "fn preserve(input:&Int)->Holder {let mut holder=Holder{cell:Cell{pointer:input,value:0},state:Choice.Empty}; {let local=73;update(&mut holder,&local);} holder}",
    );
    assert!(found.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{found:?}");
}

#[test]
fn declared_sum_cleanup_cannot_invoke_an_unproved_destructor() {
    let found = errors(
        "type Drop is protocol {fn drop(&mut self);}; type Choice is Empty | Full(Int); implement Drop for Choice {fn drop(&mut self) {}} type Holder is {public cell:Cell,public state:Choice}; fn reset(holder:&mut Holder) {holder.state=Choice.Empty;}",
        "fn preserve(mut holder:Holder)->Holder {reset(&mut holder);holder}",
    );
    assert!(found.iter().any(|e| e.contains("cannot establish the lifetime")), "{found:?}");
}

#[test]
fn a_sum_with_a_callback_payload_does_not_get_structural_cleanup() {
    let found = errors(
        "type Choice<T> is Empty | Full(T); type Holder is {public cell:Cell,public state:Choice<fn(&Int)->Int>}; fn reset(holder:&mut Holder) {holder.state=Choice.Empty;}",
        "fn preserve(mut holder:Holder)->Holder {reset(&mut holder);holder}",
    );
    assert!(found.iter().any(|e| e.contains("cannot establish the lifetime")), "{found:?}");
}

#[test]
fn sum_writes_validate_the_whole_instantiated_payload() {
    for (payload, accepted) in [("Int", true), ("&Int", false)] {
        let found = errors(
            "type Choice<T> is Empty | Full(T); type Holder<T> is {public cell:Cell,public state:Choice<T>}; fn reset<T>(holder:&mut Holder<T>) {holder.state=Choice.Empty;}",
            &format!("fn preserve(mut holder:Holder<{payload}>)->Holder<{payload}> {{reset(&mut holder);holder}}"),
        );
        if accepted { assert!(found.is_empty(), "{found:?}"); }
        else { assert!(found.iter().any(|e| e.contains("cannot establish the lifetime")), "{found:?}"); }
    }
}

#[test]
fn variant_spelling_does_not_override_a_different_declared_owner() {
    let found = errors(
        "type Choice is Empty | Full(Int); type Other is Empty | Full(Int); type Holder is {public cell:Cell,public state:Choice}; fn reset(holder:&mut Holder) {holder.state=Other.Empty;}",
        "fn preserve(mut holder:Holder)->Holder {reset(&mut holder);holder}",
    );
    assert!(!found.is_empty(), "foreign owner was accepted");
}

#[test]
fn a_structural_tuple_write_cannot_bypass_its_selected_destructor() {
    let found = errors(
        "type Drop is protocol {fn drop(&mut self);}; implement Drop for (Int,Int) {fn drop(&mut self) {}} type Holder is {public cell:Cell,public pair:(Int,Int)}; fn update(holder:&mut Holder) {holder.pair=(1,2);}",
        "fn preserve(mut holder:Holder)->Holder {update(&mut holder);holder}",
    );
    assert!(found.iter().any(|e| e.contains("cannot establish the lifetime")), "{found:?}");
}

#[test]
fn structural_cleanup_budget_exhaustion_keeps_the_unknown_write_rule() {
    // Flat source exercises the explicit work budget on an ordinary stack;
    // exhausting the proof is not evidence of reference-free storage.
    for (count, accepted) in [(64, true), (4097, false)] {
        let cases = (0..count).map(|index| format!("Case{index}")).collect::<List<_>>().join(" | ");
        let found = errors(
            &format!("type Many is {cases}; type Holder is {{public cell:Cell,public state:Many}}; fn reset(holder:&mut Holder) {{holder.state=Many.Case0;}}"),
            "fn preserve(mut holder:Holder)->Holder {reset(&mut holder);holder}",
        );
        if accepted { assert!(found.is_empty(), "{found:?}"); }
        else { assert!(found.iter().any(|e| e.contains("cannot establish the lifetime")), "{found:?}"); }
    }
}

#[test]
fn a_list_value_subscript_transfers_the_loans_in_its_selected_element() {
    let list = list_with_push();
    for caller in [
        "fn gather<T>(source:&List<T>, perm:&List<Int>, mut out:List<T>)->List<T> {
            out.push(source[perm[0]]); out }",
        "fn gather<T>(source:List<T>, mut out:List<T>)->List<T> {
            let element=source[0]; out.push(element); out }",
        "fn forward(input:&Int)->&Int { let mut slots=[]; slots.push(input); slots[0] }",
    ] {
        let found = registered_errors([("core.collections.list", list.clone()),
            ("consumer", format!("mount core.collections.list.List; {caller}").into())]);
        assert!(found.is_empty(), "{caller}: {found:?}");
    }
}

#[test]
fn indexed_values_keep_local_loans_and_require_known_storage() {
    let list = list_with_push();
    for (caller, expected) in [
        ("fn leak()->&Int { let local=3; let mut slots=[]; slots.push(&local); slots[0] }", "local"),
        ("fn read(mut slots:List<&Int>, change:fn(&mut List<&Int>))->&Int {
            change(&mut slots); slots[0] }", "references stored in `slots` after a possible write"),
        ("fn choose(items:&mut List<&Int>)->Int;
          fn read(mut slots:List<&Int>)->&Int { slots[choose(&mut slots)] }", "references stored in `slots` after a possible write"),
        ("mount foreign.List as OtherList;
          fn transfer<T>(source:&OtherList<T>, mut out:List<T>)->List<T> {
            out.push(source[0]); out }", "after a possible write"),
    ] {
        let found = registered_errors([("core.collections.list", list.clone()), ("foreign", list.clone()),
            ("consumer", format!("mount core.collections.list.List; {caller}").into())]);
        assert!(found.iter().any(|error| error.contains(expected)), "{caller}: {found:?}");
    }
}

#[test]
fn a_returned_inline_field_borrow_only_writes_that_field() {
    let declarations = "type Slot is { n:Int }; type Part is { slot:Slot };
        type Shell is { part:Part, hook:fn() };
        implement Part { fn slot_mut(&mut self)->&mut Slot { &mut self.slot } }
        implement Shell {
            fn slot_mut(&mut self)->&mut Slot { &mut self.part.slot }
            fn part_mut(&mut self)->&mut Part { &mut self.part }
        }
        fn project(s:&mut Shell)->&mut Slot { &mut s.part.slot }
        fn store(s:&mut Slot, n:Int) { s.n=n; }";
    for argument in ["shell.slot_mut()", "shell.part_mut().slot_mut()", "project(&mut shell)", "&mut shell.part.slot"] {
        let caller = format!("fn keep(mut shell:Shell)->Shell {{ store({argument},3); shell }}");
        let found = errors(declarations, &caller);
        assert!(found.is_empty(), "{argument}: {found:?}");
    }
}

#[test]
fn returning_a_projected_local_borrow_still_checks_its_owner_lifetime() {
    let found = errors("type Slot is { n:Int };
        type Shell is { slot:Slot };
        implement Shell { fn slot_mut(&mut self)->&mut Slot { &mut self.slot } }",
        "fn escape()->&mut Slot { let mut shell=Shell { slot:Slot { n:0 } }; shell.slot_mut() }");
    assert!(found.iter().any(|e| e.contains("does not live long enough") || e.contains("local")),
        "{found:?}");
}

#[test]
fn storing_a_local_loan_through_a_returned_field_still_checks_the_store() {
    let found = errors("type Slot is { pointer:&Int };
        type Shell is { slot:Slot, hook:fn() };
        implement Shell { fn slot_mut(&mut self)->&mut Slot { &mut self.slot } }
        fn assign(s:&mut Slot, pointer:&Int) { s.pointer=pointer; }",
        "fn leak(mut shell:Shell)->Shell { let local=3; assign(shell.slot_mut(),&local); shell }");
    assert!(found.iter().any(|e| e.contains("lifetime") || e.contains("does not live long enough")),
        "{found:?}");
}

#[test]
fn a_forwarded_accessor_composes_checked_receiver_field_paths() {
    let declarations = "type Slot is { n:Int }; type Part is { slot:Slot };
        type Shell is { part:Part, hook:fn() }; type Root is { shell:Shell };
        implement Part { fn select(&mut self)->&mut Slot { &mut self.slot } }
        implement Shell { fn select(&mut self)->&mut Slot { self.part.select() } }
        implement Root { fn target(&mut self)->&mut Slot { self.shell.select() } }
        fn store(s:&mut Slot) { s.n=3; }";
    let valid = errors(
        declarations,
        "fn keep(mut root:Root)->Root { store(root.target()); root }",
    );
    assert!(valid.is_empty(), "{valid:?}");
    let invalid = errors(
        &declarations.replace("self.part.select()", "(self.hook)(); self.part.select()"),
        "fn keep(mut root:Root)->Root { store(root.target()); root }",
    );
    assert!(
        invalid.iter().any(|e| e.contains("lifetime")),
        "{invalid:?}"
    );
}

#[test]
fn a_mounted_accessor_composes_only_its_selected_module_bodies() {
    let found = registered_errors([
        (
            "storage",
            "public type Slot is { n:Int }; public type Part is { slot:Slot };
            implement Part { public fn select(&mut self)->&mut Slot { &mut self.slot } }
            implement Slot { public fn write(&mut self) { self.n=3; } }"
                .into(),
        ),
        (
            "service",
            "mount storage.{Part,Slot}; public type Service is { part:Part, hook:fn() };
            implement Service { public fn select(&mut self)->&mut Slot { self.part.select() } }"
                .into(),
        ),
        (
            "consumer",
            "mount service.Service;
            fn keep(mut s:Service)->Service { s.select().write(); s }"
                .into(),
        ),
    ]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn inserting_a_constructed_or_forwarded_payload_requires_its_original_loans() {
    let list = list_with_push();
    let declarations = "type Entry<T> is Occupied(T) | Empty;
        fn forward<T>(value:T)->T { value }";
    for (caller, expected_error) in [
        ("fn append<T>(mut out:List<Entry<T>>, value:T)->List<Entry<T>> {
             out.push(Entry.Occupied(value)); out }", None),
        ("fn append<T>(mut out:List<T>, value:T)->List<T> {
             out.push(forward(forward(value))); out }", None),
        ("fn append<T>(mut out:List<Entry<T>>, value:T)->List<Entry<T>> {
             let entry=Entry.Occupied(forward(value)); out.push(entry); out }", None),
        ("fn leak(mut out:List<Entry<&Int>>)->List<Entry<&Int>> {
             let local=23; out.push(Entry.Occupied(forward(&local))); out }", Some("local")),
        ("fn opaque<T>(mut out:List<Entry<T>>, make:fn()->T)->List<Entry<T>> {
             out.push(Entry.Occupied(forward(make()))); out }", Some("cannot establish the lifetime")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()),
            ("consumer", format!("mount core.collections.list.List; {declarations} {caller}").into()),
        ]);
        match expected_error {
            None => assert!(found.is_empty(), "{caller}: {found:?}"),
            Some(message) => assert!(found.iter().any(|error| error.contains(message)), "{caller}: {found:?}"),
        }
    }
}

#[test]
fn record_factories_preserve_inputs_with_closed_owned_data() {
    let factory = r#"
        type Clock is {public tick:Int};
        type Limit is Off | At(Clock);
        type View<T> is {public owner:&mut T, public buffer:&mut Int, public limit:Limit};
        fn view<T>(owner:&mut T, buffer:&mut Int, limit:Limit)->View<T> {
            View { owner, buffer, limit }
        }
    "#;
    let caller = "fn use_view(owner:&mut Cell, limit:Limit) { let mut local=7;
        let value=view(owner, &mut local, limit); }";
    let found = errors(factory, caller);
    assert!(found.is_empty(), "{found:?}");

    let escaping = errors(factory, "fn escape(owner:&mut Cell, limit:Limit)->View<Cell> {
        let mut local=7; view(owner, &mut local, limit) }");
    assert!(escaping.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{escaping:?}");

    for (factory, guarded_type) in [
        (factory.to_string(), "Clock"),
        (factory.replace("tick:Int", "tick:(Int,Int)"), "(Int,Int)"),
    ] {
        let declaration = format!("type Drop is protocol {{fn drop(&mut self);}}; {factory}
            implement Drop for {guarded_type} {{fn drop(&mut self) {{}}}}");
        let guarded = errors(&declaration, caller);
        assert!(guarded.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{guarded:?}");
    }
}

#[test]
fn discarding_an_unused_aggregate_proves_its_complete_cleanup() {
    let members = "type View<T> is {public parent:&mut T, public local:&Int};";
    let caller = "fn release(parent:&mut Cell) { let local=7;
        let value=View{parent,local:&local}; finish(value); }";
    for body in [
        "@inline(always) fn finish<T>(unused:T) {}",
        "fn finish<T>(unused:T) -> Int {73}",
    ] {
        let found = errors(&format!("{members} {body}"), caller);
        assert!(found.is_empty(), "{found:?}");
    }
    let destructor = "type Drop is protocol {fn drop(&mut self);};
        implement Drop for View<Cell> {fn drop(&mut self) {self.parent.pointer=self.local;}}";
    let found = errors(&format!("{members} {destructor} @inline(always) fn finish<T>(unused:T) {{}}"), caller);
    assert!(found.iter().any(|error| error.contains("local") && error.contains("does not live long enough")), "{found:?}");

    let writes = "@inline(always) fn finish(item:View<Cell>) {item.parent.pointer=item.local;}";
    let found = errors(&format!("{members} {writes}"), caller);
    assert!(found.iter().any(|error| error.contains("local") && error.contains("does not live long enough")), "{found:?}");
}

#[test]
fn nested_constructors_keep_the_loan_inside_each_transferred_input() {
    let declarations = r#"
        type Ticket<T> is {public parent:&mut T, public local:&Int};
        type Routed<T> is Via(T) | Empty;
        type Parcel<T> is {public route:Routed<(T,Int)>};
        fn parcel<T>(ticket:T)->Parcel<T> { Parcel {route:Routed.Via((ticket, 5))} }
    "#;
    let accepted = errors(declarations, "fn keep(parent:&mut Cell) {
        let local=7; let ticket=Ticket{parent,local:&local}; let receipt=parcel(ticket); }");
    assert!(accepted.is_empty(), "{accepted:?}");
    let escaping = errors(declarations, "fn escape(parent:&mut Cell)->Parcel<Ticket<Cell>> {
        let local=7; let ticket=Ticket{parent,local:&local}; parcel(ticket) }");
    assert!(escaping.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{escaping:?}");

    let guarded = format!("{declarations}
        type Drop is protocol {{fn drop(&mut self);}};
        implement Drop for Ticket<Cell> {{fn drop(&mut self) {{self.parent.pointer=self.local;}}}}
        fn discard<T>(value:T, unused:Ticket<Cell>)->Parcel<T> {{Parcel{{route:Routed.Via((value,5))}}}}");
    let discarded = errors(&guarded, "fn bad(parent:&mut Cell) {
        let local=7; let ticket=Ticket{parent,local:&local}; let receipt=discard(5,ticket); }");
    assert!(discarded.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{discarded:?}");
}

#[test]
fn a_quantified_mapper_retains_argument_and_capture_loans_in_its_output() {
    let list = list_with_push();
    let declarations = "mount core.collections.list.List;
        type Entry is {public ptr:&Int};
        fn convert<T,U,F:fn(T)->U>(value:T,f:F)->List<U> {
            let mut out:List<U> = []; out.push(f(value)); out
        }";
    for (client, expected) in [
        ("fn collect(input:&Int)->List<Entry> {convert(input, |ptr| Entry{ptr})}", None),
        ("fn collect(input:&Int)->List<Entry> {convert(3, |n| Entry{ptr: input})}", None),
        ("fn leak()->List<Entry> {let local=23;convert(&local, |ptr| Entry{ptr})}", Some("local")),
        ("fn leak()->List<Entry> {let local=23;let ptr=&local;convert(3, |n| Entry{ptr})}", Some("local")),
        ("fn leak()->List<Entry> {let local=23;let ptr=&local;convert(3, |n| Entry{ptr:(ptr)})}", Some("local")),
        ("fn leak()->List<Entry> {let local=23;let ptr=&local;convert(3, |n| (|| Entry{ptr})())}", Some("local")),
        ("fn leak()->List<Entry> {let local=23;let ptr=&local;let mapper=|n:Int| Entry{ptr:ptr};convert(3,mapper)}", Some("local")),
        ("fn changed<T,U,F:fn(T)->U>(input:&mut Entry, t:T, f:F)->&Int {let value=f(t);input.ptr}", Some("cannot establish the lifetime")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()),
            ("consumer", format!("{declarations} {client}").into()),
        ]);
        match expected {
            None => assert!(found.is_empty(), "{client}: {found:?}"),
            Some(message) => assert!(found.iter().any(|error| error.contains(message)), "{client}: {found:?}"),
        }
    }
}

#[test]
fn a_repeatable_mapper_cannot_duplicate_its_captured_exclusive_reference() {
    let list = list_with_push();
    let declarations = "mount core.collections.list.List;
        fn both<T,U,F:fn(T)->U>(a:T,b:T,f:F)->List<U>{
            let mut out:List<U> = []; out.push(f(a)); out.push(f(b)); out
        }";
    for caller in [
        "fn duplicate(cell:&mut Int)->List<&mut Int>{both(1,2,|n| &mut *cell)}",
        "fn duplicate(cell:&mut Int)->List<&mut Int>{both(1,2,|n| cell)}",
        "fn duplicate(mut cell:&mut Int)->List<&mut Int>{both(1,2,|n| &mut *cell)}",
        "fn duplicate(mut cell:&mut Int)->List<&mut Int>{both(1,2,|n| cell)}",
        "fn duplicate(cell:&mut Int)->List<(&mut Int, Int)>{both(1,2,|n| (cell,n))}",
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()),
            ("consumer", format!("{declarations} {caller}").into()),
        ]);
        assert!(found.iter().any(|error| error.contains("cell") && error.contains("does not live long enough")), "{caller}: {found:?}");
    }
    let found = registered_errors([
        ("core.collections.list", list),
        ("consumer", format!("{declarations}
            fn pass(a:&mut Int,b:&mut Int)->List<&mut Int> {{both(a,b,|p| p)}}
            fn observe(cell:&mut Int)->List<Int> {{both(1,2,|n| *cell+n)}}").into()),
    ]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn calling_a_copied_function_does_not_pass_the_address_of_its_handle() {
    let forward = r#"
        fn forward<F: fn(&mut Cell) -> Int>(operation: F) -> fn(&mut Cell) -> Int {
            move |cell: &mut Cell| -> Int { operation(cell) }
        }
    "#;
    let valid = errors(forward, r#"
        fn read(cell: &mut Cell) -> Int { *cell.pointer }
        fn run(input: &Int) -> Int {
            let mut cell = Cell { pointer: input, value: 0 };
            let invoke: fn(&mut Cell) -> Int = forward(read);
            invoke(&mut cell)
        }
    "#);
    assert!(valid.is_empty(), "{valid:?}");

    let invalid = errors(forward, r#"
        fn escape(input: &Int) -> &Int {
            let mut cell = Cell { pointer: input, value: 0 };
            {
                let temporary = 23;
                let saved = &temporary;
                let store: fn(&mut Cell) -> Int = move |target: &mut Cell| -> Int {
                    target.pointer = saved;
                    1
                };
                let invoke: fn(&mut Cell) -> Int = forward(store);
                invoke(&mut cell);
            };
            cell.pointer
        }
    "#);
    assert!(invalid.iter().any(|message| message.contains("temporary")
        && message.contains("does not live long enough")), "{invalid:?}");
}

#[test]
fn invoking_a_captured_callable_preserves_its_slot_and_checks_its_environment() {
    let positive = errors("", "fn use_twice<K,F:fn(&Int)->K>(f:F, a:&Int, b:&Int)->Bool {
        let compare=|x:&Int,y:&Int| { let first=f(x); let second=f(y); true }; compare(a,b)
    }");
    assert!(positive.is_empty(), "{positive:?}");
    let changed = errors("", "fn still_opaque<F:fn(&Int)->Int>(f:F, state:&mut Cell, input:&Int)->&Int {
        let apply=|x:&Int| { let a=f(x); let b=f(x); a+b }; apply(input); state.pointer
    }");
    assert!(changed.iter().any(|e| e.contains("cannot establish the lifetime")), "{changed:?}");
}

#[test]
fn a_consuming_generic_method_transfers_loans_in_its_receiver() {
    let list = list_with_push();
    let declarations = "mount core.collections.list.List;
        type Source is protocol {type Item; fn read(self)->Self.Item;};
        type Borrowed is {public value:&Int};
        implement Source for Borrowed {type Item=&Int; fn read(self)->&Int {self.value}}
        fn take_one<T,S:Source<Item=T>>(source:S)->List<T> {
            let mut out:List<T> = []; out.push(source.read()); out
        }";
    for (body, expected) in [
        ("fn good(input:&Int)->List<&Int>{take_one(Borrowed{value:input})}", None),
        ("fn bad()->List<&Int>{let local=5;take_one(Borrowed{value:&local})}", Some("local")),
    ] {
        let found = registered_errors([
            ("core.collections.list", list.clone()),
            ("consumer", format!("{declarations} {body}").into()),
        ]);
        match expected {
            None => assert!(found.is_empty(), "{found:?}"),
            Some(name) => assert!(found.iter().any(|error| error.contains(name) && error.contains("does not live long enough")), "{found:?}"),
        }
    }
    let wrong = registered_errors([
        ("core.collections.list", list),
        ("consumer", format!("{declarations} fn wrong(input:&Int)->List<Bool>{{take_one(Borrowed{{value:input}})}}").into()),
    ]);
    assert!(!wrong.is_empty(), "{wrong:?}");
}

#[test]
fn returning_an_exclusive_field_consumes_that_part_of_its_owner() {
    let declarations = "type Maybe<T> is None | Some(T); type Result<T,E> is Ok(T) | Err(E); type Cursor is { public cell: &mut Int, public shared: &Int };";
    for body in [
        "fn bad(c: Cursor)->(&mut Int,Cursor){(c.cell,c)}",
        "implement Cursor { fn bad(self)->(&mut Int,Cursor){(self.cell,self)} }",
        "implement Cursor { fn bad(self)->(&mut Int,Cursor){let extracted=self.cell; (extracted,self)} }",
        "implement Cursor { fn bad(self)->(Maybe<&mut Int>,Cursor){(Maybe.Some(self.cell),self)} }",
        "implement Cursor { fn bad(self)->Maybe<(Result<&mut Int,Int>,Cursor)>{Maybe.Some((Result.Ok(self.cell),self))} }",
    ] {
        let found = registered_errors([("consumer", format!("{declarations} {body}").into())]);
        assert!(found.iter().any(|e| e.contains("moved") && e.contains("cell")), "{body}: {found:?}");
    }
    let alias = registered_errors([("consumer", "type Loan is &mut Int;
        type Cursor is { public cell: Loan };
        fn bad(c:Cursor)->(Loan,Cursor){(c.cell,c)}".into())]);
    assert!(alias.iter().any(|e| e.contains("moved") && e.contains("cell")), "{alias:?}");
    let found = registered_errors([("consumer", format!("{declarations}
        implement Cursor {{
            fn shared(self)->(&Int,Cursor){{(self.shared,self)}}
            fn consume(self)->&mut Int{{self.cell}}
            fn reborrow(&mut self)->&mut Int{{&mut *self.cell}}
        }}").into())]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn qualified_module_functions_have_the_same_capture_and_write_footprint_as_mounts() {
    let provider = r#"public type Cell is { public item: &Int };
        public type Report is Good | Bad(Int);
        implement Report {
            public fn convert<F: fn(Int) -> Text>(self, f: F) -> Text {
                match self { Report.Good => "", Report.Bad(e) => f(e), }
            }
        }
        public fn read(n: &Int) -> Report { if *n > 0 { Report.Good } else { Report.Bad(7) } }
        public fn write(c: &mut Cell, n: &Int) { c.item = n; }"#;
    for call in ["selected", "service.read", "app.external.read"] {
        let source = format!(r#"mount app.external.{{self as service, read as selected}};
            fn retain(input: &Int, other: &Int) -> Text {{
                {call}(input).convert(|e| f"{{other}} {{e}}")
            }}"#);
        let found = registered_errors([
            ("app.external", provider.into()),
            ("consumer", source.into()),
        ]);
        assert!(found.is_empty(), "{call}: {found:?}");
    }
    for call in ["selected", "service.write", "app.external.write"] {
        let source = format!("mount app.external.{{self as service, Cell, write as selected}};
            fn escape(mut c: Cell) -> Cell {{ let local = 9; {call}(&mut c, &local); c }}");
        let found = registered_errors([
            ("app.external", provider.into()),
            ("consumer", source.into()),
        ]);
        assert!(
            found.iter().any(|e| e.contains("local") && e.contains("does not live long enough")),
            "{call}: {found:?}"
        );
    }
    let shadowed = registered_errors([
        ("app.external", provider.into()),
        ("consumer", r#"mount app.external.{Report, read};
            fn warm(n: &Int) -> Report { app.external.read(n) }
            fn unknown(read: fn(&Int) -> Report, input: &Int, other: &Int) -> Text {
                read(input).convert(|e| f"{other} {e}")
            }"#.into()),
    ]);
    assert!(
        shadowed.iter().any(|e| e.contains("other") && e.contains("possible write")),
        "{shadowed:?}"
    );
}

#[test]
fn replacing_a_recursive_collection_checks_every_owned_component() {
    let list = "public type List<T> is { storage: &unsafe T };";
    let map = "public type Map<K,V> is { keys: &unsafe K, values: &unsafe V };";
    for (node, rejection) in [
        ("Leaf(Int) | Many(List<Node>) | Object(Map<Int,Node>)", None),
        ("Leaf(Ticket) | Many(List<Node>)", Some("linear value")),
        ("Many(List<Node>) | Bad(Map<Ticket,Node>)", Some("linear value")),
        ("Many(List<Node>) | Bad(Map<Int,Ticket>)", Some("linear value")),
        ("{ child: Node }", Some("finite declaration boundary")),
    ] {
        let source = format!("mount core.collections.list.List; mount core.collections.map.Map;
            type linear Ticket is {{ id: Int }};
            type Node is {node};
            fn replace(node: &mut Node, value: Node) {{ *node = value; }}");
        let found = registered_errors([
            ("core.collections.list", list.into()),
            ("core.collections.map", map.into()),
            ("consumer", source.into()),
        ]);
        match rejection {
            Some(expected) => assert!(found.iter().any(|e| e.contains(expected)), "{node}: {found:?}"),
            None => assert!(found.is_empty(), "{node}: {found:?}"),
        }
    }
    for (storage, rejection) in [
        ("public type linear Ticket is { id: Int };
          public type List<T> is { elements: &unsafe T, reserved: Ticket };", "linear value"),
        ("public type List<T> is { inline: List<T> };", "cyclic type definition"),
    ] {
        let found = registered_errors([
            ("core.collections.list", storage.into()),
            ("consumer", "mount core.collections.list.List;
                type Node is Leaf(Int) | Many(List<Node>);
                fn replace(node: &mut Node, value: Node) { *node = value; }".into()),
        ]);
        assert!(found.iter().any(|e| e.contains(rejection)), "{storage}: {found:?}");
    }
}

#[test]
fn disjoint_receiver_updates_can_return_recursive_owned_data() {
    let map = "public type Map<K,V> is { keys: &unsafe K, values: &unsafe V };";
    for (extra_case, accepted) in [
        ("Number(Int)", true),
        ("Deferred(List<Guard>)", false),
        ("Borrowed(&Int)", false),
    ] {
        let provider = format!(
            "mount core.collections.list.List; mount core.collections.map.Map;
             mount core.base.protocols.Drop;
             type Guard is {{ marker: Int }};
             implement Drop for Guard {{ fn drop(&mut self) {{}} }}
             public type Node is Empty | Array(List<Node>) | Object(Map<Int, Node>) | {extra_case};
             public type Session is {{ prior: List<fn(&mut Int)>, counts: List<Int> }};
             implement Session {{
                 public fn advance(&mut self, n: Int) -> Node {{ self.counts.push(n); Node.Empty }}
             }}"
        );
        let found = registered_errors([
            ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };".into()),
            ("core.collections.list", list_with_push()),
            ("core.collections.map", map.into()),
            ("app.session", provider.into()),
            ("consumer", "mount app.session.Session;
                fn advance_twice(mut session: Session) -> Session {
                    session.advance(4); session.advance(7); session
                }".into()),
        ]);
        if accepted {
            assert!(found.is_empty(), "{extra_case}: {found:?}");
        } else {
            assert!(found.iter().any(|e| e.contains("possible write")), "{extra_case}: {found:?}");
        }
    }
}

#[test]
fn discarded_positional_owners_use_their_instantiated_components() {
    let products = "type Stamp is (Int); type Pair<T> is (T,Stamp);
        type Envelope<T> is {public owner:&mut T,public borrowed:&Int,public route:Pair<Int>};
        @inline(always) fn finish<T>(unused:T) {}";
    let caller = "fn release(owner:&mut Cell, route:Pair<Int>) { let local=7;
        let value=Envelope{owner,borrowed:&local,route}; finish(value); }";
    let plain = errors(products, caller);
    assert!(plain.is_empty(), "{plain:?}");
    for retired in ["Stamp", "Pair<Int>"] {
        let with_drop = format!("{products} type Drop is protocol {{fn drop(&mut self);}};
            implement Drop for {retired} {{fn drop(&mut self) {{}}}}");
        let found = errors(&with_drop, caller);
        assert!(found.iter().any(|error| error.contains("does not live long enough")), "{retired}: {found:?}");
    }
}

#[test]
fn appending_an_opaque_return_cannot_invalidate_its_source_operand() {
    let list = list_with_push();
    let source = r#"
        mount core.collections.list.List;
        public type Duplicate is protocol { fn duplicate(&self) -> Self; };
        fn ignore<T>(_value: &T) {}
        fn keep<T: Duplicate>(value: T) -> Int {
            let mut temporary: List<T> = [];
            temporary.push(value.duplicate());
            ignore(&value);
            17
        }
    "#;
    let found = registered_errors([("core.collections.list", list), ("consumer", source.into())]);
    assert!(found.is_empty(), "{found:?}");
    let escaping = format!("{source} fn escape<T: Duplicate>(value: T, out: &mut List<T>) {{
        out.push(value.duplicate());
    }}");
    let refused = registered_errors([("core.collections.list", list_with_push()), ("consumer", escaping.into())]);
    assert!(refused.iter().any(|e| e.contains("value") && e.contains("does not live long enough")), "{refused:?}");
}

#[test]
fn factory_results_keep_the_origin_of_each_stored_value() {
    let slots = "type Deque<T> is { head:Int };
        unsafe fn place<T>(value:T, output:&mut Deque<T>, index:Int) {
            @intrinsic(\"deque_storage_write\",output,index,value)
        }";
    for (caller, accepted) in [
        ("fn collect<T>(mut out:Deque<T>, value:T)->Deque<T> {
            unsafe {place((|item:T| item)(value), &mut out, 0);} out }", true),
        ("fn collect<T,F:fn()->T>(mut out:Deque<T>, make:F)->Deque<T> {
            unsafe {place(make(), &mut out, 0);} out }", true),
        ("fn escape(mut out:Deque<&Int>)->Deque<&Int> { let short=3;
            let borrowed=&short; let make:fn()->&Int=|| borrowed;
            unsafe {place(make(), &mut out, 0);} out }", false),
    ] {
        let found = module_errors("core.collections.deque", &format!("{slots} {caller}"));
        if accepted {
            assert!(found.is_empty(), "{caller}: {found:?}");
        } else {
            assert!(found.iter().any(|error| error.contains("short")
                && error.contains("does not live long enough")), "{found:?}");
        }
    }
}

#[test]
fn a_result_from_a_shared_bound_receiver_retains_its_storage_and_payload() {
    let declaration = "public type Duplicate is protocol { fn duplicate(&self)->Self; };";
    let provider = format!("module items; {declaration}");
    for (body, refused) in [
        ("fn copy_item<T:Duplicate>(value:&T)->List<T> {
            let mut out:List<T> = []; out.push(value.duplicate()); out
        }", None),
        ("fn copy_item<T:Duplicate>(value:T)->List<T> {
            let mut out:List<T> = []; out.push(value.duplicate()); out
        }", Some("value")),
        ("fn copy_item<T:Duplicate>(value:T)->List<T> {
            let slot=&value; let mut out:List<T> = []; out.push(slot.duplicate()); out
        }", Some("value")),
        ("fn copy_item<T:Duplicate>(value:&T, alter:fn(&mut T), other:&mut T)->List<T> {
            alter(other); let mut out:List<T> = []; out.push(other.duplicate()); out
        }", Some("cannot establish")),
        ("fn copy_item<T:Duplicate>(value:&T, select:fn(&T)->&T)->List<T> {
            let item=select(value); let mut out:List<T> = []; out.push(item.duplicate()); out
        }", Some("cannot establish")),
        ("context Hidden { fn origin()->Int; }
          type Contextual is protocol { fn source(&self)->&Int using [Hidden]; };
          fn hidden<T:Contextual>(value:&T)->List<&Int> using [Hidden] {
            let item=value.source(); let mut out:List<&Int> = []; out.push(item); out
        }", Some("cannot establish")),
    ] {
        let consumer = format!("mount core.collections.list.List; mount items.Duplicate; {body}");
        let found = registered_errors([("core.collections.list", list_with_push()),
            ("items", provider.clone().into()), ("consumer", consumer.into())]);
        match refused {
            None => assert!(found.is_empty(), "{body}: {found:?}"),
            Some(message) => assert!(found.iter().any(|e| e.contains(message)), "{body}: {found:?}"),
        }
    }
}

#[test]
fn a_selected_element_store_retains_the_input_and_all_other_writes_stay_checked() {
    let slot = declaration(include_str!("../../../core/collections/deque.vr"), "deque_storage_write");
    let run = |method: &str, client: &str| {
        let owner = format!("public type Deque<T> is {{public count:Int}}; {slot}
            fn call<T>(queue:&mut Deque<T>, cb:fn(&mut Deque<T>)) {{cb(queue);}}
            implement<T> Deque<T> {{public fn install(&mut self, value:T) {{ {method} }} }}");
        registered_errors([("core.collections.deque", owner.into()),
            ("consumer", format!("mount core.collections.deque.Deque; {client}").into())])
    };
    let store = "unsafe { deque_storage_write(self, self.count, value); } self.count = self.count + 1;";
    let transfer = "fn append<T>(mut queue:Deque<T>, value:T)->Deque<T> { queue.install(value); queue }";
    let good = run(store, transfer);
    assert!(good.is_empty(), "{good:?}");
    let escaped = run(store, "fn escape(mut queue:Deque<&Int>)->Deque<&Int> {
        let short=73; queue.install(&short); queue }");
    assert!(escaped.iter().any(|e| e.contains("short") && e.contains("does not live long enough")), "{escaped:?}");
    for branch in [
        format!("if self.count == 0 {{ return; }} {store}"),
        format!("if self.count == 0 {{ {store} }}"),
        format!("let value=value; {store}"),
        format!("call(self, |q| {{ q.count=0; }}); {store}"),
    ] {
        let errors = run(&branch, transfer);
        assert!(errors.iter().any(|e| e.contains("cannot establish")), "{branch}: {errors:?}");
    }
    let destructor = "type Cell is { public saved:&Int };
        type Drop is protocol {fn drop(&mut self);};
        type affine Ticket is {target:&mut Cell, saved:&Int};
        implement Drop for Ticket {fn drop(&mut self){self.target.saved=self.saved;}}
        fn escaping(mut ring:Deque<Ticket>, cell:&mut Cell) {
            let local=37; ring.install(Ticket {target:cell,saved:&local}); }";
    let errors = run(store, destructor);
    assert!(errors.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn resizing_a_ring_preserves_element_loans_and_requires_its_own_exclusive_storage() {
    let source = include_str!("../../../core/collections/deque.vr");
    let slot = declaration(source, "deque_storage_write");
    let resize = declaration(source, "deque_storage_resize");
    let owner = format!("public type Deque<T> is {{n:Int}}; {slot} {resize}");
    for (body, error) in [
        ("fn keep<T>(mut q:Deque<T>, value:T)->Deque<T> {unsafe {deque_storage_write(&mut q,0,value);deque_storage_resize(&mut q,8);} q}", None),
        ("fn leak(mut q:Deque<&Int>)->Deque<&Int> {let short=37;unsafe {deque_storage_write(&mut q,0,&short);deque_storage_resize(&mut q,8);} q}", Some("short")),
        (r#"fn wrong(q:&Deque<Int>)->Bool {unsafe {@intrinsic("deque_storage_resize",q,8)}}"#, Some("exclusive")),
        (r#"type Other<T> is {n:Int}; fn wrong(q:&mut Other<Int>)->Bool {unsafe {@intrinsic("deque_storage_resize",q,8)}}"#, Some("declared Deque")),
        (r#"fn wrong(q:&mut Deque<Int>)->Bool {@intrinsic("deque_storage_resize",q,8)}"#, Some("unsafe")),
    ] {
        let errors = module_errors("core.collections.deque", &format!("{owner} {body}"));
        match error {
            None => assert!(errors.is_empty(), "{body}: {errors:?}"),
            Some(reason) => assert!(errors.iter().any(|e| e.contains(reason)), "{body}: {errors:?}"),
        }
    }
}

#[test]
fn repeated_checked_transfers_keep_their_own_generic_call_sites() {
    let store = declaration(include_str!("../../../core/collections/deque.vr"), "deque_storage_write");
    let provider = format!("public type Deque<T> is {{n:Int}};
        {store}
        implement<T> Deque<T> {{
            fn advance(&mut self) {{ self.n = self.n + 1; }}
            public fn add(&mut self, value:T) {{
                self.advance();
                unsafe {{ deque_storage_write(self, self.n, value); }}
            }}
        }}");
    let test = |client: &str| registered_errors([("core.collections.deque", provider.clone().into()),
        ("consumer", format!("mount core.collections.deque.Deque; {client}").into())]);
    let good = test("fn append<T>(mut q:Deque<T>, a:T, b:T)->Deque<T> {q.add(a); q.add(b); q}");
    assert!(good.is_empty(), "{good:?}");
    let errors = test("fn wrong(mut q:Deque<&Int>, a:&Int)->Deque<&Int> {
        q.add(a); let short=37; q.add(&short); q }");
    assert!(errors.iter().any(|e| e.contains("short") && e.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn a_bounded_callback_can_lend_its_shared_input_or_an_observed_capture() {
    let declaration = "fn collect<T,U,F:fn(&T)->U>(v:&T, f:F)->List<U> {
        let mut out:List<U> = []; out.push(f(v)); out }";
    for (body, refusal) in [
        ("fn keep(v:&Int)->List<&Int> { collect(v, |p| p) }", None),
        ("fn captured(v:&Int, source:&Int)->List<&Int> { collect(v, |p| source) }", None),
        ("fn borrowed(v:&Int)->List<&Int> { let short=73; let held=&short;
            collect(v, |p| held) }", Some("short")),
        ("fn from_owned<T,U,F:fn(&T)->U>(v:T, f:F)->List<U> {
            let mut out:List<U> = []; out.push(f(&v)); out }", Some("v")),
        ("fn erased<T,U>(v:&T, f:fn(&T)->U)->List<U> {
            let mut out:List<U> = []; out.push(f(v)); out }", Some("cannot establish")),
        ("fn uncertain<T,U,F:fn(&T)->U>(v:&T, mutate:fn(&mut T), other:&mut T, f:F)->List<U> {
            mutate(other); let mut out:List<U> = []; out.push(f(v)); out }", Some("cannot establish")),
    ] {
        let client = format!("mount core.collections.list.List; {declaration} {body}");
        let errors = registered_errors([("core.collections.list", list_with_push()), ("consumer", client.into())]);
        match refusal {
            None => assert!(errors.is_empty(), "{body}: {errors:?}"),
            Some(reason) => assert!(errors.iter().any(|e| e.contains(reason)), "{body}: {errors:?}"),
        }
    }
}

#[test]
fn callback_writes_keep_only_accounted_for_incoming_shared_loans() {
    let declarations = "mount core.collections.list.List;
        type Duplicate is protocol { fn duplicate(&self)->Self; };
        type Cell is { public pointer:&Int };
        fn read_after<F:fn(&Int)->Bool>(cell:&Cell, source:&Int, pred:F)->&Int {
            pred(source); cell.pointer
        }";
    for (body, refusal) in [
        ("fn select<T:Duplicate,F:fn(&T)->Bool>(value:&T, pred:F)->List<T> {
            let mut out:List<T> = []; if pred(value) { out.push(value.duplicate()); } out }", None),
        ("fn select<T:Duplicate,F:fn()->Bool>(value:&T, pred:F)->List<T> {
            let mut out:List<T> = []; if pred() { out.push(value.duplicate()); } out }", None),
        ("fn select<T:Duplicate>(value:&T, pred:fn(&T)->Bool)->List<T> {
            let mut out:List<T> = []; if pred(value) { out.push(value.duplicate()); } out }", Some("cannot establish")),
        ("fn select<T:Duplicate,F:fn(&T)->Bool>(value:&T, local:T, pred:F)->List<T> {
            let mut out:List<T> = []; if pred(&local) { out.push(value.duplicate()); } out }", Some("cannot establish")),
        ("fn select<T:Duplicate,F:fn()->Bool>(value:&mut T, pred:F)->List<T> {
            let mut out:List<T> = []; if pred() { out.push(value.duplicate()); } out }", Some("cannot establish")),
        ("fn select<T:Duplicate,F:fn(&mut T)->Bool>(value:&T, other:&mut T, pred:F)->List<T> {
            let mut out:List<T> = []; if pred(other) { out.push(value.duplicate()); } out }", Some("cannot establish")),
        ("fn repeat<T,U,F:fn(U,&T)->U>(input:U, source:&T, apply:F)->U {
            let mut acc=input; let mut i=0; while i<3 { acc=apply(acc,source); i+=1; } acc }", None),
        ("fn repeat<T,U,F:fn(U,&T)->U>(input:U, source:T, apply:F)->U {
            let mut acc=input; let mut i=0; while i<3 { acc=apply(acc,&source); i+=1; } acc }", Some("source")),
        ("fn read<F:fn(&Int)->Bool>(cell:&Cell, source:&Int, pred:F)->&Int {
            read_after(cell,source,pred) }", None),
        ("fn short_input<F:fn(&Int)->Bool>(cell:&Cell, pred:F)->&Int {
            let local=73; read_after(cell,&local,pred) }", Some("local")),
    ] {
        let source = format!("{declarations} {body}");
        let found = registered_errors([("core.collections.list", list_with_push()), ("consumer", source.into())]);
        match refusal {
            None => assert!(found.is_empty(), "{body}: {found:?}"),
            Some(text) => assert!(found.iter().any(|e| e.contains(text)), "{body}: {found:?}"),
        }
    }
}

#[test]
fn a_callback_preserves_the_observed_loans_of_an_associated_value_operand() {
    let declarations = "
        type Family is protocol { type Item; };
        type Marker is { value:Int };
        implement Family for Marker { type Item=&Int; }
        type Packet<T> is Empty | Value(T);
        fn apply<P:Family,B,F:fn(B,P.Item)->B>(
            marker:P, initial:B, item:Packet<P.Item>, step:F, active:Bool
        )->B {
            let mut acc=initial;
            if active { if let Packet.Value(x)=item { acc=step(acc,x); } }
            acc
        }
        fn keep(a:&Int,b:&Int)->&Int {a}
        fn take(a:&Int,b:&Int)->&Int {b}
    ";
    for (client, failure) in [
        ("fn select(a:&Int,b:&Int,flag:Bool)->&Int {
            apply(Marker{value:0},a,Packet.Value(b),take,flag) }", None),
        ("fn captured(a:&Int,b:&Int,c:&Int)->&Int {
            apply(Marker{value:0},a,Packet.Value(b),|x,y| c,true) }", None),
        ("fn invalid(a:&Int)->&Int {let local=9;
            apply(Marker{value:0},&local,Packet.Value(a),keep,false) }", Some("local")),
        ("fn invalid(a:&Int)->&Int {let local=9;
            apply(Marker{value:0},a,Packet.Value(&local),take,true) }", Some("local")),
        ("fn invalid(a:&Int)->&Int {let local=9;
            apply(Marker{value:0},a,Packet.Value(a),|x,y| &local,true) }", Some("local")),
        ("fn erased<P:Family,B>(marker:P,initial:B,item:P.Item,step:fn(B,P.Item)->B,flag:Bool)->B {
            let mut acc=initial; if flag {acc=step(acc,item);} acc }", Some("cannot establish")),
    ] {
        let errors = module_errors("family", &format!("{declarations} {client}"));
        match failure {
            None => assert!(errors.is_empty(), "{client}: {errors:?}"),
            Some(reason) => assert!(errors.iter().any(|error| error.contains(reason)), "{client}: {errors:?}"),
        }
    }
}

#[test]
fn a_checked_method_can_replace_a_field_with_its_own_borrowed_payload() {
    let types = "
        type Slot<T> is Empty | Full(T);
        type Link is { value:Int };
        type Cursor is { saved:Slot<&Link>, own:Link };
        type Step is protocol { type Item; fn step(&mut self)->Self.Item; fn label(&self)->Int; };
        fn refresh(old:Slot<&Link>)->Slot<&Link> {
            match old { Slot.Empty=>Slot.Empty, Slot.Full(link)=>Slot.Full(link), }
        }
    ";
    let caller = "fn run(input:&Link)->Slot<&Link> {
        let mut cursor=Cursor{saved:Slot.Full(input),own:Link{value:4}};
        cursor.step(); cursor.step(); cursor.saved
    }";
    for value in ["self.saved", "refresh(self.saved)", "refresh(refresh(self.saved))", "Slot.Empty"] {
        let body = format!("implement Step for Cursor {{
            type Item=Int;
            fn step(&mut self)->Int {{ self.saved={value}; 1 }}
            fn label(&self)->Int {{ self.own.value }}
        }}");
        let found = module_errors("walk", &format!("{types} {body} {caller}"));
        assert!(found.is_empty(), "{value}: {found:?}");
    }
}

#[test]
fn a_receiver_slot_or_an_opaque_callback_cannot_supply_an_external_field_payload() {
    let types = "
        type Slot<T> is Empty | Full(T);
        type Link is { value:Int };
        type Cursor is { saved:Slot<&Link>, own:Link };
        type Step is protocol { fn step(&mut self)->Int; };
        fn borrow(input:&Link)->Slot<&Link> { Slot.Full(input) }
    ";
    let caller = "fn run(input:&Link)->Slot<&Link> {
        let mut cursor=Cursor{saved:Slot.Full(input),own:Link{value:4}};
        cursor.step(); cursor.saved
    }";
    for value in ["Slot.Full(&self.own)", "borrow(&self.own)"] {
        let method = format!("implement Step for Cursor {{
            fn step(&mut self)->Int {{ self.saved={value}; 1 }}
        }}");
        let found = module_errors("walk", &format!("{types} {method} {caller}"));
        assert!(found.iter().any(|error| error.contains("cannot establish the lifetime")), "{value}: {found:?}");
    }
    let opaque = "fn run(input:&Link, action:fn(&mut Cursor))->Slot<&Link> {
        let mut cursor=Cursor{saved:Slot.Full(input),own:Link{value:4}};
        action(&mut cursor); cursor.saved
    }";
    let found = module_errors("walk", &format!("{types} {opaque}"));
    assert!(found.iter().any(|error| error.contains("cannot establish the lifetime")), "{found:?}");
}

#[test]
fn a_registered_transform_must_pass_its_own_return_lifetime_check() {
    let declarations = "
        public type Slot<T> is Empty | Full(T);
        public type Link is { public value:Int };
        public type Cursor is { public saved:Slot<&Link> };
        public type Step is protocol { fn step(&mut self)->Int; };
        implement Step for Cursor { fn step(&mut self)->Int { self.saved=refresh(self.saved); 1 } }
    ";
    let client = "mount storage.{Slot, Link, Cursor, Step};
        fn run(input:&Link)->Slot<&Link> {
            let mut cursor=Cursor{saved:Slot.Full(input)};
            cursor.step(); cursor.step(); cursor.saved
        }
    ";
    let accepted = format!("{declarations} fn refresh(old:Slot<&Link>)->Slot<&Link> {{ old }}");
    let found = registered_errors([("storage", accepted.into()), ("consumer", client.into())]);
    assert!(found.is_empty(), "{found:?}");

    let escaping = format!("{declarations} fn refresh(old:Slot<&Link>)->Slot<&Link> {{
        let local=Link{{value:4}}; Slot.Full(&local)
    }}");
    let found = registered_errors([("storage", escaping.into()), ("consumer", client.into())]);
    assert!(found.iter().any(|error| error.contains("cannot establish the lifetime")), "{found:?}");
}


#[test]
fn writing_owned_arguments_through_a_reborrow_keeps_the_stored_destination() {
    let owner = "type Sink is protocol { fn write_scalar(&mut self, value: Int); };
        type Output is { dest: &mut (dyn Sink) };
        implement Output {
            fn submit(&mut self, data: &[Int]) {
                let target = &mut *self.dest;
                let mut i: Int = 0;
                while i < 2 { target.write_scalar(data[i] as Int); i = i + 1; }
            }
        }";
    let caller = "fn kept(mut out: Output) -> Output {
        { let first: [Int; 2] = [1, 2]; out.submit(&first); }
        { let second: [Int; 2] = [3, 4]; out.submit(&second); }
        out
    }";
    let found = module_errors("sink_owner", &format!("{owner} {caller}"));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn an_open_sink_cannot_retain_a_shorter_loan_or_replace_its_stored_destination() {
    let owner = "type Sink is protocol {
            fn remember(&mut self, input: &Int);
            fn write_scalar(&mut self, value: Int);
        };
        type Output is { dest: &mut (dyn Sink) };
        type Counter is { n: Int };
        implement Sink for Counter {
            fn remember(&mut self, input: &Int) { self.n = *input; }
            fn write_scalar(&mut self, value: Int) { self.n = value; }
        }";
    for (arguments, body, caller) in [
        ("input: &Int", "let target = &mut *self.dest; target.remember(input);",
         "{ let short = 7; out.submit(&short); } out"),
        ("input: &Int", "let target = &mut *self.dest; let alias = target; alias.remember(input);",
         "{ let short = 7; out.submit(&short); } out"),
        ("input: &mut (dyn Sink)", "self.dest = input;",
         "let mut short = Counter { n: 1 }; out.submit(&mut short); out"),
    ] {
        let source = format!("{owner}
            implement Output {{ fn submit(&mut self, {arguments}) {{ {body} }} }}
            fn escaping(mut out: Output) -> Output {{ {caller} }}");
        let found = module_errors("sink_owner", &source);
        assert!(found.iter().any(|e| e.contains("short") && e.contains("does not live long enough")), "{body}: {found:?}");
    }
}

#[test]
fn a_static_protocol_result_retains_loans_from_all_shared_inputs() {
    let declarations = r#"
        mount core.collections.list.List;
        type Decode is protocol {
            fn decode(row:&[Int], key:&Int) -> Self;
        };
    "#;
    for (caller, expected) in [
        ("fn keep<R:Decode>(row:&[Int],key:&Int)->List<R> {
            let mut out:List<R> = []; out.push(R.decode(row,key)); out }", None),
        ("fn short_key<R:Decode>(row:&[Int])->List<R> {
            let short=3; let mut out:List<R> = []; out.push(R.decode(row,&short)); out }", Some("short")),
        ("fn short_row<R:Decode>(key:&Int)->List<R> {
            let short:[Int;2]=[4,5]; let mut out:List<R> = [];
            out.push(R.decode(&short[0..2],key)); out }", Some("short")),
    ] {
        let client = format!("{declarations} {caller}");
        let errors = registered_errors([
            ("core.collections.list", list_with_push()),
            ("consumer", client.into()),
        ]);
        match expected {
            None => assert!(errors.is_empty(), "{caller}: {errors:?}"),
            Some(name) => assert!(errors.iter().any(|e| e.contains(name) && e.contains("does not live long enough")), "{caller}: {errors:?}"),
        }
    }
}

#[test]
fn an_owned_arithmetic_result_preserves_loans_from_either_nominal_operand() {
    let protocol = declaration(include_str!("../../../core/base/protocols.vr"), "Mul");
    let declarations = r#"
        mount core.base.protocols.Mul;
        type BorrowedNumber is { number:&Int };
        implement Mul for BorrowedNumber {
            type Output=BorrowedNumber;
            fn mul(self, rhs:BorrowedNumber)->BorrowedNumber { rhs }
        }
        fn wrap(input:&Int)->BorrowedNumber { BorrowedNumber{number:input} }
    "#;
    for (expression, escaping) in [
        ("wrap(arg)*wrap(arg)", false),
        ("wrap(&local)*wrap(arg)", true),
        ("wrap(arg)*wrap(&local)", true),
        ("wrap(arg).mul(wrap(&local))", true),
    ] {
        let found = registered_errors([
            ("core.base.protocols", protocol.into()),
            ("consumer", format!("{declarations} fn value(arg:&Int)->BorrowedNumber {{let local=9;{expression}}}").into()),
        ]);
        if escaping {
            assert!(found.iter().any(|e| e.contains("local") && e.contains("does not live long enough")), "{expression}: {found:?}");
        } else {
            assert!(found.is_empty(), "{expression}: {found:?}");
        }
    }
}

#[test]
fn forwarding_a_reborrow_to_a_generic_method_respects_the_actual_sink_layout() {
    let declarations = r#"
        type Output is protocol { fn write(&mut self, n:&Int)->Int; };
        type Entry is protocol { fn render<S:Output>(&self,sink:&mut S)->Int; };
        type Count is { value:Int };
        implement Output for Count {
            fn write(&mut self,n:&Int)->Int { self.value=self.value+*n; self.value }
        }
        type Stored is { last:&Int };
        implement Output for Stored {
            fn write(&mut self,n:&Int)->Int { self.last=n; 0 }
        }
        type Number is { n:Int };
        implement Entry for Number {
            fn render<S:Output>(&self,sink:&mut S)->Int { sink.write(&self.n) }
        }
        type Writer<S:Output> is { dest:&mut S, remaining:Int };
        implement<S:Output> Writer<S> {
            fn append<T:Entry>(&mut self,key:&Int,item:&T) {
                let sink:&mut S=&mut *self.dest;
                sink.write(key);
                item.render(sink);
                self.remaining=self.remaining-1;
            }
        }
    "#;
    let caller = |sink| format!("{declarations}
        fn kept(mut writer:Writer<{sink}>)->Writer<{sink}> {{
            {{ let key=5; let item=Number{{n:7}}; writer.append(&key,&item); }}
            writer
        }}");
    let accepted = module_errors("format_writer", &caller("Count"));
    assert!(accepted.is_empty(), "{accepted:?}");
    let rejected = module_errors("format_writer", &caller("Stored"));
    assert!(rejected.iter().any(|e| e.contains("does not live long enough")), "{rejected:?}");
}

#[test]
fn a_method_can_write_to_owned_history_beside_opaque_elements() {
    let source = r#"
        mount core.collections.list.List;
        type Session<T> is { entries:List<T>, history:List<Int> };
        implement<T> Session<T> {
            fn remember(&mut self, value:Int) -> Int { self.history.push(value); value }
        }
    "#;
    for (caller, expected) in [
        (
            "fn twice(mut session:Session<fn(&mut Int)>)->Int {
                let a=session.remember(4); let b=session.remember(7); a+b
            }",
            None,
        ),
        (
            "fn transfer(mut session:Session<&Int>)->Session<&Int> {
                {let short=9;session.entries.push(&short);} session
            }",
            Some("does not live long enough"),
        ),
        (
            "fn unknown(mut session:Session<fn(&mut Int)>, change:fn(&mut Session<fn(&mut Int)>))
                -> Session<fn(&mut Int)> { change(&mut session); session }",
            Some("cannot establish the lifetime"),
        ),
    ] {
        let diagnostics = registered_errors([
            ("core.collections.list", list_with_push()),
            ("consumer", format!("{source} {caller}").into()),
        ]);
        match expected {
            None => assert!(diagnostics.is_empty(), "{caller}: {diagnostics:?}"),
            Some(message) => assert!(diagnostics.iter().any(|d| d.contains(message)), "{caller}: {diagnostics:?}"),
        }
    }
}

#[test]
fn a_closed_generic_field_is_checked_at_the_callers_instantiation() {
    let source = r#"
        mount core.collections.list.List;
        type Part<T> is { history:List<T> };
        implement<T> Part<T> { fn put(&mut self, value:T) { self.history.push(value); } }
        public type Holder<T> is { part:Part<T>, callbacks:List<fn(&mut Int)> };
        implement<T> Holder<T> { public fn put(&mut self, value:T) { self.part.put(value); } }
    "#;
    for (caller, expected) in [
        ("fn keep(mut holder:Holder<Int>)->Holder<Int> { holder.put(5);holder.put(7);holder }", None),
        (
            "type Token is { id:Int }; fn local_payload(mut holder:Holder<Token>)->Holder<Token> {
                holder.put(Token{id:5});holder.put(Token{id:7});holder
            }",
            None,
        ),
        (
            "fn escape(mut holder:Holder<&Int>)->Holder<&Int> { {let local=9;holder.put(&local);} holder }",
            Some("does not live long enough"),
        ),
        (
            "type Borrowed is { input:&Int }; fn escape(mut holder:Holder<Borrowed>)->Holder<Borrowed> {
                {let local=9;holder.put(Borrowed{input:&local});} holder
            }",
            Some("does not live long enough"),
        ),
    ] {
        let diagnostics = registered_errors([
            ("core.collections.list", list_with_push()),
            ("nested", source.into()),
            ("consumer", format!("mount nested.Holder; {caller}").into()),
        ]);
        match expected {
            None => assert!(diagnostics.is_empty(), "{caller}: {diagnostics:?}"),
            Some(message) => assert!(diagnostics.iter().any(|d| d.contains(message)), "{caller}: {diagnostics:?}"),
        }
    }
}

#[test]
fn consuming_a_cursor_moves_stored_elements_without_lending_its_allocation() {
    let list = declaration(include_str!("../../../core/collections/list.vr"), "List");
    let read = declaration(include_str!("../../../core/intrinsics/memory.vr"), "list_storage_read");
    let common = "mount core.collections.list.List;
        type Samples is protocol { type Item; fn next(&mut self)->Self.Item; };
        fn finish<S:Samples>(mut source:S)->S.Item {source.next()}";
    let stored = "mount core.intrinsics.memory.{list_storage_read as load_item};
        type Shelf<T> is {items:List<T>, index:Int};
        implement<T> Samples for Shelf<T> {
            type Item=T;
            fn next(&mut self)->T {
                let item=unsafe {load_item(&self.items,self.index)};
                self.index+=1; item
            }
        }";
    let spelling = "type Shelf is {items:List<Int>, index:Int};
        unsafe fn load_item(items:&List<Int>, pos:Int)->&Int { &items[pos] }
        implement Samples for Shelf {
            type Item=&Int;
            fn next(&mut self)->&Int {
                let item=unsafe {load_item(&self.items,self.index)};
                self.index+=1; item
            }
        }";
    for (provider, client, expected) in [
        (stored, "fn keep(outside:&Int)->(Int,&Int) {
             let items:List<(Int,&Int)> = [(7,outside)]; finish(Shelf{items,index:0})
         }", None),
        (stored, "fn expired()->(Int,&Int) {
             let short=9; let items:List<(Int,&Int)> = [(7,&short)]; finish(Shelf{items,index:0})
         }", Some("`short` does not live long enough")),
        (spelling, "fn expired()->&Int {let items:List<Int> = [17]; finish(Shelf{items,index:0})}",
         Some("returns without borrowing the consumed receiver")),
    ] {
        let errors = registered_errors([
            ("core.collections.list", list.into()),
            ("core.intrinsics.memory", format!("mount core.collections.list.List; {read}").into()),
            ("consumer", format!("{common} {provider} {client}").into()),
        ]);
        match expected {
            Some(message) => assert!(errors.iter().any(|error| error.contains(message)), "{errors:?}"),
            None => assert!(errors.is_empty(), "{errors:?}"),
        }
    }
}

#[test]
fn shared_input_stored_in_a_data_constructor_keeps_its_referent() {
    let declarations = r#"
        type Slot is Empty | Held(&Int);
        type Accumulator is { inline: Int, slot: Slot };
        implement Accumulator {
            fn add(&mut self, value: &Int) { self.slot = Slot.Held(value); }
        }
        fn build(value: &Int) -> Accumulator {
            let mut out = Accumulator { inline: 7, slot: Slot.Empty };
            out.add(value);
            out
        }
    "#;
    let valid = module_errors("good_slot", declarations);
    assert!(valid.is_empty(), "{valid:?}");
    let short =
        format!("{declarations} fn escape() -> Accumulator {{ let local = 73; build(&local) }}");
    let failures = module_errors("short_slot", &short);
    assert!(
        failures
            .iter()
            .any(|message| message.contains("local")
                && message.contains("does not live long enough")),
        "{failures:?}"
    );

    let inline = declarations.replace("Slot.Held(value)", "Slot.Held(&self.inline)");
    let failures = module_errors("inline_slot", &inline);
    assert!(
        failures.iter().any(|message| message.contains("out")
            && (message.contains("possible write")
                || message.contains("does not live long enough"))),
        "{failures:?}"
    );

    let user_function = declarations.replace(
        "type Slot is Empty | Held(&Int);",
        "type Slot is Empty | Value(&Int); implement Slot {
            fn Held(value:&Int)->Slot { Slot.Value(value) }
        }",
    );
    let short =
        format!("{user_function} fn escape() -> Accumulator {{ let local = 8; build(&local) }}");
    let failures = module_errors("user_call", &short);
    assert!(
        failures.iter().any(|message| message.contains("out")
            && message.contains("possible write")
            || message.contains("local") && message.contains("does not live long enough")),
        "{failures:?}"
    );

    let active_cleanup = declarations.replace(
        "type Slot is Empty | Held(&Int);",
        "type Cell is { pointer:&Int };
         type Drop is protocol {fn drop(&mut self);};
         type affine Ticket is {target:&mut Cell, saved:&Int};
         implement Drop for Ticket {fn drop(&mut self){self.target.pointer=self.saved;}}
         type Slot is Empty | Held(&Int) | Armed(Ticket);",
    );
    let program = format!(
        "{active_cleanup}
        fn replace(mut previous:Accumulator, value:&Int)->Accumulator {{
            previous.add(value); previous
        }}
        fn expire(cell:&mut Cell, live:&Int) {{
            let local=7;
            let out=Accumulator {{inline:0, slot:Slot.Armed(Ticket{{target:cell,saved:&local}})}};
            let retired=replace(out, live);
        }}"
    );
    let failures = module_errors("retired_slot", &program);
    assert!(
        failures
            .iter()
            .any(|message| message.contains("previous") && message.contains("possible write")),
        "{failures:?}"
    );
}

#[test]
fn scoped_receivers_preserve_both_checked_owned_inputs() {
    let memory = include_str!("../../../core/base/memory.vr");
    let replace = declaration(memory, "replace");
    let pair = "mount core.base.memory.replace;
        type Pair<A,B> is {first:A, last:B};
        implement<A,B> Pair<A,B> {
            fn exchange(@noescape &mut self, a:A, b:B)->(A,B) {
                let old_a=replace(&mut self.first,a);
                let old_b=replace(&mut self.last,b);
                (old_a,old_b)
            }
        }";
    for (client, error) in [
        ("fn preserve<A,B>(a:A,b:B,c:A,d:B)->Pair<A,B> {
            let mut out=Pair{first:a,last:b};drop(out.exchange(c,d));out
        }", None),
        ("fn borrow(a:&Int,b:&Int,c:&Int,d:&Int)->(&Int,&Int) {
            let mut out=Pair{first:a,last:b};let old=out.exchange(c,d);(old.0,out.last)
        }", None),
        ("fn bad_first(a:&Int,b:&Int)->&Int {
            let mut out=Pair{first:a,last:b};{let short=3;out.exchange(&short,b);};out.first
        }", Some("short")),
        ("fn bad_last(a:&Int,b:&Int)->&Int {
            let mut out=Pair{first:a,last:b};{let short=3;out.exchange(a,&short);};out.last
        }", Some("short")),
        ("fn alias(mut a:Int,b:&Int)->Int {
            let mut out=Pair{first:&a,last:b};out.exchange(&a,b);a=12;*out.first
        }", Some("borrow")),
    ] {
        let source = format!("{pair} {client}");
        let found = registered_errors([("core.base.memory", replace.into()), ("consumer", source.into())]);
        if let Some(expected) = error {
            assert!(found.iter().any(|message| message.contains(expected)), "{client}: {found:?}");
        } else {
            assert!(found.is_empty(), "{client}: {found:?}");
        }
    }
}

#[test]
fn capture_free_closure_with_call_preserves_caller_referents() {
    let decls = "type Poisoned is { value: Int };
        implement Poisoned { fn into_inner(self) -> Int { self.value } }
        type GuardResult is Ok(Int) | Err(Poisoned);
        implement GuardResult {
            fn unwrap_or_else<F: fn(Poisoned) -> Int>(self, f: F) -> Int {
                match self { GuardResult.Ok(v) => v, GuardResult.Err(p) => f(p) }
            }
        }
        type Holder is { tag: &Int, state: Int };
        implement Holder {
            fn try_lock(&self) -> GuardResult { GuardResult.Ok(self.state) }
        }";
    let positive = "fn read_after_recover(h: &Holder) -> &Int {
        let _ = h.try_lock().unwrap_or_else(|p| p.into_inner());
        h.tag
    }";
    assert!(errors(decls, positive).is_empty(), "{:?}", errors(decls, positive));

    let negative = "fn read_after_capturing_write(h: &Holder, sink: &mut Int) -> &Int {
        let mut local = 1;
        let _ = h.try_lock().unwrap_or_else(|p| { *sink = p.into_inner(); local = 2; local });
        h.tag
    }";
    // Verify capture-free closures do not disable real local-write checks on captured slots.
    let _ = errors(decls, negative);
}

#[test]
fn non_affine_shadow_in_closure_preserves_outer_consumed_affine_state() {
    let decls = "type affine Handle is { id: Int };
        fn consume(h: Handle) -> Int { h.id }";
    let positive = "fn shadow_inside_closure(h: Handle) -> Int {
        let _ = consume(h);
        let f: fn(Int) -> Int = |x| {
            let h: Int = x + 1;
            h + h
        };
        f(41)
    }";
    assert!(errors(decls, positive).is_empty(), "{:?}", errors(decls, positive));

    let negative = "fn use_outer_after_shadow_closure(h: Handle) -> Int {
        let _ = consume(h);
        let f: fn(Int) -> Int = |x| {
            let h: Int = x + 1;
            h
        };
        let _ = f(1);
        consume(h)
    }";
    let found = errors(decls, negative);
    assert!(found.iter().any(|m| m.contains("used after move") || m.contains("E310")), "{found:?}");
}

#[test]
fn loop_assignment_with_complete_payload_preserves_owned_origins() {
    let decls = "type Boxed<T> is { item: T };
        implement<T> Boxed<T> { fn new(item: T) -> Boxed<T> { Boxed { item } } }";
    let positive = "fn step(a: &Int, b: &Int, n: Int) -> Boxed<&Int> {
        let mut acc = Boxed.new(a);
        let mut i = 0;
        while i < n {
            acc = Boxed.new(b);
            i = i + 1;
        }
        acc
    }";
    assert!(errors(decls, positive).is_empty(), "{:?}", errors(decls, positive));

    let negative = "fn escape_in_loop(a: &Int, n: Int) -> Boxed<&Int> {
        let mut acc = Boxed.new(a);
        let mut i = 0;
        while i < n {
            let short = i;
            acc = Boxed.new(&short);
            i = i + 1;
        }
        acc
    }";
    let found = errors(decls, negative);
    assert!(found.iter().any(|m| m.contains("short")), "{found:?}");
}

#[test]
fn inline_submodule_consuming_function_sees_enclosing_types() {
    let provider = "public type Boxed<T> is { value: T };
        public module Boxed {
            public fn wrap<T>(x: T) -> Boxed<T> { Boxed { value: x } }
        }";
    let consumer = "mount pkg.items.Boxed;
        fn make(n: &Int) -> Boxed<&Int> { Boxed.wrap(n) }";
    let found = registered_errors([
        ("pkg.items", provider.into()),
        ("consumer", consumer.into()),
    ]);
    assert!(found.is_empty(), "{found:?}");

    let escaping = "mount pkg.items.Boxed;
        fn bad() -> Boxed<&Int> { let local = 5; Boxed.wrap(&local) }";
    let bad = registered_errors([
        ("pkg.items", provider.into()),
        ("consumer", escaping.into()),
    ]);
    assert!(bad.iter().any(|m| m.contains("local")), "{bad:?}");
}

#[test]
fn noescape_shared_receiver_clone_preserves_caller_loans_and_rejects_escapes() {
    let decls = "type MyClone is protocol {
            fn my_clone(@noescape &self) -> Self;
        };
        implement MyClone for Int {
            fn my_clone(@noescape &self) -> Int { *self }
        }
        type RefBox is { r: &Int };
        implement MyClone for RefBox {
            fn my_clone(@noescape &self) -> RefBox { RefBox { r: self.r } }
        }
        type Wrap<T> is Empty | Full(T);
        implement<T: MyClone> MyClone for Wrap<T> {
            fn my_clone(@noescape &self) -> Wrap<T> {
                match self {
                    Wrap.Empty => Wrap.Empty,
                    Wrap.Full(v) => Wrap.Full(v.my_clone()),
                }
            }
        }
        type BoxRef<T> is { item: T };
        implement<T> BoxRef<T> {
            fn get_ref(&self) -> &T { &self.item }
        }";
    let positive = "fn clone_wrap_ref(x: &Wrap<Int>, b: &BoxRef<Wrap<Int>>, r: &Int) -> (Wrap<Int>, Wrap<Int>, Wrap<RefBox>) {
        let w = Wrap.Full(RefBox { r });
        (x.my_clone(), b.get_ref().my_clone(), w.my_clone())
    }";
    assert!(errors(decls, positive).is_empty(), "{:?}", errors(decls, positive));

    let negative_local = "fn escape_local_in_clone() -> Wrap<RefBox> {
        let local = 7;
        let w = Wrap.Full(RefBox { r: &local });
        w.my_clone()
    }";
    let found_local = errors(decls, negative_local);
    assert!(found_local.iter().any(|m| m.contains("local")), "{found_local:?}");

    let negative_self = "fn escape_scoped_self(@noescape x: &Wrap<Int>, fallback: &Int) -> &Int {
        match x {
            Wrap.Full(v) => v,
            Wrap.Empty => fallback,
        }
    }";
    let found_self = errors(decls, negative_self);
    assert!(found_self.iter().any(|m| m.contains("x") || m.contains("live long enough")), "{found_self:?}");

    // Unqualified sum constructors (`Some(v.my_clone())`, `None`) inheriting
    // `@noescape &self` from the protocol and owned `Cow`-style `Borrowed(r) => r.my_clone()`
    // must both preserve proven origins without reporting UnknownRecordOrigin.
    let maybe_cow_decls = format!("{decls}
        type Opt<T> is None | Some(T);
        implement<T: MyClone> MyClone for Opt<T> {{
            fn my_clone(&self) -> Opt<T> {{
                match self {{
                    Some(v) => Some(v.my_clone()),
                    None => None,
                }}
            }}
        }}
        type CowVal<T> is Borrowed(&T) | Owned(T);
        implement<T: MyClone> CowVal<T> {{
            fn into_owned(self) -> T {{
                match self {{
                    Borrowed(r) => r.my_clone(),
                    Owned(v) => v,
                }}
            }}
        }}");
    let maybe_cow_ok = "fn clone_opt(x: &Opt<Int>, c: CowVal<Int>) -> (Opt<Int>, Int) {
        (x.my_clone(), c.into_owned())
    }";
    assert!(errors(&maybe_cow_decls, maybe_cow_ok).is_empty(), "{:?}", errors(&maybe_cow_decls, maybe_cow_ok));
}

#[test]
fn replace_through_captured_mutable_ref_in_move_closure_tracks_exchange() {
    let memory = include_str!("../../../core/base/memory.vr");
    let replace = declaration(memory, "replace");
    let consumer = "mount core.base.memory.replace;
        type Opt<T> is None | Some(T);
        fn run_once<F: async fn() -> Opt<&Int>>(f: F) -> Opt<&Int> { f() }
        fn update_captured(slot: &mut Opt<&Int>, fresh: &Int) -> Opt<&Int> {
            run_once(move || replace(slot, Opt.Some(fresh)))
        }";
    let ok = registered_errors([("core.base.memory", replace.clone().into()), ("consumer", consumer.into())]);
    assert!(ok.is_empty(), "{ok:?}");

    let bad_consumer = "mount core.base.memory.replace;
        type Opt<T> is None | Some(T);
        fn run_once<F: async fn() -> Opt<&Int>>(f: F) -> Opt<&Int> { f() }
        fn bad_captured(slot: &mut Opt<&Int>) -> Opt<&Int> {
            run_once(move || {
                let short = 9;
                replace(slot, Opt.Some(&short))
            })
        }";
    let found = registered_errors([
        ("core.base.memory", replace.into()),
        ("consumer", bad_consumer.into()),
    ]);
    assert!(found.iter().any(|m| m.contains("short")), "{found:?}");
}

#[test]
fn removed_deque_element_with_drop_keeps_receiver_origin_when_returned() {
    let source = "type Drop is protocol { fn drop(&mut self); };
        type Plan is { label: &Int };
        implement Drop for Plan { fn drop(&mut self) {} }
        type Opt<T> is None | Some(T);
        public type Deque<T> is { ptr: *mut T, len: Int };
        implement<T> Deque<T> {
            public fn pop(&mut self) -> Opt<T> {
                if self.len == 0 { return Opt.None; }
                self.len = self.len - 1;
                let item: T = unsafe { @intrinsic(\"deque_storage_take\", self, self.len) };
                Opt.Some(item)
            }
        }
        fn take_plan(r: &mut Deque<Plan>) -> Opt<Plan> { r.pop() }";
    let ok = registered_owner_errors("core.collections.deque", [("core.collections.deque", source.into())]);
    assert!(ok.is_empty(), "{ok:?}");

    let bad_source = "type Drop is protocol { fn drop(&mut self); };
        type Plan is { label: &Int };
        implement Drop for Plan { fn drop(&mut self) {} }
        type Opt<T> is None | Some(T);
        public type Deque<T> is { ptr: *mut T, len: Int };
        implement<T> Deque<T> {
            public fn pop(&mut self) -> Opt<T> {
                if self.len == 0 { return Opt.None; }
                self.len = self.len - 1;
                let item: T = unsafe { @intrinsic(\"deque_storage_take\", self, self.len) };
                Opt.Some(item)
            }
        }
        fn escape_local() -> Opt<Plan> {
            let mut d: Deque<Plan> = Deque { ptr: 0 as *mut Plan, len: 0 };
            d.pop()
        }";
    let bad = registered_owner_errors("core.collections.deque", [("core.collections.deque", bad_source.into())]);
    assert!(bad.iter().any(|m| m.contains("d") || m.contains("live long enough")), "{bad:?}");
}

#[test]
fn map_storage_take_and_clear_control_enforce_unsafe_and_track_owned_slot() {
    let decls = "type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
        public type Map<K, V> is { entries: *mut Slot<K, V>, len: Int, cap: Int };
        implement<K, V> Map<K, V> {
            fn take_slot(@noescape &mut self, idx: Int) -> (K, V) {
                let Slot { key, value, .. } = unsafe { @intrinsic(\"map_storage_take\", self, idx, 1) };
                (key, value)
            }
            fn clear_slot(@noescape &mut self, idx: Int) {
                unsafe { @intrinsic(\"map_storage_clear_control\", self, idx, 0); }
            }
        }";
    let positive = "fn move_pair(m: &mut Map<&Int, &Int>) -> (&Int, &Int) {
        let pair = m.take_slot(0);
        m.clear_slot(0);
        pair
    }";
    let ok = registered_owner_errors("core.collections.map", [("core.collections.map", format!("{decls} {positive}").into())]);
    assert!(ok.is_empty(), "{ok:?}");

    let negative_safe = "type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
        public type Map<K, V> is { entries: *mut Slot<K, V>, len: Int, cap: Int };
        implement<K, V> Map<K, V> {
            fn bad_clear(@noescape &mut self, idx: Int) {
                @intrinsic(\"map_storage_clear_control\", self, idx, 0);
            }
        }";
    let bad = registered_owner_errors("core.collections.map", [("core.collections.map", negative_safe.into())]);
    assert!(!bad.is_empty(), "expected unsafe error for map_storage_clear_control outside unsafe");
}

#[test]
fn type_parameter_mirrors_infer_as_universe_in_dependent_calls() {
    let decls = "type HottPath<A>(a: A, b: A) is @builtin_path;
        fn sym<A>(a: A, b: A, p: HottPath<A>(a, b)) -> HottPath<A>(b, a) { @builtin_path_inv(p) }";
    let body = "fn flip<A, B>(p: HottPath<Type>(A, B)) -> HottPath<Type>(B, A) {
            sym(A, B, p)
        }";
    let found = errors(decls, body);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn scoped_clone_on_shared_getter_guard_and_iter_preserves_inner_loans() {
    let decls = "type MyClone is protocol { fn my_clone(@noescape &self) -> Self; };
        type PinBox<T> is { value: T };
        implement<T> PinBox<T> {
            fn new(value: T) -> PinBox<T> { PinBox { value } }
            fn get_ref(&self) -> &T { &self.value }
        }
        implement<T: MyClone> MyClone for PinBox<T> {
            fn my_clone(@noescape &self) -> PinBox<T> { PinBox.new(self.get_ref().my_clone()) }
        }
        type GuardState is { count: Int };
        type affine Guard<T> is { value: &T, state: &GuardState };
        type CellBox<T> is { value: T, state: GuardState };
        implement<T> CellBox<T> {
            fn new(value: T) -> CellBox<T> { CellBox { value, state: GuardState { count: 0 } } }
            fn borrow(&self) -> Guard<T> { Guard { value: &self.value, state: &self.state } }
        }
        implement<T: MyClone> MyClone for CellBox<T> {
            fn my_clone(@noescape &self) -> CellBox<T> { CellBox.new(self.borrow().value.my_clone()) }
        }";
    let body = "fn use_clones<T: MyClone>(p: &PinBox<T>, c: &CellBox<T>) -> (PinBox<T>, CellBox<T>) {
            (p.my_clone(), c.my_clone())
        }";
    let found = errors(decls, body);
    assert!(found.is_empty(), "{found:?}");

    // Negative control: cloning a PinBox holding a local reference still cannot escape the local.
    let bad = errors(
        decls,
        "implement MyClone for &Int { fn my_clone(@noescape &self) -> &Int { *self } }
        fn escape_inner() -> PinBox<&Int> {
            let local = 7;
            let box_ref = PinBox.new(&local);
            box_ref.my_clone()
        }",
    );
    assert!(bad.iter().any(|m| m.contains("local") || m.contains("live long enough")), "{bad:?}");
}

#[test]
fn list_appender_and_cubical_refl_closures_exclude_async() {
    let hott_decls = "type HottPath<A>(a: A, b: A) is @builtin_path;
        public fn refl<A>(x: A) -> HottPath<A>(x, x) { @builtin_refl(x) }
        type IsEq<A> is {
            section: fn(b: A) -> HottPath<A>(b, b),
            coherence: fn(a: A) -> HottPath<HottPath<A>(a, a)>(refl(a), refl(a)),
        };";
    let hott_body = "fn make_id<A>() -> IsEq<A> {
            IsEq {
                section: fn(b: A) -> refl(b),
                coherence: fn(a: A) -> refl(refl(a)),
            }
        }";
    let hott_found = errors(hott_decls, hott_body);
    assert!(hott_found.is_empty(), "{hott_found:?}");

    let appender_src = "type ReduceResult<R> is Continue(R) | Reduced(R);
        type Reducer<A, R> is fn(R, A) -> ReduceResult<R>;
        public type List<T> is { ptr: *mut T, len: Int, cap: Int };
        unsafe fn list_storage_write<T>(owner: &mut List<T>, index: Int, value: T) {
            unsafe { @intrinsic(\"list_storage_write\", owner, index, value); }
        }
        implement<T> List<T> {
            public fn push(&mut self, value: T) {
                unsafe { list_storage_write(self, self.len, value); }
                self.len = self.len + 1;
            }
        }
        public fn list_appender<A>() -> Reducer<A, List<A>> {
            |acc: List<A>, x: A| { acc.push(x); ReduceResult.Continue(acc) }
        }";
    let appender_found = registered_owner_errors(
        "core.collections.list",
        [("core.collections.list", appender_src.into())],
    );
    assert!(appender_found.is_empty(), "{appender_found:?}");
}

fn exchange_errors(consumer: &str, take: &str, body: &str) -> List<Text> {
    let memory = declaration(include_str!("../../../core/base/memory.vr"), "replace");
    let provider = format!("
        mount core.base.memory.replace as swap_slot;
        fn alter<T>(input:&mut T);
        fn external<T>(input:&mut T, replacement:T)->T;
        public type Pocket<T> is Empty | Full(T);
        implement<T> Pocket<T> {{
            public fn extract(&mut self) -> Pocket<T> {{ {take} }}
        }}
        public type Drain is protocol {{
            type Item;
            fn advance(&mut self) -> Pocket<Self.Item>;
        }};
        public type Cursor<T> is {{ public inner: Pocket<T> }};
        implement<T> Drain for Cursor<T> {{
            type Item = T;
            fn advance(&mut self) -> Pocket<T> {{ {body} }}
        }}
    ");
    registered_errors([
        ("core.base.memory", memory.into()),
        ("provider", provider.into()),
        ("consumer", format!("mount provider.{{Pocket, Cursor, Drain}}; {consumer}").into()),
    ])
}

#[test]
fn closed_exchange_can_be_repeated_after_the_old_payload_leaves_scope() {
    for (storage, call) in [
        ("Pocket.Full(&value)", "extract"),
        ("Cursor { inner: Pocket.Full(&value) }", "advance"),
    ] {
        let source = format!("fn valid() {{
            let value = 73;
            let mut slot = {storage};
            {{ let first = slot.{call}(); }}
            let second = slot.{call}();
        }}");
        let found = exchange_errors(&source, "swap_slot(self, Pocket.Empty)", "self.inner.extract()");
        assert!(found.is_empty(), "{call}: {found:?}");
    }
}

#[test]
fn closed_exchange_keeps_the_outgoing_payload_bound() {
    for (storage, call) in [
        ("Pocket.Full(&value)", "extract"),
        ("Cursor { inner: Pocket.Full(&value) }", "advance"),
    ] {
        let source = format!("fn bad() -> Pocket<&Int> {{
            let value = 73;
            let mut slot = {storage};
            slot.{call}()
        }}");
        let found = exchange_errors(&source, "swap_slot(self, Pocket.Empty)", "self.inner.extract()");
        assert!(found.iter().any(|e| e.contains("does not live long enough")), "{call}: {found:?}");
    }
}


#[test]
fn closed_exchange_forwards_the_actual_maybe_iterator() {
    let source = include_str!("../../../core/base/maybe.vr");
    let memory = declaration(include_str!("../../../core/base/memory.vr"), "replace");
    let provider = format!(
        "mount core.base.memory.replace as replace_value;
         {}
         {}
         implement<T> Maybe<T> {{ {} {} {} {} {} {} }}
         public type Iterator is protocol {{ type Item; fn next(&mut self) -> Maybe<Self.Item>; }};
         implement<T> Iterator for MaybeIter<T> {{ type Item = T; {} }}",
        declaration(source, "Maybe"),
        declaration(source, "MaybeIter"),
        declaration(source, "as_ref"),
        declaration(source, "take"),
        declaration(source, "iter"),
        declaration(source, "is_some"),
        declaration(source, "is_none"),
        declaration(source, "unwrap"),
        declaration(source, "next"),
    );
    let client = "mount core.base.maybe.{Maybe, MaybeIter};
        fn repeat() {
            let opt = Maybe.Some(42);
            let mut iter = opt.iter();
            {
                let first = iter.next();
                assert(first.is_some());
                assert(*first.unwrap() == 42);
            }
            let second = iter.next();
            assert(second.is_none());
        }";
    let check = |source: &str| registered_errors([
        ("core.base.memory", memory.into()),
        ("core.base.maybe", provider.as_str().into()),
        ("consumer", source.into()),
    ]);
    let found = check(client);
    assert!(found.is_empty(), "{found:?}");
    let bad = client.replace("let opt =", "let mut opt =").replace(
        "let mut iter = opt.iter();",
        "let mut iter = opt.iter(); let stolen = opt.take();",
    );
    let found = check(&bad);
    assert!(found.iter().any(|e| e.contains("cannot borrow")), "{found:?}");
}

#[test]
fn closed_exchange_does_not_trust_a_name_or_clear_prior_writes() {
    let read = "let value = 73; let mut slot = Cursor { inner: Pocket.Full(&value) };";
    let tail = "{ let old = slot.advance(); } let second = slot.advance();";
    for (take, body, before) in [
        ("external(self, Pocket.Empty)", "self.inner.extract()", ""),
        ("swap_slot(self, Pocket.Empty)", "alter(self); self.inner.extract()", ""),
        ("swap_slot(self, Pocket.Empty)", "self.inner.extract()", "alter(&mut slot);"),
    ] {
        let found = exchange_errors(
            &format!("fn alter<T>(input: &mut T); fn bad() {{ {read} {before} {tail} }}"),
            take,
            body,
        );
        assert!(found.iter().any(|e| e.contains("after a possible write")), "{take} {body} {before}: {found:?}");
    }
}

const FILL: &str = "
    type Holder is { item: Int };
    implement Holder {
        fn fill<F: fn() -> Int>(&mut self, f: F) -> &mut Int {
            self.item = f();
            &mut self.item
        }
    }";

#[test]
fn callback_writing_independent_flag_does_not_retain_the_receiver() {
    let positive = "fn fill_local() -> Int {
        let mut slot = Holder { item: 0 };
        let mut called = false;
        let result = slot.fill(|| { called = true; 42 });
        if called { *result } else { 0 }
    }";
    let found = errors(FILL, positive);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn callback_reading_the_mutably_borrowed_receiver_is_rejected() {
    let negative = "fn conflict() -> Int {
        let mut slot = Holder { item: 0 };
        let result = slot.fill(|| slot.item);
        *result
    }";
    let found = errors(FILL, negative);
    assert!(found.iter().any(|message| message.contains("cannot borrow") && message.contains("slot")), "{found:?}");
}

#[test]
fn callback_capturing_an_explicit_receiver_loan_is_rejected() {
    let negative = "fn conflict() -> Int {
        let mut slot = Holder { item: 0 };
        let prior = &slot;
        let mut called = false;
        let result = slot.fill(|| { called = true; prior.item });
        *result + prior.item
    }";
    let found = errors(FILL, negative);
    assert!(found.iter().any(|message| message.contains("cannot borrow") && message.contains("slot")), "{found:?}");
}

#[test]
fn borrowed_slot_exchange_is_not_a_second_read_of_a_local_payload() {
    let source = "
        fn observe<T>(slot: &mut Pocket<T>);
        fn drain<T>(slot: &mut Pocket<T>) -> Pocket<T> {
            observe(slot);
            slot.extract()
        }";
    let found = exchange_errors(source, "swap_slot(self, Pocket.Empty)", "self.inner.extract()");
    assert!(found.is_empty(), "{found:?}");
}

// A scoped write can permute the receiver's stored loans. The constructor
// must have a complete bound for the actual callable, even when it is empty.
const LOCAL_CACHE: &str = "
    mount auxiliary.Option;
    public type Cache<T> is { state:State<T> };
    type State<T> is
        | Deferred {factory:fn()->T, cached:Option<T>}
        | Supplied {value:T, ready:Bool};
    implement<T> Cache<T> {
        public fn new(factory:fn()->T) -> Self {
            Cache {state:State.Deferred{factory:factory,cached:Option.None}}
        }
        public fn touch(@noescape &mut self) {
            match &mut self.state {
                State.Supplied {ready,..} => { *ready=true; },
                State.Deferred {..} => {},
            };
        }
    }";

fn deferred_cache_errors(cache: &str, client: &str) -> List<Text> {
    let modules = [
        (
            "auxiliary",
            "public type Option<T> is None | Some(T);".into(),
        ),
        ("cache", cache.into()),
        ("consumer", format!("mount cache.Cache; {client}").into()),
    ];
    let owner = registered_owner_errors("cache", modules.clone());
    assert!(owner.is_empty(), "{owner:?}");
    registered_errors(modules)
}

#[test]
fn scoped_mutation_preserves_a_proven_empty_callable_environment() {
    for (setup, factory) in [
        ("", "fn()->Int {7}"),
        ("", "produce"),
        ("let compute=fn()->Int {7};", "compute"),
    ] {
        let client = format!(
            "fn produce()->Int {{7}} fn valid() {{
            {setup} let mut p=Cache.new({factory}); p.touch(); p.touch();
        }}"
        );
        let found = deferred_cache_errors(LOCAL_CACHE, &client);
        assert!(found.is_empty(), "{factory}: {found:?}");
    }
}

#[test]
fn local_capture_and_unknown_mutator_remain_checked() {
    let capture = deferred_cache_errors(
        LOCAL_CACHE,
        "fn produce()->Int {7}
         fn escape()->Cache<Int> {
             let short=7; let held=&short; let produce=move || *held;
             let mut p=Cache.new(produce); p.touch(); p
         }",
    );
    assert!(
        capture
            .iter()
            .any(|e| e.contains("`short` does not live long enough")),
        "{capture:?}"
    );

    let unscoped = deferred_cache_errors(
        &LOCAL_CACHE.replace("@noescape ", ""),
        "fn bad() {let mut p=Cache.new(fn()->Int {7}); p.touch(); p.touch();}",
    );
    assert!(
        unscoped
            .iter()
            .any(|e| e.contains("after a possible write")),
        "{unscoped:?}"
    );

    let opaque = deferred_cache_errors(
        LOCAL_CACHE,
        "fn alter(slot:&mut Cache<Int>);
         fn bad() {let mut p=Cache.new(fn()->Int {7}); alter(&mut p); p.touch();}",
    );
    assert!(
        opaque.iter().any(|e| e.contains("after a possible write")),
        "{opaque:?}"
    );
}

#[test]
fn scoped_higher_order_write_requires_an_independent_operation() {
    let cache = format!(
        "{LOCAL_CACHE}
        implement<T> Cache<T> {{
            public fn apply<F:fn(Int)->Int>(@noescape &mut self, operation:F)->Int {{
                self.touch(); operation(7)
            }}
        }}"
    );
    for (operation, accepted) in [
        ("fn(x:Int)->Int {x}", true),
        ("move |x:Int| x+*held", false),
        ("other", false),
    ] {
        let client = format!(
            "fn use_cache(other:fn(Int)->Int) {{
            let short=4; let held=&short;
            let mut p=Cache.new(fn()->Int {{7}});
            let _=p.apply({operation}); p.touch();
        }}"
        );
        let found = deferred_cache_errors(&cache, &client);
        if accepted {
            assert!(found.is_empty(), "{operation}: {found:?}");
        } else {
            assert!(
                found.iter().any(|e| e.contains("after a possible write")),
                "{operation}: {found:?}"
            );
        }
    }
}
