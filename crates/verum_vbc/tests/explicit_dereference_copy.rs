//! T1753: explicit dereference copies a place at the existing value boundary.
//! Owned fields copy according to their declarations. Borrows keep their referents.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
#[allow(dead_code)]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;
#[path = "support/checked_stdlib.rs"]
mod checked_stdlib;

use verum_common::{List, Set, Shared, Text, well_known_types::WellKnownType};
use verum_fast_parser::Parser;
use verum_vbc::bytecode::decode_instructions;
use verum_vbc::codegen::{CodegenConfig, CodegenErrorKind, CodegenResult, ItemFailurePolicy, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::VbcModule;
use verum_vbc::types::{TypeId, TypeRef};

// Keep the real List growth, Map allocation and hashing, and Shared retain
// and release paths. Each probe is an external client of the selected bodies.
const RESOURCE_UNITS: &[(&str, &str)] = &[
    ("mod.vr", ""),
    ("base/mod.vr", "mount:Maybe mount:Result mount:Hasher"),
    ("base/maybe.vr", "Maybe mount:Result"),
    ("base/result.vr", "Result mount:Maybe"),
    ("base/protocols.vr", concat!(
        "Drop Clone Deref Copy Sized Numeric Integer Numeric@Int Integer@Int ",
        "Hash Eq PartialEq Hasher DefaultHasher DefaultHasher.new ",
        "Hasher@DefaultHasher.write_byte Hasher@DefaultHasher.finish",
    )),
    ("base/primitives.vr", concat!(
        "Eq@Int PartialEq@Int.eq Hash@Int.hash Clone@Int.clone Copy@Int Sized@Int ",
        "Int.checked_mul Int.rotate_left Int.wrapping_mul Int.MAX mount:checked_mul mount:rotl mount:wrapping_mul",
    )),
    ("base/iterator.vr", concat!(
        "once OnceIter range Range Iterator Iterator#next IntoIterator IntoIterator#into_iter ",
        "Iterator@Range<Int>.next IntoIterator@Range<Int>.into_iter",
    )),
    ("intrinsics/arithmetic.vr", "checked_mul wrapping_mul normalize_wrapping_word mount:Integer mount:Maybe mount:shl mount:ashr mount:lshr"),
    ("intrinsics/bitwise.vr", "rotl shl ashr lshr"),
    ("intrinsics/atomic.vr", concat!(
        "ORDERING_RELAXED ORDERING_ACQUIRE ORDERING_RELEASE ORDERING_ACQ_REL ORDERING_SEQ_CST ",
        "atomic_load_u32 atomic_fetch_sub_u32 atomic_fence MemoryOrder fence_order ",
        "atomic_load_u64 atomic_cas_u64 atomic_fetch_add_u64",
    )),
    ("intrinsics/memory.vr", concat!(
        "null_ptr_mut ptr_write ptr_read list_storage_stride list_storage_read ",
        "list_storage_write list_storage_resize",
    )),
    ("intrinsics/runtime/cbgr.vr", "cbgr_allocate cbgr_deallocate cbgr_invalidate"),
    ("mem/hazard.vr", concat!(
        "HAZARD_POINTERS_PER_THREAD MAX_THREADS WORD_BYTES ROW_BYTES TABLE RETIRED_HEAD ",
        "RETIRED_COUNT current_table hazard_domain_active is_hazard_protected ",
        "noop_retired_drop RetiredNode enqueue retire_cbgr_raw retire_cbgr_with_drop",
    )),
    ("mem/allocator.vr", "cbgr_alloc cbgr_dealloc mount:AllocError mount:cbgr_deallocate mount:retire_cbgr_raw"),
    ("base/memory.vr", concat!(
        "try_alloc dealloc Shared SharedInner Shared<T>.new Shared<T>.strong_count ",
        "Shared<T>.get Shared<T>.ptr_eq Deref@Shared<T>.deref Clone@Shared<T>.clone ",
        "Drop@Shared<T>.drop release_shared_allocation AllocError AllocError.message mount:cbgr_alloc mount:cbgr_dealloc ",
        "mount:MemoryOrder mount:ORDERING_ACQUIRE mount:ORDERING_RELEASE mount:atomic_load_u32 ",
        "mount:atomic_fetch_sub_u32 mount:atomic_fence mount:ptr_read mount:ptr_write",
    )),
    ("collections/list.vr", concat!(
        "List list_max_len List<T>.new List<T>.push List<T>.append_within_capacity ",
        "List<T>.grow List<T>.next_cap List<T>.resize_buffer List<T>.truncate List<T>.clear ",
        "List<T>.free_buffer Drop@List<T>.drop",
    )),
    ("collections/map.vr", concat!(
        "Map Slot INITIAL_CAPACITY EMPTY TOMBSTONE LOAD_FACTOR_NUM LOAD_FACTOR_DEN ",
        "Slot<K,V>.try_allocate_table Slot<K,V>.initialize_table Map<K,V>.new Map<K,V>.get ",
        "Map<K,V>.lookup_key_index Map<K,V>.find_index Map<K,V>.find_index_from Map<K,V>.slot_address Map<K,V>.make_hash_val ",
        "Map<K,V>.insert Map<K,V>.insert_internal Map<K,V>.insert_vacant Map<K,V>.write_vacant ",
        "Map<K,V>.open_bucket Map<K,V>.advance_bucket Map<K,V>.take_slot_at Map<K,V>.is_occupied_at ",
        "Map<K,V>.ensure_capacity Map<K,V>.resize Map<K,V>.try_resize Map<K,V>.swap_in_table ",
        "Drop@Map<K,V>.drop mount:AllocError mount:Maybe mount:try_alloc mount:dealloc mount:null_ptr_mut",
    )),
];

const CLIENT: &str = r#"
module explicit_copy;
mount core.collections.list.List;
mount core.collections.map.Map;
mount core.base.memory.Shared;
mount core.base.maybe.Maybe;
"#;

type Images = [(&'static str, VbcModule); 2];

fn images(source: VbcModule) -> Images {
    let bytes = verum_vbc::serialize::serialize_module(&source).expect("wire encode");
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).expect("validated wire");
    [("source", source), ("wire", wire)]
}

fn compile_resources(units: &[(&str, &str)], client: Option<&str>) -> CodegenResult<VbcModule> {
    compile_selected(&selected_modules(units, client))
}

fn selected_modules(units: &[(&str, &str)], client: Option<&str>) -> List<verum_ast::Module> {
    let mut modules: List<_> = units.iter().enumerate()
        .map(|(i, (path, selected))| selected_stdlib::source_unit(path, selected, i))
        .collect();
    if let Some(client) = client {
        let id = verum_ast::FileId::new(modules.len() as u32 + 1);
        modules.push(verum_fast_parser::FastParser::new()
            .parse_module_str(client, id).expect("client grammar"));
    }
    modules
}

fn compile_selected(modules: &[verum_ast::Module]) -> CodegenResult<VbcModule> {
    let inputs: List<_> = modules.iter().collect();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new(""));
    codegen.initialize();
    codegen.collect_unit_declarations(&inputs)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&inputs, ItemFailurePolicy::Strict)?;
    let mut module = codegen.finalize_module()?;
    module.resolve_protocol_dispatch();
    Ok(module)
}

fn resource_images(body: &str) -> Images {
    let source = format!("{CLIENT}{body}");
    images(compile_resources(RESOURCE_UNITS, Some(&source)).expect("client and production bodies"))
}

const STANDALONE: &str = "module explicit_copy;\n";

fn compile_copy_source(source: &str) -> CodegenResult<VbcModule> {
    let parsed = Parser::new(source).parse_module().expect("fixture grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("explicit_copy"));
    canonical_drop::initialize(&mut codegen);
    codegen.compile_additional_module(&parsed)
}

fn source_and_wire(body: &str) -> Images {
    images(compile_copy_source(&format!("{STANDALONE}{body}")).expect("source codegen"))
}

fn is_owner_copy(op: &Instruction) -> bool {
    // A projected Int result may itself cross a typed return boundary.
    match op {
        Instruction::Clone { .. } => true,
        Instruction::CloneTyped { type_ref, .. } => type_ref != &TypeRef::Concrete(TypeId::INT),
        _ => false,
    }
}

fn operations(module: &VbcModule) -> List<Instruction> {
    let function = module.functions.iter()
        .find(|f| module.get_string(f.name) == Some("explicit_copy.probe"))
        .expect("exact source probe");
    let start = function.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize])
        .expect("actual emitted body").into_iter().collect()
}

fn check(body: &str, expected: i64) {
    check_images(source_and_wire(body), expected);
}

fn check_resource(body: &str, expected: i64) {
    check_images(resource_images(body), expected);
}

fn check_images(images: Images, expected: i64) {
    let mut failures: List<Text> = List::new();
    for (route, module) in images {
        let function = module.functions.iter()
            .find(|f| module.get_string(f.name) == Some("explicit_copy.probe"))
            .expect("exact source probe").id;
        let emitted = operations(&module);
        let mut vm = Interpreter::try_new_validated(module.into()).expect("validated source or wire");
        vm.run_global_ctors().expect("module initialization");
        let result = vm.execute_function(function);
        match result {
            Ok(actual) if actual.is_int() && actual.as_i64() == expected => {}
            actual => failures.push(format!("{route}: expected {expected}, got {actual:?}; emitted {emitted:?}").into()),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

const SIMPLE: &str = r#"
type Packet is { value: Int };
fn probe() -> Int {
    let mut owner = Packet { value: 7 };
    let borrowed = &owner;
    let mut copied = *borrowed;
    copied.value = 9;
    owner.value * 10 + copied.value
}
"#;

#[test]
fn dereference_copy_emits_clone_of_the_loaded_value() {
    for (route, module) in source_and_wire(SIMPLE) {
        let emitted = operations(&module);
        let mut loaded = Set::new();
        let mut copied = false;
        for instruction in &emitted {
            match instruction {
                Instruction::Deref { dst, .. } => { loaded.insert(*dst); }
                Instruction::Mov { dst, src } if loaded.contains(src) => { loaded.insert(*dst); }
                Instruction::CloneTyped { src, type_ref: TypeRef::Concrete(id), .. } if loaded.contains(src) => {
                    let owner = module.get_type(*id).expect("declared pointee");
                    assert_eq!(owner.origin_module.and_then(|m| module.get_string(m)), Some("explicit_copy"));
                    assert_eq!(module.get_string(owner.name).unwrap().rsplit('.').next(), Some("Packet"));
                    copied = true;
                }
                _ => {}
            }
        }
        assert_eq!(emitted.iter().filter(|op| is_owner_copy(op)).count(), 1, "{route}: {emitted:?}");
        assert!(copied, "{route}: dereferenced place has no value-copy boundary: {emitted:?}");
    }
}

#[test]
fn named_record_copy_already_owns_its_outer_slots() {
    check(r#"
type Packet is { value: Int };
fn probe() -> Int {
    let mut owner = Packet { value: 7 };
    let mut copied = owner;
    copied.value = 9;
    owner.value * 10 + copied.value
}
"#, 79);
}

#[test]
fn inferred_record_dereference_copy_owns_its_outer_slots() { check(SIMPLE, 79); }

#[test]
fn annotated_record_dereference_copy_owns_its_outer_slots() {
    check(r#"
type Packet is { value: Int };
fn probe() -> Int {
    let mut owner = Packet { value: 7 };
    let borrowed: &Packet = &owner;
    let mut copied: Packet = *borrowed;
    copied.value = 9;
    owner.value * 10 + copied.value
}
"#, 79);
}

#[test]
fn parentheses_preserve_the_dereferenced_place() {
    check(r#"
type Packet is { value: Int };
fn probe() -> Int {
    let mut owner = Packet { value: 7 };
    let borrowed = &owner;
    let mut copied: Packet = (*borrowed);
    copied.value = 9;
    owner.value * 10 + copied.value
}
"#, 79);
}

#[test]
fn returned_public_projection_copies_the_projected_record() {
    check(r#"
type Packet is { value: Int };
type Owner is { packet: Packet };
implement Owner { public fn packet(&self) -> &Packet { &self.packet } }
fn probe() -> Int {
    let owner = Owner { packet: Packet { value: 7 } };
    let mut copied: Packet = *owner.packet();
    copied.value = 9;
    owner.packet.value * 10 + copied.value
}
"#, 79);
}

#[test]
fn copying_a_reference_keeps_its_alias() {
    check(r#"
type Packet is { value: Int };
fn probe() -> Int {
    let mut owner = Packet { value: 7 };
    let borrowed: &mut Packet = &mut owner;
    let copied: &mut Packet = borrowed;
    copied.value = 9;
    owner.value * 10 + copied.value
}
"#, 99);
}

// Check the old shared access as a denial at the exact initializer or
// field receiver. Its exclusive counterpart must still alias the original
// Packet after the nested borrow ends, in both source and validated wire.
enum DeniedAccess {
    Annotation(&'static str),
    Write,
}

fn check_alias_pair(
    declarations: &str,
    shared: &str,
    exclusive: &str,
    denied: DeniedAccess,
    resources: bool,
) {
    let program = |setup: &str| format!(r#"
{declarations}
fn probe() -> Int {{
    let mut owner = Packet {{ value: 7 }};
    let observed = {{
        {setup}
        copied.value = 9;
        copied.value
    }};
    owner.value * 10 + observed
}}
"#);
    let source = program(shared);
    let (unit, error) = if resources {
        let unit = format!("{CLIENT}{source}");
        let error = compile_resources(RESOURCE_UNITS, Some(&unit)).err().expect("shared element");
        (unit, error)
    } else {
        let unit = format!("{STANDALONE}{source}");
        let error = compile_copy_source(&unit).err().expect("shared source");
        (unit, error)
    };
    let (site, width) = match denied {
        DeniedAccess::Annotation(initializer) => {
            assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(reason)
                if reason.contains("mutable reference annotation requires a mutable source borrow")),
                "{unit}: {error}");
            (unit.rfind(initializer).unwrap(), initializer.len())
        }
        DeniedAccess::Write => {
            assert!(matches!(&error.kind, CodegenErrorKind::TypeInference(reason)
                if reason.contains("field `value`") && reason.contains("no declared mutable projection")),
                "{unit}: {error}");
            (unit.rfind("copied.value = 9").unwrap(), "copied".len())
        }
    };
    let span = error.span.expect("source of denied access");
    assert_eq!((span.start as usize, span.end as usize), (site, site + width), "{unit}: {error}");

    let valid = program(exclusive);
    if resources {
        check_resource(&valid, 99);
    } else {
        check(&valid, 99);
    }
}

#[test]
fn dereferencing_a_reference_to_a_reference_keeps_the_inner_alias() {
    check_alias_pair(
        r#"type Packet is { value: Int };"#,
        r#"let borrowed: &mut Packet = &mut owner;
        let outer = &borrowed;
        let copied: &mut Packet = *outer;"#,
        r#"let mut borrowed: &mut Packet = &mut owner;
        let outer = &mut borrowed;
        let copied: &mut Packet = *outer;"#,
        DeniedAccess::Annotation("*outer"),
        false,
    );
}

#[test]
fn copied_record_owns_nested_record_slots() {
    check(r#"
type Packet is { value: Int };
type Owner is { stamp: Int, packet: Packet };
fn probe() -> Int {
    let owner = Owner { stamp: 1, packet: Packet { value: 7 } };
    let borrowed = &owner;
    let mut copied: Owner = *borrowed;
    copied.stamp = 2;
    copied.packet.value = 9;
    owner.stamp * 1000 + copied.stamp * 100 + owner.packet.value * 10 + copied.packet.value
}
"#, 1279);
}

#[test]
fn copied_record_owns_nested_list_slots() {
    check_resource(r#"
type Owner is { stamp: Int, items: List<Int> };
fn probe() -> Int {
    let owner = Owner { stamp: 1, items: [7] };
    let borrowed = &owner;
    let mut copied: Owner = *borrowed;
    copied.stamp = 2;
    copied.items[0] = 9;
    owner.stamp * 1000 + copied.stamp * 100 + owner.items[0] * 10 + copied.items[0]
}
"#, 1279);
}

#[test]
fn copying_the_list_itself_gets_a_separate_spine() {
    let images = resource_images(r#"
fn probe() -> Int {
    let owner: List<Int> = [7];
    let borrowed = &owner;
    let mut copied: List<Int> = *borrowed;
    copied[0] = 9;
    copied.push(2);
    owner[0] * 1000 + owner.len() * 100 + copied[0] * 10 + copied.len()
}
"#);
    // Canonical List length is a storage operation. Check both receivers
    // use its declared layout rather than an untyped sequence measurement.
    let list_hint = WellKnownType::List.len_type_hint();
    for (route, module) in &images {
        let ops = operations(module);
        assert_eq!(ops.iter().filter(|op| matches!(op,
            Instruction::Len { type_hint, .. } if *type_hint == list_hint
        )).count(), 2, "{route}: {ops:?}");
    }
    check_images(images, 7192);
}

#[test]
fn copied_record_owns_nested_variant_slots() {
    check(r#"
type Packet is { value: Int };
type Choice is Item(Packet);
type Owner is { stamp: Int, item: Choice };
fn probe() -> Int {
    let owner = Owner { stamp: 1, item: Choice.Item(Packet { value: 7 }) };
    let borrowed = &owner;
    let mut copied: Owner = *borrowed;
    copied.stamp = 2;
    match &mut copied.item { Choice.Item(packet) => { packet.value = 9; } }
    let retained = match &owner.item { Choice.Item(packet) => packet.value };
    let changed = match &copied.item { Choice.Item(packet) => packet.value };
    owner.stamp * 1000 + copied.stamp * 100 + retained * 10 + changed
}
"#, 1279);
}

#[test]
fn copied_record_owns_nested_map_slots() {
    check_resource(r#"
type Owner is { stamp: Int, items: Map<Int, Int> };
fn probe() -> Int {
    let mut items: Map<Int, Int> = Map.new();
    items.insert(1, 7);
    let owner = Owner { stamp: 1, items };
    let borrowed = &owner;
    let mut copied: Owner = *borrowed;
    copied.stamp = 2;
    copied.items.insert(1, 9);
    let retained = match owner.items.get(1) { Maybe.Some(value) => value, Maybe.None => 0 };
    let changed = match copied.items.get(1) { Maybe.Some(value) => value, Maybe.None => 0 };
    owner.stamp * 1000 + copied.stamp * 100 + retained * 10 + changed
}
"#, 1279);
}


#[test]
fn assignment_copies_the_dereferenced_record() {
    check(r#"
type Packet is { value: Int };
fn probe() -> Int {
    let owner = Packet { value: 7 };
    let borrowed = &owner;
    let mut copied = Packet { value: 0 };
    copied = *borrowed;
    copied.value = 9;
    owner.value * 10 + copied.value
}
"#, 79);
}

#[test]
fn record_field_store_copies_the_dereferenced_record() {
    check(r#"
type Packet is { value: Int };
type Holder is { packet: Packet };
fn probe() -> Int {
    let owner = Packet { value: 7 };
    let borrowed = &owner;
    let mut copied = Holder { packet: *borrowed };
    copied.packet.value = 9;
    owner.value * 10 + copied.packet.value
}
"#, 79);
}

#[test]
fn container_insertion_copies_the_dereferenced_record() {
    check_resource(r#"
type Packet is { value: Int };
fn probe() -> Int {
    let owner = Packet { value: 7 };
    let borrowed = &owner;
    let mut copied: List<Packet> = [];
    copied.push(*borrowed);
    copied[0].value = 9;
    owner.value * 10 + copied[0].value
}
"#, 79);
}

#[test]
fn parenthesized_temporary_is_not_copied() {
    for (route, module) in source_and_wire(r#"
type Packet is { value: Int };
fn fresh() -> Packet { Packet { value: 7 } }
fn probe() -> Int {
    let owned = (fresh());
    owned.value
}
"#) {
        assert!(!operations(&module).iter().any(is_owner_copy),
            "{route}: a temporary acquired a copy boundary");
        let function = module.functions.iter()
            .find(|f| module.get_string(f.name) == Some("explicit_copy.probe")).unwrap().id;
        assert_eq!(Interpreter::new(Shared::new(module).into_arc())
            .execute_function(function).expect("temporary execution").as_i64(), 7);
    }
}

// A retained handle has its own wrapper. Allocation identity and the live
// owner count are observable through the public Shared API.
fn shared_carrier_control(body: &str, copies: bool) {
    let images = resource_images(body);
    for (route, module) in &images {
        let emitted = operations(module);
        let copies_in_probe: List<_> = emitted.iter().filter(|op| is_owner_copy(op)).collect();
        assert_eq!(copies_in_probe.len(), usize::from(copies), "{route}: {emitted:?}");
        if copies {
            assert!(matches!(copies_in_probe[0], Instruction::CloneTyped {
                type_ref: TypeRef::Instantiated { base: TypeId::SHARED, args }, ..
            } if args.as_slice() == [TypeRef::Concrete(TypeId::INT)]), "{route}: {emitted:?}");
        }
    }
    check_images(images, 7);
}

#[test]
fn dereference_copy_keeps_shared_identity_and_counted_ownership() {
    shared_carrier_control(r#"
fn probe() -> Int {
    let owner: Shared<Int> = Shared.new(7);
    if owner.strong_count() != 1 { return -1; }
    {
        let borrowed = &owner;
        let copied = *borrowed;
        if !owner.ptr_eq(&copied) { return -2; }
        if owner.strong_count() != 2 || copied.strong_count() != 2 { return -3; }
        if *copied.get() != 7 { return -4; }
    }
    if owner.strong_count() != 1 { return -5; }
    *owner.get()
}
"#, true);
}

#[test]
fn reference_copy_does_not_acquire_shared_ownership() {
    shared_carrier_control(r#"
fn probe() -> Int {
    let owner: Shared<Int> = Shared.new(7);
    let borrowed = &owner;
    let copied = borrowed;
    if !owner.ptr_eq(copied) { return -1; }
    if owner.strong_count() != 1 || copied.strong_count() != 1 { return -2; }
    *copied.get()
}
"#, false);
}

#[test]
fn returning_a_dereferenced_borrow_retains_a_shared_owner() {
    check_resource(r#"
fn acquire(owner: &Shared<Int>) -> Shared<Int> {
    let copied = owner;
    *copied
}
fn probe() -> Int {
    let owner: Shared<Int> = Shared.new(7);
    {
        let peer = acquire(&owner);
        if !owner.ptr_eq(&peer) || owner.strong_count() != 2 { return -1; }
        if *peer.get() != 7 { return -2; }
    }
    if owner.strong_count() != 1 { return -3; }
    *owner.get()
}
"#, 7);
}

#[test]
fn inferred_returned_reference_layers_keep_the_alias() {
    check_alias_pair(
        r#"type Packet is { value: Int };
fn borrow(value: &mut Packet) -> &mut Packet { value }"#,
        r#"let returned = borrow(&mut owner);
        let outer = &returned;
        let copied = *outer;"#,
        r#"let mut returned = borrow(&mut owner);
        let outer = &mut returned;
        let copied = *outer;"#,
        DeniedAccess::Write,
        false,
    );
}

#[test]
fn declared_generic_method_reference_result_keeps_the_alias() {
    check_alias_pair(
        r#"type Packet is { value: Int };
type Holder<T> is { value: T };
implement<T> Holder<T> {
    fn get(&self) -> &T { &self.value }
    fn get_mut(&mut self) -> &mut T { &mut self.value }
}"#,
        r#"let holder: Holder<&mut Packet> = Holder { value: &mut owner };
        let copied: &mut Packet = *holder.get();"#,
        r#"let mut holder: Holder<&mut Packet> = Holder { value: &mut owner };
        let outer = &mut *holder.get_mut();
        let copied: &mut Packet = *outer;"#,
        DeniedAccess::Annotation("*holder.get()"),
        false,
    );
}

#[test]
fn dereferencing_a_borrowed_reference_field_keeps_the_alias() {
    check_alias_pair(
        r#"type Packet is { value: Int };
type Holder is { value: &mut Packet };"#,
        r#"let holder = Holder { value: &mut owner };
        let outer = &holder.value;
        let copied = *outer;"#,
        r#"let mut holder = Holder { value: &mut owner };
        let outer = &mut holder.value;
        let copied = *outer;"#,
        DeniedAccess::Write,
        false,
    );
}

#[test]
fn dereferencing_a_borrowed_reference_element_keeps_the_alias() {
    check_alias_pair(
        r#"type Packet is { value: Int };"#,
        r#"let items: List<&mut Packet> = [&mut owner];
        let outer = &items[0];
        let copied = *outer;"#,
        r#"let mut items: List<&mut Packet> = [&mut owner];
        let outer = &mut items[0];
        let copied = *outer;"#,
        DeniedAccess::Write,
        true,
    );
}

#[test]
fn generic_function_reference_result_keeps_the_alias() {
    check_alias_pair(
        r#"type Packet is { value: Int };
fn identity<T>(value: T) -> T { value }"#,
        r#"let returned = identity(&mut owner);
        let outer = &returned;
        let copied = *outer;"#,
        r#"let mut returned = identity(&mut owner);
        let outer = &mut returned;
        let copied = *outer;"#,
        DeniedAccess::Write,
        false,
    );
}

#[test]
fn parenthesized_affine_place_preserves_the_existing_transfer() {
    for initializer in ["original", "((original))"] {
        let source: Text = format!(r#"
mount core.base.protocols.Drop;
type Count is {{ value: Int }};
type affine Watch is {{ counter: &mut Count }};
implement Drop for Watch {{ fn drop(&mut self) {{ self.counter.value += 1; }} }}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{
        let original: Watch = Watch {{ counter: &mut counter }};
        let moved = {initializer};
    }}
    counter.value
}}
"#).into();
        for (route, module) in source_and_wire(source.as_str()) {
            let emitted = operations(&module);
            assert!(!emitted.iter().any(is_owner_copy),
                "{route}/{initializer}: an affine transfer must not clone: {emitted:?}");
            assert!(emitted.iter().any(|op| matches!(op, Instruction::LoadUnit { .. })),
                "{route}/{initializer}: the transferred source was not cleared: {emitted:?}");
            let id = module.find_function_by_name("explicit_copy.probe").unwrap();
            assert_eq!(Interpreter::new(Shared::new(module).into_arc())
                .execute_function(id).expect("affine handoff").as_i64(), 1,
                "{route}/{initializer}: one destination owns cleanup");
        }
    }
}

#[test]
fn dereference_cannot_copy_an_affine_or_linear_owner() {
    for qualifier in ["affine", "linear"] {
        for wrapper in [false, true] {
            let source: Text = if wrapper {
                format!("module explicit_copy; type {qualifier} Token is {{ value: Int }}; type Holder is {{ token: Token }}; fn probe(original: &Holder) {{ let copied = *original; }}").into()
            } else {
                format!("module explicit_copy; type {qualifier} Token is {{ value: Int }}; fn probe(original: &Token) {{ let copied = *original; }}").into()
            };
            let ast = Parser::new(source.as_str()).parse_module().expect("resource grammar");
            let result = VbcCodegen::with_config(CodegenConfig::new("explicit_copy")).compile_module(&ast);
            let error = result.expect_err("a borrowed exclusive resource cannot acquire copy or transfer permission");
            assert!(format!("{error:?}").contains("dereference copy requires an unrestricted value"),
                "{qualifier}, wrapper={wrapper}: exact resource-copy refusal: {error:?}");
        }
    }
}

#[test]
fn reordered_impl_reference_result_keeps_its_actual_parameter_layer() {
    check_alias_pair(
        r#"type Packet is { value: Int };
type Pair<A, B> is { first: A, second: B };
implement<A, B> Pair<B, A> {
    fn get(&self) -> &A { &self.second }
    fn get_mut(&mut self) -> &mut A { &mut self.second }
}"#,
        r#"let pair: Pair<Packet, &mut Packet> = Pair { first: Packet { value: 1 }, second: &mut owner };
        let copied = *pair.get();"#,
        r#"let mut pair: Pair<Packet, &mut Packet> = Pair { first: Packet { value: 1 }, second: &mut owner };
        let outer = &mut *pair.get_mut();
        let copied = *outer;"#,
        DeniedAccess::Write,
        false,
    );
}

#[test]
fn reordered_impl_owned_result_copies_its_actual_parameter() {
    check(r#"
type Packet is { value: Int };
type Pair<A, B> is { first: A, second: B };
implement<A, B> Pair<B, A> { fn get(&self) -> &A { &self.second } }
fn probe() -> Int {
    let mut owner = Packet { value: 1 };
    let pair: Pair<&mut Packet, Packet> = Pair { first: &mut owner, second: Packet { value: 7 } };
    let mut copied = *pair.get();
    copied.value = 9;
    pair.second.value * 10 + copied.value
}
"#, 79);
}

#[test]
fn mounted_same_leaf_callable_keeps_its_selected_reference_result() {
    const BORROW: &str = "module source { public fn select(value: &mut explicit_copy.Packet) -> &mut explicit_copy.Packet { value } }";
    const OWNED: &str = "module foreign { public fn select(value: &mut explicit_copy.Packet) -> explicit_copy.Packet { explicit_copy.Packet { value: 2 } } }";
    for reverse in [false, true] {
        let declarations = format!(r#"
public type Packet is {{ public value: Int }};
{} {}
mount source.{{select as chosen}};
"#, if reverse { OWNED } else { BORROW }, if reverse { BORROW } else { OWNED });
        check_alias_pair(
            &declarations,
            r#"let returned = chosen(&mut owner);
            let outer = &returned;
            let copied = *outer;"#,
            r#"let mut returned = chosen(&mut owner);
            let outer = &mut returned;
            let copied = *outer;"#,
            DeniedAccess::Write,
            false,
        );
    }
}

#[test]
fn container_copy_authority_comes_from_real_source_declarations() {
    // Exercise the standalone, serialized declaration import as well as the
    // full bodies used by the execution probes.
    let producer = compile_resources(RESOURCE_UNITS, None).expect("production declarations");
    let client = format!("{CLIENT}fn probe(a: List<Int>, b: Map<Int, Int>, c: Shared<Int>) -> Int {{ 7 }}");
    let ast = Parser::new(&client).parse_module().expect("consumer grammar");
    for (route, dependency) in images(producer) {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("explicit_copy"));
        codegen.initialize();
        codegen.import_bootstrap_nominal_dependencies(&[&ast], &[&dependency])
            .expect("actual source-owned declaration import");
        codegen.collect_unit_declarations(&[&ast]).expect("consumer declarations");
        codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).expect("consumer bodies");
        let module = codegen.finalize_module_from_state().expect("consumer module");
        // A producer-local collection ID is remapped on import. Follow the
        // actual consumer signature to its exact source-owned descriptor.
        let probe = module.find_function_by_name("explicit_copy.probe").expect("consumer");
        let params = module.get_function(probe).unwrap().semantic_parameter_types()
            .expect("consumer declarations");
        assert_eq!(params.len(), 3);
        for (param, (kind, owner, arity, fields)) in params.iter().zip([
            (WellKnownType::List, "core.collections.list", 1, 3),
            (WellKnownType::Map, "core.collections.map", 2, 4),
            (WellKnownType::Shared, "core.base.memory", 1, 3),
        ]) {
            let Some(ty @ TypeRef::Instantiated { base, args }) = param else {
                panic!("{route}: missing {kind:?} declaration: {param:?}");
            };
            assert_eq!(module.declared_runtime_carrier(*base), Some(kind), "{route}: {ty:?}");
            assert_eq!(args.len(), arity);
            assert!(args.iter().all(|arg| arg == &TypeRef::Concrete(TypeId::INT)));
            let declaration = module.get_type(*base).expect("canonical declaration");
            assert_eq!(declaration.origin_module.and_then(|id| module.get_string(id)), Some(owner), "{route}");
            assert_eq!(declaration.fields.len(), fields);
            assert!(declaration.fields.iter().all(|field| field.declaration_type.is_some()), "{route}: original semantic fields");
            assert_eq!(module.resource_discipline(ty), verum_common::ResourceDiscipline::Unrestricted, "{route}: {owner}");
        }
    }
}

#[test]
fn shared_cleanup_checks_the_allocation_before_selecting_its_drop() {
    use verum_vbc::drop_plan::{DropPlan, build};

    for (route, module) in resource_images(
        r#"
mount core.base.protocols.Drop;
type Report is protocol { fn amount(&self) -> Int; };
type First is { digit: Int };
type Second is { digit: Int };
implement Drop for First { fn drop(&mut self) { self.digit = 0; } }
implement Drop for Second { fn drop(&mut self) { self.digit = 1; } }
implement Report for First { fn amount(&self) -> Int { self.digit } }
implement Report for Second { fn amount(&self) -> Int { self.digit } }
fn owners(a: Shared<First>, b: Shared<Second>, c: Shared<dyn Report>) {}
"#,
    ) {
        let id = module
            .find_function_by_name("explicit_copy.owners")
            .unwrap();
        let params = module
            .get_function(id)
            .unwrap()
            .semantic_parameter_types()
            .unwrap();
        let payload = |index: usize| {
            let ty = params[index].as_ref().unwrap();
            let TypeRef::Instantiated { base, args } = ty else {
                panic!("{route}: {ty:?}")
            };
            let DropPlan::Glue {
                owner, type_args, ..
            } = build(&module, ty).unwrap()
            else {
                panic!("{route}: expected Shared.drop")
            };
            assert_eq!(owner, *base);
            assert_eq!(type_args.as_ref(), args.as_slice());
            args[0].clone()
        };
        let (first, second, erased) = (payload(0), payload(1), payload(2));
        let release = |issued: &TypeRef| {
            assert!(module.heap_element_matches(issued, &erased).unwrap());
            let DropPlan::Glue { function, .. } = build(&module, issued).unwrap() else {
                panic!("{route}: expected concrete Drop")
            };
            function
        };
        assert_ne!(release(&first), release(&second));
        assert!(build(&module, &erased).is_err(), "{route}");

        let requested = params[2].as_ref().unwrap();
        let owner = requested.base_type_id().unwrap();
        let pointer = module.get_type(owner).unwrap().fields[0]
            .declaration_type
            .as_ref()
            .unwrap();
        let TypeRef::Reference { inner, .. } = pointer else {
            panic!("{route}")
        };
        let allocation = inner.base_type_id().unwrap();
        for mutation in 0..5 {
            let mut damaged = module.clone();
            let handle = damaged.types.iter_mut().find(|ty| ty.id == owner).unwrap();
            if mutation == 0 {
                handle.drop_fn = None;
            }
            if mutation == 1 {
                handle.fields[0].declaration_type = None;
            }
            let storage = damaged
                .types
                .iter_mut()
                .find(|ty| ty.id == allocation)
                .unwrap();
            match mutation {
                2 => storage.fields.swap(0, 1),
                3 => storage.fields[2].offset = 0,
                4 => storage.fields[2].declaration_type = Some(first.clone()),
                _ => {}
            }
            let error = build(&damaged, requested).unwrap_err();
            assert!(error.contains("Shared"), "{route} {mutation}: {error}");
        }
    }
}

#[test]
fn incomplete_container_declarations_do_not_authorize_copy_operations() {
    // The records alone do not declare a bound, an insertion method or a
    // retain operation. Check the original failure at each distinct boundary.
    let map = compile_resources(&[("collections/map.vr", "Map Slot")], None)
        .expect_err("Map requires the declared Hash bound");
    assert!(matches!(&map.kind, CodegenErrorKind::InvalidSourceSignature(reason)
        if reason.contains("unresolved protocol bound 'Hash' on 'Map'")), "{map:?}");

    let list = compile_resources(&[("collections/list.vr", "List")], Some(r#"
        module explicit_copy;
        mount core.collections.list.List;
        fn probe() { let mut values: List<Int> = []; values.push(7); }
    "#)).expect_err("a record declaration cannot supply List.push");
    assert!(matches!(&list.kind, CodegenErrorKind::UndefinedFunction(name)
        if name == "core.collections.list.List.push"), "{list:?}");

    let shared = compile_resources(&[("base/memory.vr", "Shared SharedInner")], None)
        .expect("actual owner and allocation declarations");
    let handle = TypeRef::Instantiated {
        base: TypeId::SHARED, args: [TypeRef::Concrete(TypeId::INT)].into_iter().collect(),
    };
    for (route, module) in images(shared) {
        let error = verum_vbc::copy_plan::build(&module, &handle).expect_err("missing retain body");
        assert!(error.contains("requires its declared Clone body"), "{route}: {error}");
    }
}

#[test]
fn implicit_assignment_cannot_copy_an_affine_or_linear_owner() {
    for qualifier in ["affine", "linear"] {
        for wrapper in [false, true] {
            let owner = if wrapper { "Holder" } else { "Token" };
            let source: Text = format!(
                "module explicit_copy; type {qualifier} Token is {{ value: Int }}; \
                 type Holder is {{ token: Token }}; \
                 fn replace(destination: &mut {owner}, original: &{owner}) {{ \
                     *destination = original; \
                 }}"
            ).into();
            let ast = Parser::new(source.as_str()).parse_module().expect("resource grammar");
            let error = VbcCodegen::with_config(CodegenConfig::new("explicit_copy"))
                .compile_module(&ast)
                .expect_err("assignment cannot duplicate a borrowed exclusive owner");
            assert!(
                format!("{error:?}").contains("dereference copy requires an unrestricted value"),
                "{qualifier}, wrapper={wrapper}: {error:?}"
            );
        }
    }
}


#[test]
fn implicit_assignment_after_explicit_dereference_materializes_once() {
    for declaration in ["Packet", "Selected"] {
        let body = format!(r#"
            type Packet is {{ value: Int }};
            type Selected is Packet;
            fn probe() -> Int {{
                let owner = Packet {{ value: 7 }};
                let first = &owner;
                let second = &first;
                let mut copied: {declaration} = Packet {{ value: 0 }};
                copied = *second;
                copied.value = 9;
                owner.value * 10 + copied.value
            }}
        "#);
        for (route, module) in source_and_wire(&body) {
            let emitted = operations(&module);
            assert_eq!(emitted.iter().filter(|op| is_owner_copy(op)).count(), 1,
                "{declaration}/{route}: extra copy: {emitted:?}");
            assert_eq!(emitted.iter().filter(|op| matches!(op, Instruction::CloneTyped { .. })).count(), 1,
                "{declaration}/{route}: a single reference-to-value boundary: {emitted:?}");
        }
        check(&body, 79);
    }
}

#[test]
fn owned_call_results_are_values_and_borrowed_call_results_still_load() {
    for body in [
        "fn read() -> Int { 73 } fn probe() -> Int { *read() }",
        r#"
        type Reading<T> is { value: T };
        implement<T> Reading<T> {
            fn read(self) -> T { self.value }
        }
        fn probe() -> Int {
            let item: Reading<Int> = Reading { value: 73 };
            *item.read()
        }
        "#,
    ] {
        let images = source_and_wire(body);
        for (route, module) in &images {
            let ops = operations(module);
            assert!(
                !ops.iter().any(|op| matches!(op,
                    Instruction::ChkRef { .. } | Instruction::Deref { .. })),
                "{route}: {ops:?}",
            );
        }
        check_images(images, 73);
    }
    check(
        "fn borrow(x: &Int) -> &Int { x } fn probe() -> Int { let n = 73; *borrow(&n) }",
        73,
    );
}

// T6650: inspect the actual generic bodies, not just an application which
// could select the separate VM table representation.
#[test]
fn map_decomposition_retires_the_old_slot_with_both_witnesses() {
    let images = resource_images(r#"
fn probe() -> Int {
    let mut items: Map<Int, Int> = Map.new();
    let mut k = 10;
    while k < 30 {
        items.insert(k, k);
        k = k + 1;
    }
    items.insert(1, 7);
    let prior = match items.insert(1, 9) { Maybe.Some(value) => value, Maybe.None => 0 };
    let current = match items.get(1) { Maybe.Some(value) => value, Maybe.None => 0 };
    prior * 10 + current
}
"#);
    for (route, m) in images {
        let method = |name: &str| {
            let id = m.find_function_by_name(&format!("core.collections.map.Map.{name}"))
                .unwrap_or_else(|| panic!("{route}: missing Map.{name}"));
            m.get_function(id).unwrap()
        };
        let producer = method("take_slot_at");
        let TypeRef::Instantiated { base, .. } = &producer.return_type else {
            panic!("{route}: erased Map slot result: {:?}", producer.return_type);
        };
        for name in ["advance_bucket", "swap_in_table"] {
            let f = method(name);
            let TypeRef::Reference { inner, .. } = &f.params[0].type_ref else {
                panic!("{route} {name}: missing receiver");
            };
            let TypeRef::Instantiated { args, .. } = inner.as_ref() else {
                panic!("{route} {name}: erased receiver");
            };
            assert!(matches!(args.as_slice(), [TypeRef::Generic(k), TypeRef::Generic(v)] if k != v));
            let slot = TypeRef::Instantiated { base: *base, args: args.clone() };
            let start = f.bytecode_offset as usize;
            let ops = decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize]).unwrap();
            let root = ops.iter().find_map(|op| match op {
                Instruction::DropTyped { src, type_ref } if type_ref == &slot => Some(*src),
                _ => None,
            }).unwrap_or_else(|| panic!("{route} {name}: lost slot cleanup {slot:?}: {ops:?}"));
            let mut detached = Set::new();
            for (pc, op) in ops.iter().enumerate() {
                if let Instruction::SetF { obj, field_idx, value } = op && *obj == root {
                    assert!(ops[..pc].iter().any(|op| matches!(op,
                        Instruction::LoadUnit { dst } if dst == value)));
                    assert!(detached.insert(*field_idx), "{route} {name}: double transfer");
                }
            }
            assert_eq!(detached, [0, 1].into_iter().collect(), "{route} {name}: {ops:?}");
        }
        // The canonical VBC 2.167 exchange must address the value at byte
        // eight of a four-word Slot. A generic pointer replace cannot
        // check the bucket extent or identify the value field.
        // Public insertion has its own probe and exchange. Check the two
        // producers independently, including the path executed by probe.
        for name in ["insert", "insert_internal"] {
            use verum_vbc::instruction::MemSubOpcode;
            let f = method(name);
            let start = f.bytecode_offset as usize;
            let ops = decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize]).unwrap();
            let mut exchanges = 0;
            for op in &ops {
                let Instruction::MemExtended { sub_op, operands } = op else { continue };
                assert_ne!(*sub_op, MemSubOpcode::Replace as u8, "{route} {name}: untyped replace");
                if *sub_op == MemSubOpcode::MapReplaceValue as u8 {
                    assert!(operands.ends_with(&[32, 8]), "{route} {name}: wrong slot layout {op:?}");
                    exchanges += 1;
                }
            }
            assert_eq!(exchanges, 1, "{route} {name}: expected one checked Map value exchange");
        }
        #[cfg(feature = "heap_census")]
        let (slot, take) = (*base, producer.id);
        let probe = m.find_function_by_name("explicit_copy.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(m.into()).expect("validated map client");
        vm.run_global_ctors().expect("module initialization");
        let actual = vm.execute_function(probe).expect("replace an existing key");
        assert!(actual.is_int() && actual.as_i64() == 79, "{route}: {actual:?}");
        #[cfg(feature = "heap_census")]
        {
            // Retiring the distinct replacement slot in write_vacant is
            // insufficient: the slot returned by take_slot_at must retire too.
            let census = vm.state.heap.census();
            assert!(census.complete, "{route}: incomplete allocation history");
            let mut issued = 0;
            for row in &census.traffic {
                if row.type_id == slot && row.origin.is_some_and(|site| site.function_id == take) {
                    issued += row.objects;
                    assert_eq!(row.retired_objects, row.objects, "{route}: {row:?}");
                    assert_eq!(row.retired_bytes, row.bytes, "{route}: {row:?}");
                }
            }
            assert!(issued > 0, "{route}: replacement bypassed the source Slot producer");
            assert!(census.rows.iter().all(|row| row.type_id != slot), "{route}: live Slot");
        }
    }
}

fn add_text_witnesses(units: &mut List<(&str, &str)>) {
    units.push(("intrinsics/runtime/text.vr", "text_as_bytes text_fxhash text_eq_checked"));
    units.push(("text/text.vr", concat!(
        "Text Text.as_bytes PartialEq@Text.eq Eq@Text Hash@Text.hash Hash@Text.hash_value ",
        "mount:text_as_bytes mount:text_fxhash mount:text_eq_checked",
    )));
}

#[test]
fn direct_methods_preserve_disjoint_list_growth() {
    // Create the option before the list so only the independent consuming
    // call lies between construction and the first append.
    let client = [CLIENT, r#"
fn probe() -> Int {
    let bound: Maybe<Int> = Maybe.Some(17);
    let mut names: List<Text> = List.new();
    let count = bound.unwrap_or(0);
    let mut i = 0;
    while i < count {
        names.push("v");
        i = i + 1;
    }
    names.len()
}
"#].concat();
    let mut units = List::from(RESOURCE_UNITS);
    let (_, methods) = units.iter_mut().find(|(p, _)| *p == "base/maybe.vr").unwrap();
    *methods = "Maybe Maybe<T>.unwrap_or mount:Result";
    let module = compile_resources(&units, Some(&client)).unwrap();
    check_disjoint_growth(module, 17);
}

fn check_disjoint_growth(module: VbcModule, expected: i64) {
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = Shared::new(module).into_arc();
    for (route, linked) in [("source", true), ("wire", false)] {
        let mut steps = [0; 2];
        for (index, limit) in [0, 1_000_000].into_iter().enumerate() {
            // Operand validation alone leaves the assembled image without
            // ownership authority. Exercise both checked execution images.
            let image = if linked {
                InterpreterImage::from_linked(module.clone())
            } else {
                InterpreterImage::decode(&wire)
            }.unwrap();
            let probe = image.module().find_function_by_name("explicit_copy.probe").unwrap();
            let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
            vm.run_global_ctors().unwrap();
            vm.state.config.max_instructions = limit;
            let live = |v: &Interpreter| (
                v.state.heap.object_count(), v.state.heap.allocated(), v.state.cbgr_allocations.len(),
            );
            let baseline = live(&vm);
            for _ in 0..3 {
                assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(expected));
                assert_eq!(live(&vm), baseline, "{route} limit={limit}");
            }
            steps[index] = vm.state.global_instruction_count;
        }
        assert!(steps[0] < steps[1], "{route}: expected direct calls {steps:?}");
    }
}

#[test]
fn map_and_list_retire_all_temporary_owners() {
    let client = [CLIENT, r#"
fn probe() -> Int {
    let mut counts: Map<Text, Int> = Map.new();
    counts.insert("k", 7);
    let mut names: List<Text> = List.new();
    let mut sum = 0;
    let mut i = 0;
    while i < 65 {
        let prior = counts.get("k").unwrap_or(0);
        let old = counts.insert("k", prior + 1).unwrap();
        sum = sum + old;
        names.push("v");
        i = i + 1;
    }
    sum + names.len()
}
"#].concat();
    // Use the declared mutable receiver and element cleanup from the library.
    let mut units = List::from(RESOURCE_UNITS);
    let (_, methods) = units.iter_mut().find(|(path, _)| *path == "base/maybe.vr").unwrap();
    *methods = "Maybe Maybe<T>.unwrap_or Maybe<T>.unwrap mount:Result";
    add_text_witnesses(&mut units);
    let mut modules = selected_modules(&units, Some(&client));
    checked_stdlib::check_pure_declarations(&mut modules);
    // Replacement returns each previous value, 7 through 71, plus 65 appends.
    check_disjoint_growth(compile_selected(&modules).unwrap(), 2600);
}

#[test]
fn equal_heap_text_owners_survive_map_reentry() {
    let client = [CLIENT, r#"
fn read(values: &Map<Text, Int>, name: Text) -> Int {
    let found: Maybe<Int> = values.get(name);
    match found { Maybe.Some(value) => value, Maybe.None => -1 }
}
fn seed(name: Text) -> Map<Text, Int> {
    let mut values: Map<Text, Int> = Map.new();
    values.insert(name, 11);
    values
}
fn rotate(mut values: Map<Text, Int>, lookup: Text, replacement: Text) -> Map<Text, Int> {
    let prior = read(&values, lookup);
    values.remove(lookup);
    if values.len() == 0 { values.insert(replacement, prior + 31); }
    values
}
fn probe(mut values: Map<Text, Int>, name: Text, absent: Text) -> Int {
    if values.len() != 1 || read(&values, absent) != -1 { return -2; }
    let found = read(&values, name);
    values.remove(name);
    if values.len() != 0 || read(&values, name) != -1 { return -3; }
    found
}
"#].concat();
    // The final call consumes the owner. Its drop needs the real Map
    // declaration, and the hash and equality calls need the Text witnesses.
    let mut units = List::from(RESOURCE_UNITS);
    let (_, methods) = units.iter_mut().find(|(p, _)| *p == "collections/map.vr").unwrap();
    let selection = format!(
        "{methods} Map<K,V>.len Map<K,V>.remove Map<K,V>.remove_value_at Map<K,V>.remove_slot Map<K,V>.compact"
    );
    *methods = &selection;
    add_text_witnesses(&mut units);
    let mut modules = selected_modules(&units, Some(&client));
    checked_stdlib::check_pure_declarations(&mut modules);
    for (_, module) in images(compile_selected(&modules).unwrap()) {
        let [seed, rotate, probe] = ["explicit_copy.seed", "explicit_copy.rotate", "explicit_copy.probe"]
            .map(|name| module.find_function_by_name(name).unwrap());
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let (a, b) = ("@acme/tool-A", "@acme/tool-B");
        for (name, absent) in [(a, b), (b, a), (a, b)] {
            // Allocate all owners up front so pointer reuse cannot fake a hit.
            let keys = [name; 4].map(|s| vm.alloc_string(s).unwrap());
            for (i, key) in keys.iter().enumerate() {
                assert!(key.is_regular_ptr());
                assert!(keys[..i].iter().all(|prior| prior.to_bits() != key.to_bits()));
            }
            let wrong = vm.alloc_string(absent).unwrap();
            let map = vm.execute_function_with_args(seed, &[keys[0]]).unwrap();
            let map = vm.execute_function_with_args(rotate, &[map, keys[1], keys[2]]).unwrap();
            let result = vm.execute_function_with_args(probe, &[map, keys[3], wrong]).unwrap();
            assert_eq!(result.try_as_i64(), Some(42));
        }
    }
}
