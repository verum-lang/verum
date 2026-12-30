//! T1196: mutable Map access must alias the value slot owned by its runtime carrier.
//!
//! Compile the complete production Map module and its caller without filtering or
//! replacing the Slot/get_mut declarations. List and primitive bodies are also
//! compiled so collection helpers execute the real Drop and Clone implementations. The mount
//! loader supplies other dependency declarations. Callers use real map literals (NewMap) to select the runtime
//! carrier; source-only Map.new takes a different route from the ordinary
//! archive compiler. The adversarial bytecode test replaces only its own caller helper. Each executed
//! case must reach its own scalar oracle. This is a
//! source/wire interpreter gate, not a type-checker, AOT or lifetime-verifier gate.
#![cfg(feature = "codegen")]

use std::sync::{Arc, OnceLock};
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_vbc::bytecode::decode_instructions;
use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::VbcModule;

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;
#[path = "support/checked_stdlib.rs"]
mod checked_stdlib;

const PRODUCTION_MAP: &str = include_str!("../../../core/collections/map.vr");
const CALLER: &str = r#"
module mutable_map_values;
mount core.collections.map.Map;
mount core.collections.set.Set;
mount core.mem.allocator.AllocError;

type Cell is { padding: Int, value: Int };
type Options is { version: Int, features: Maybe<Cell>, optional: Maybe<Bool> };
type Dependency is Requirement(Int) | Detailed(Options);
type Holder is { padding: Int, values: Map<Text, Int>, key: Text };

fn unit_keys_are_values() -> Int {
    let mut values: Map<Unit, Int> = { (): 17 };
    let before = match values.get(()) { Maybe.Some(n) => n, Maybe.None => -7 };
    let old = match values.insert((), 25) { Maybe.Some(n) => n, Maybe.None => -13 };
    assert_eq(values.len(), 1);
    assert(matches_unit_entry(&values));
    assert(values.try_reserve(64) is Result.Ok(_));
    let removed = match values.remove(()) { Maybe.Some(n) => n, Maybe.None => -19 };
    assert_eq(values.len(), 0);
    before * 1000 + old * 100 + removed
}

fn matches_unit_entry(values: &Map<Unit, Int>) -> Bool {
    match values.get_key_value(&()) {
        Maybe.Some(pair) => *pair.0 == () && *pair.1 == 25,
        Maybe.None => false,
    }
}

fn unit_set_membership() -> Int {
    let mut values: Set<Unit> = Set.new();
    assert(values.insert(()));
    assert(!values.insert(()));
    assert(values.contains(()));
    assert_eq(values.len(), 1);
    assert(values.remove(()));
    assert(!values.contains(()));
    assert(values.insert(()));
    values.clear();
    values.len()
}

fn read_number(values: &Map<Int, Int>, key: Int) -> Int {
    match values.get(key) { Maybe.Some(n) => n, Maybe.None => panic("key missing") }
}

fn fallible_insert_contract() -> Int {
    let mut values: Map<Int,Int> = { 11: 17 };
    let old = match values.try_insert(11, 25) { Result.Ok(Maybe.Some(n)) => n, _ => 0 };
    let fresh = match values.try_insert(12, 44) { Result.Ok(Maybe.None) => 1, _ => 0 };
    assert_eq(read_number(&values, 11), 25);
    old * 1000 + fresh * 100 + read_number(&values, 12)
}

fn conditional_insert_contract() -> Int {
    let mut values: Map<Int, Int> = { 1: 17, 17: 36 };
    let rejected = match values.insert_if_absent(1, 25) { Result.Err(n) => n, _ => 0 };
    // All three keys start in the same bucket of the literal's table.
    match values.insert_if_absent(33, 44) {
        Result.Ok(slot) => { *slot = 51; },
        Result.Err(_) => panic("absent key rejected"),
    }
    assert_eq(read_number(&values, 17), 36);
    rejected * 1000 + read_number(&values, 1) * 100 + read_number(&values, 33)
}

fn fallible_growth_preserves_entries() -> Int {
    let mut values: Map<Int, Int> = { 3: 17 };
    let old_capacity = values.capacity();
    let requested = match values.try_reserve(100000000) {
        Result.Err(AllocError.OutOfMemory { requested }) => requested,
        _ => 0,
    };
    assert(requested >= 1600000000);
    assert_eq(values.capacity(), old_capacity);
    assert_eq(values.len(), 1);
    read_number(&values, 3)
}

fn read_int(values: &Map<Text, Int>, key: Text) -> Int {
    match values.get(key) {
        Maybe.Some(value) => value,
        Maybe.None => -1000,
    }
}

fn replace(values: &mut Map<Text, Int>, key: &Text, replacement: Int) -> Int {
    match values.get_mut(key) {
        Maybe.Some(value) => {
            let previous = *value;
            *value = replacement;
            previous
        },
        Maybe.None => -2000,
    }
}

fn read_dependency(values: &Map<Text, Dependency>) -> Int {
    match values.get(&"codec") {
        Maybe.Some(Dependency.Detailed(options)) => {
            assert(options.optional is Maybe.Some(false));
            match &options.features {
                Maybe.Some(cell) => options.version * 10000 + cell.padding * 100 + cell.value,
                _ => -2,
            }
        },
        Maybe.Some(Dependency.Requirement(value)) => value,
        _ => -1,
    }
}

fn read_control() -> Int {
    let mut values: Map<Text, Int> = { "codec": 7 };
    values.insert("other", 19);
    read_int(&values, "codec") * 100 + read_int(&values, "other")
}

fn inspect_slot(value: &Int) -> Int { *value }
fn pass_slot() -> Int {
    let values: Map<Int, Int> = { 7: 41 };
    match values.get_key_value(&7) {
        Maybe.Some(pair) => inspect_slot(pair.1),
        Maybe.None => 0,
    }
}

fn borrowed_entry() -> Int {
    let values: Map<Int, Int> = { 1: 7, 17: 19 };
    assert(values.get_key_value(&33) is Maybe.None);
    match values.get_key_value(&17) {
        Maybe.Some(entry) => *entry.0 * 100 + *entry.1,
        Maybe.None => -1,
    }
}

fn direct_write_through() -> Int {
    let mut values: Map<Text, Int> = { "codec": 7 };
    values.insert("other", 19);
    match values.get_mut(&"codec") {
        Maybe.Some(value) => {
            assert_eq(*value, 7);
            *value = 43;
            assert_eq(*value, 43);
        },
        Maybe.None => panic("present key lost"),
    }
    assert_eq(values.len(), 2);
    read_int(&values, "codec") * 100 + read_int(&values, "other")
}

fn empty_and_missing_keys() -> Int {
    let mut values: Map<Text, Int> = { "removed": 0 };
    values.clear();
    assert(values.get_mut(&"absent") is Maybe.None);
    values.insert("codec", 7);
    assert(values.get_mut(&"absent") is Maybe.None);
    assert_eq(values.len(), 1);
    read_int(&values, "codec")
}

fn forwarded_mutable_receiver_and_key() -> Int {
    let mut values: Map<Text, Int> = { "codec": 7 };
    let key = "codec";
    assert_eq(replace(&mut values, &key, 43), 7);
    read_int(&values, key)
}

fn record_field_receiver_and_key() -> Int {
    let mut values: Map<Text, Int> = { "codec": 7 };
    let mut holder = Holder { padding: 991, values: values, key: "codec" };
    assert_eq(replace(&mut holder.values, &holder.key, 43), 7);
    assert_eq(holder.padding, 991);
    assert_eq(read_int(&values, "codec"), 7);
    read_int(&holder.values, "codec")
}

fn owned_record_lookup() -> Int {
    let mut values: Map<Int, Cell> = { 1: Cell { padding: 61, value: 7 } };
    let observed = values.get(1);
    match values.get_mut(&1) {
        Maybe.Some(cell) => cell.value = 31,
        Maybe.None => panic("present record key lost"),
    }
    let before = match observed {
        Maybe.Some(cell) => cell.padding * 100 + cell.value,
        Maybe.None => panic("missing earlier record"),
    };
    match values.get(1) {
        Maybe.Some(cell) => before * 100 + cell.value,
        Maybe.None => panic("missing updated record"),
    }
}

fn whole_variant_replacement() -> Int {
    let mut values: Map<Text, Dependency> = { "codec": Dependency.Detailed(Options {
        version: 13,
        features: Maybe.Some(Cell { padding: 93, value: 7 }),
        optional: Maybe.Some(false),
    }) };
    assert_eq(read_dependency(&values), 139307);
    match values.get_mut(&"codec") {
        Maybe.Some(value) => *value = Dependency.Requirement(61),
        Maybe.None => panic("present variant key lost"),
    }
    read_dependency(&values)
}

fn nested_payload_mutation() -> Int {
    let mut values: Map<Text, Dependency> = { "codec": Dependency.Detailed(Options {
        version: 13,
        features: Maybe.Some(Cell { padding: 93, value: 7 }),
        optional: Maybe.Some(false),
    }) };
    assert_eq(read_dependency(&values), 139307);
    match values.get_mut(&"codec") {
        Maybe.Some(Dependency.Detailed(options)) => {
            options.version = 17;
            match &mut options.features {
                Maybe.Some(cell) => {
                    cell.padding = 37;
                    cell.value = 11;
                },
                _ => panic("expected features"),
            }
        },
        _ => panic("expected detailed dependency"),
    }
    read_dependency(&values)
}

fn collision_chain() -> Int {
    let mut values: Map<Int, Int> = { 1: 7, 17: 19 };
    match values.get_mut(&17) {
        Maybe.Some(value) => *value = 43,
        Maybe.None => panic("collision key lost"),
    }
    assert(values.get_mut(&33) is Maybe.None);
    let first = match values.get(1) { Maybe.Some(value) => value, _ => -1000 };
    let second = match values.get(17) { Maybe.Some(value) => value, _ => -2000 };
    assert_eq(values.len(), 2);
    first * 100 + second
}

fn shared_tag_scalar() -> Int {
    let mut values: Map<Int, Int> = { 10: 520 };
    match values.get_mut(&10) {
        Maybe.Some(value) => {
            assert_eq(*value, 520);
            *value = 731;
            assert_eq(*value, 731);
        },
        Maybe.None => panic("scalar key lost"),
    }
    match values.get(10) { Maybe.Some(value) => value, _ => -1 }
}

fn grow_after_borrow_ends() -> Int {
    let mut values: Map<Int, Int> = { 1: 7 };
    match values.get_mut(&1) {
        Maybe.Some(value) => *value = 43,
        Maybe.None => panic("initial key lost"),
    }
    for key in 2..66 { values.insert(key, key + 100); }
    assert_eq(values.len(), 65);
    assert_eq(match values.get(1) { Maybe.Some(value) => value, _ => -1 }, 43);
    assert_eq(match values.get(65) { Maybe.Some(value) => value, _ => -1 }, 165);
    match values.get_mut(&65) {
        Maybe.Some(value) => *value = 211,
        Maybe.None => panic("grown key lost"),
    }
    match values.get(65) { Maybe.Some(value) => value, _ => -1 }
}

fn key_and_value_iterators() -> Int {
    let values: Map<Int, Int> = { 1: 11, 17: 19 };
    let mut keys = values.keys();
    let first = match keys.next() { Maybe.Some(key) => *key, _ => -1000 };
    let second = match keys.next() { Maybe.Some(key) => *key, _ => -2000 };
    assert(keys.next() is Maybe.None);
    assert(keys.next() is Maybe.None);
    assert(first != second);
    let mut items = values.values();
    let left = match items.next() { Maybe.Some(item) => *item, _ => -3000 };
    let right = match items.next() { Maybe.Some(item) => *item, _ => -4000 };
    assert(items.next() is Maybe.None);
    assert(left != right);
    (first + second) * 100 + left + right
}

fn collected_keys_and_values() -> Int {
    let mut values: Map<Int, Int> = { 1: 11, 17: 19 };
    let keys = values.keys_list();
    let items = values.values_list();
    assert_eq(keys.len(), 2);
    assert_eq(items.len(), 2);
    assert_eq(keys[0] + keys[1], 18);
    assert_eq(items[0] + items[1], 30);
    values.clear();
    assert_eq(keys[0] + keys[1], 18);
    assert_eq(items[0] + items[1], 30);
    assert_eq(values.keys_list().len(), 0);
    assert_eq(values.values_list().len(), 0);
    let mut empty_keys = values.keys();
    let mut empty_values = values.values();
    assert(empty_keys.next() is Maybe.None);
    assert(empty_values.next() is Maybe.None);
    1830
}

fn record_values_and_fresh_empty_iterators() -> Int {
    let values: Map<Int, Cell> = {
        1: Cell { padding: 101, value: 7 },
        17: Cell { padding: 303, value: 19 },
    };
    let mut items = values.values();
    let first = match items.next() { Maybe.Some(value) => value, _ => panic("first value") };
    let second = match items.next() { Maybe.Some(value) => value, _ => panic("second value") };
    assert_eq(first.padding + second.padding, 404);
    assert_eq(first.value + second.value, 26);
    assert(items.next() is Maybe.None);
    let empty: Map<Int, Cell> = Map.new();
    let mut keys = empty.keys();
    let mut items = empty.values();
    assert(keys.next() is Maybe.None);
    assert(items.next() is Maybe.None);
    assert_eq(empty.keys_list().len(), 0);
    assert_eq(empty.values_list().len(), 0);
    40426
}


type DropCounter is { count: &mut Int };
implement Drop for DropCounter {
    fn drop(&mut self) { *self.count = *self.count + 1; }
}
type NestedCounter is { inner: DropCounter };
type affine OwnedKey is { id: Int, guard: DropCounter };
implement Eq for OwnedKey {
    fn eq(&self, other: &OwnedKey) -> Bool { self.id == other.id }
}
implement Hash for OwnedKey {
    fn hash(&self, hasher: &mut Hasher) { hasher.write_int(self.id); }
}

type ReusableKey is { id: Int, guard: DropCounter };
implement Eq for ReusableKey {
    fn eq(&self, other: &ReusableKey) -> Bool { self.id == other.id }
}
implement Hash for ReusableKey {
    fn hash(&self, hasher: &mut Hasher) { hasher.write_int(self.id); }
}

fn destroy_owned_entries(count: &mut Int) {
    let values: Map<Int, NestedCounter> = {
        1: NestedCounter { inner: DropCounter { count: count } },
        17: NestedCounter { inner: DropCounter { count: count } },
    };
}

fn destroy_borrowed_entry(value: &DropCounter) {
    let values: Map<Int, &DropCounter> = { 1: value };
}

fn borrowed_entry_survives() -> Int {
    let mut count = 0;
    let guard = DropCounter { count: &mut count };
    destroy_borrowed_entry(&guard);
    count
}

fn destroy_owned_key(count: &mut Int) {
    let key = OwnedKey { id: 1, guard: DropCounter { count: count } };
    let values: Map<OwnedKey, Int> = { (key): 19 };
}

fn observe_key_copies(count: &mut Int) -> Int {
    let key = ReusableKey { id: 7, guard: DropCounter { count: count } };
    {
        let values: Map<ReusableKey, Int> = { (key): 19 };
    };
    key.id
}

fn copied_key_lifetimes() -> Int {
    let mut count = 0;
    let id = observe_key_copies(&mut count);
    count * 10 + id
}

fn owned_key_dropped_once() -> Int {
    let mut count = 0;
    destroy_owned_key(&mut count);
    count
}


fn escape_local_entry() -> Maybe<(&Int, &Int)> {
    let values: Map<Int, Int> = { 7: 41 };
    values.get_key_value(&7)
}

fn read_after_drop() -> Int {
    match escape_local_entry() { Maybe.Some(pair) => *pair.1, Maybe.None => 0 }
}

fn read_after_remove_reinsert() -> Int {
    let mut values: Map<Int, Int> = { 7: 41 };
    match values.get_key_value(&7) {
        Maybe.Some(pair) => {
            values.remove(7);
            values.insert(7, 99);
            *pair.1
        },
        Maybe.None => 0,
    }
}

fn read_after_growth() -> Int {
    let mut values: Map<Int, Int> = { 7: 41 };
    match values.get_key_value(&7) {
        Maybe.Some(pair) => {
            values.reserve(2048);
            *pair.0
        },
        Maybe.None => 0,
    }
}

fn write_after_clear() -> Int {
    let mut values: Map<Int, Int> = { 7: 41 };
    match values.get_mut(&7) {
        Maybe.Some(value) => {
            values.clear();
            *value = 42;
            42
        },
        Maybe.None => 0,
    }
}

fn owned_entries_dropped_once() -> Int {
    let mut count = 0;
    destroy_owned_entries(&mut count);
    count
}
"#;

// A body is registered by its declaring span, including the mounted file ID.
// Re-parsing every dependency as the entry file loses this identity.
fn mounted_file(module: &VbcModule, name: &str) -> verum_ast::span::FileId {
    let mut files = module.types.iter().filter_map(|ty| {
        let declaration = ty.source_declaration.as_ref()?;
        (declaration.name.as_str() == name).then_some(declaration.span.file_id)
    });
    let file = files.next().unwrap_or_else(|| panic!("missing mounted declaration for {name}"));
    assert!(files.all(|id| id == file), "ambiguous mounted declaration for {name}");
    file
}

// Exercise the complete suppliers, including the prelude already injected
// by the mount loader, without waiting for whole-program code generation.
#[test]
fn mounted_collection_suppliers_are_checked_at_their_own_declarations() {
    use verum_ast::{FunctionDecl, ItemKind, decl::ImplItemKind, source_signature};
    let paths = [
        "base/maybe.vr", "base/memory.vr", "base/result.vr", "base/protocols.vr",
        "base/primitives.vr", "base/panic.vr", "intrinsics/arithmetic.vr",
        "intrinsics/memory.vr", "intrinsics/runtime/text.vr", "intrinsics/platform.vr",
        "intrinsics/type_info.vr", "text/text.vr", "text/char.vr", "collections/list.vr",
        "collections/slice.vr", "collections/deque.vr", "time/duration.vr",
    ];
    let mut units: List<_> = paths.iter().enumerate().map(|(i, path)| {
        let mut unit = selected_stdlib::source_unit(path, "*", i);
        verum_ast::prelude::inject_implicit_prelude_mount(&mut unit);
        unit
    }).collect();
    let inspect = |units: &[verum_ast::Module], checked: bool| {
        let mut count = 0;
        let mut inspect_body = |f: &FunctionDecl| {
            if f.body.is_some() && source_signature::needs_pure_write_evidence(f) {
                assert_eq!(source_signature::check_pure_write_evidence(f, false).is_ok(),
                    checked, "unexpected evidence at {:?}", f.span);
                count += 1;
            }
        };
        for item in units.iter().flat_map(|unit| unit.items.iter()) {
            match &item.kind {
                ItemKind::Function(f) => inspect_body(f),
                ItemKind::Impl(decl) => {
                    for member in &decl.items {
                        if let ImplItemKind::Function(f) = &member.kind {
                            inspect_body(f);
                        }
                    }
                }
                _ => {}
            }
        }
        count
    };
    let count = inspect(&units, false);
    assert!(count > 0);
    checked_stdlib::check_pure_declarations_for_target(&mut units, verum_ast::cfg::TargetConfig::host());
    assert_eq!(inspect(&units, true), count);
}

// T6780. Keep the test callers in the Map module so they can use the real
// private helpers. Supply the full hash explicitly to force exact collisions
// and separate the cost of creating the hash and table from the lookup.
const COLLIDING_HASH_CALLERS: &str = r#"
fn seeded_collision_table(hash: Int) -> Map<Int, Int> {
    let mut table: Map<Int, Int> = Map.with_capacity(8);
    let home = table.insert_vacant(11, 41, hash);
    let wrapped = table.insert_vacant(22, 73, hash);
    assert_eq(home, table.capacity() - 1);
    assert_eq(wrapped, 0);
    table
}

fn repeated_collision_lookup(table: Map<Int, Int>, hash: Int, other: Int, rounds: Int) -> Int {
    let mut count = 0;
    while count < rounds {
        let index = match table.find_index(&22, hash) {
            Maybe.Some(index) => index,
            Maybe.None => return -1,
        };
        if index != 0 { return -2; }
        if table.find_index(&33, hash) is Maybe.Some(_) { return -3; }
        if table.find_index(&22, other) is Maybe.Some(_) { return -4; }
        count += 1;
    }
    count
}
"#;

fn source() -> Arc<VbcModule> {
    static MODULE: OnceLock<Arc<VbcModule>> = OnceLock::new();
    MODULE
        .get_or_init(|| {
            let source = format!("{PRODUCTION_MAP}\n{COLLIDING_HASH_CALLERS}");
            let map = Parser::new(&source)
                .parse_module()
                .expect("production Map grammar");
            let caller = Parser::new(CALLER).parse_module().expect("caller grammar");
            let mut codegen = VbcCodegen::new();
            let mut module = codegen.compile_mounted_program(
                &map,
                concat!(env!("CARGO_MANIFEST_DIR"), "/../../core/collections/map.vr"),
                concat!(env!("CARGO_MANIFEST_DIR"), "/../../core"),
                |units, target| {
                    checked_stdlib::check_pure_declarations_for_target(units, target);
                    Ok(())
                },
                |codegen, declarations, sources| {
                    // Re-parsing these files would drop the checked body facts and
                    // make their definitions disagree with the declaration pass.
                    let primitives = &sources[&mounted_file(&declarations, "TryFromIntError")].1;
                    let list = &sources[&mounted_file(&declarations, "ListIter")].1;
                    drop(declarations);
                    // Mounts installed the declarations. The exercised collection helpers
                    // also need the executable Int.clone and List.drop bodies.
                    codegen
                        .compile_unit_items(&[primitives, list], ItemFailurePolicy::Strict)
                        .expect("complete primitive and List implementations");
                    codegen
                        .collect_unit_declarations(&[&caller])
                        .expect("caller declarations");
                    codegen
                        .compile_unit_items(&[&caller], ItemFailurePolicy::Strict)
                        .expect("caller bodies");
                    Ok(())
                },
            ).expect("complete module with mounted implementations");
            module.resolve_protocol_dispatch();
            assert_real_mutable_body(&module);
            assert_runtime_carrier_callers(&module);
            Arc::new(module)
        })
        .clone()
}

fn wire() -> Arc<VbcModule> {
    static MODULE: OnceLock<Arc<VbcModule>> = OnceLock::new();
    MODULE
        .get_or_init(|| {
            let bytes = verum_vbc::serialize::serialize_module(&source()).expect("wire writer");
            let module = verum_vbc::deserialize::deserialize_module(&bytes).expect("wire reader");
            assert_real_mutable_body(&module);
            assert_runtime_carrier_callers(&module);
            Arc::new(module)
        })
        .clone()
}

fn assert_real_mutable_body(module: &VbcModule) {
    use verum_vbc::{
        encoding::{decode_reg, decode_varint},
        instruction::{BinaryIntOp, CbgrSubOpcode, LayoutProperty, MemSubOpcode, Reg},
        types::{StringId, TypeParamId, TypeRef},
        FunctionDescriptor,
    };

    // get_mut separates the bucket lookup from the mutable projection. Check
    // the edges in the executable image, not unrelated methods in the mount.
    let method = |name: &str| {
        let mut candidates = module.functions.iter().filter(|f| {
            module.get_string(f.name).is_some_and(|s| s.strip_prefix("core.collections.map.").unwrap_or(s) == name)
        });
        let f = candidates.next().unwrap_or_else(|| panic!("missing {name}"));
        assert!(candidates.next().is_none(), "ambiguous {name}");
        assert!(f.has_source_body && f.bytecode_length > 1, "missing body for {name}");
        let start = f.bytecode_offset as usize;
        let end = start + f.bytecode_length as usize;
        (f, decode_instructions(&module.bytecode[start..end]).expect("Map body"))
    };
    let (get, entry) = method("Map.get_mut");
    let (lookup, key) = method("Map.lookup_key_index");
    let (find, probe) = method("Map.find_index");
    let (address, read) = method("Map.slot_address");
    let (value, write) = method("Map.value_mut_at");
    let owner = get.parent_type.expect("Map receiver");
    let require_call = |code: &[Instruction], target: &FunctionDescriptor| {
        assert_eq!(target.parent_type, Some(owner));
        let name = module.get_string(target.name).unwrap();
        let called = code.iter().any(|op| match op {
            Instruction::CallM { receiver: Reg(0), method_id, args, .. } =>
                module.get_string(StringId(*method_id)) == Some(name)
                    && usize::from(args.count) + 1 == target.params.len(),
            Instruction::Call { func_id, args, .. } | Instruction::TailCall { func_id, args } =>
                *func_id == target.id.0 && usize::from(args.count) == target.params.len(),
            _ => false,
        });
        assert!(called, "missing call to {name} in {code:?}");
    };
    require_call(&entry, lookup);
    require_call(&entry, value);
    require_call(&key, find);

    // Both pointer projections scale the index by the declared Slot<K,V>
    // stride. A constant 32, an unrelated layout query, or a raw word stride
    // would lose the generic layout evidence.
    let bucket = |code: &[Instruction]| {
        let Some((base, pointer, after)) = code.windows(3).enumerate().find_map(|(pc, ops)| {
            let [
                Instruction::TypeLayout { dst: stride, type_ref: TypeRef::Instantiated { base, args }, property: LayoutProperty::Stride },
                Instruction::BinaryI { op: BinaryIntOp::Mul, dst: bytes, a: Reg(1), b },
                Instruction::MemExtended { sub_op, operands },
            ] = ops else { return None };
            if *sub_op != MemSubOpcode::PtrAddT as u8 || stride != b ||
                args.as_slice() != [TypeRef::Generic(TypeParamId(0)), TypeRef::Generic(TypeParamId(1))] {
                return None;
            }
            let mut cursor = 0;
            let result = decode_reg(operands, &mut cursor).unwrap();
            let _table = decode_reg(operands, &mut cursor).unwrap();
            let offset = decode_reg(operands, &mut cursor).unwrap();
            (offset == *bytes && operands[cursor..] == [1]).then_some((*base, result, pc + 3))
        }) else { panic!("missing typed bucket offset in {code:?}") };
        (base, pointer, after)
    };
    let (slot, mut pointer, after) = bucket(&write);
    assert_eq!(bucket(&read).0, slot);
    let layout = module.get_type(slot).expect("declared Slot<K,V>");
    assert!(matches!(module.get_string(layout.name), Some("Slot" | "core.collections.map.Slot")));
    assert_eq!(module.get_string(layout.fields[2].name), Some("hash"));
    assert_eq!(module.get_string(layout.fields[1].name), Some("value"));

    // A single checked probe now scans Slot.hash for vacancies and matching
    // hashes. Slot addressing and key equality still belong to find_index.
    assert!(module.header.version_minor >= verum_vbc::format::MAP_PROBE_HASH_VERSION);
    let map = module.get_type(owner).expect("declared Map<K,V>");
    assert_eq!(module.get_string(map.fields[2].name), Some("entries"));
    assert_eq!(module.get_string(map.fields[1].name), Some("cap"));
    let mut scans = probe.iter().enumerate().filter_map(|(i, op)| match op {
        Instruction::MemExtended { sub_op, operands } if *sub_op == MemSubOpcode::MapProbeHash as u8 =>
            Some((i, operands)),
        _ => None,
    });
    let (at, operands) = scans.next().expect("missing MapProbeHash in Map.find_index");
    assert!(scans.next().is_none(), "duplicate MapProbeHash in Map.find_index");
    let [.., Instruction::GetF { obj: Reg(0), dst: entries, field_idx: 2 },
        Instruction::GetF { obj: Reg(0), dst: cap, field_idx: 1 }] = &probe[..at]
    else { panic!("probe does not read Map.entries and Map.cap from self in {probe:?}") };
    let mut cursor = 0;
    let [hit, table, capacity, start, hash] =
        std::array::from_fn(|_| decode_reg(operands, &mut cursor).expect("MapProbeHash register"));
    assert_eq!((table, capacity), (*entries, *cap));
    assert_eq!(hash, Reg(2), "probe must use the hash parameter");
    assert_ne!(start, hash, "probe distance must be independent of the hash");
    assert_ne!(table, capacity);
    assert!(hit.0 < find.register_count && start.0 < find.register_count);
    let slot_bytes = u8::try_from(layout.fields.len() * 8).unwrap();
    let hash_field = layout.fields.iter().position(|f| module.get_string(f.name) == Some("hash")).unwrap();
    let hash_offset = u8::try_from(hash_field * 8).unwrap();
    assert_eq!(&operands[cursor..], &[slot_bytes, hash_offset]);
    let candidate = &probe[at + 1..];
    require_call(candidate, address);
    assert!(candidate.iter().any(|op| matches!(op,
        Instruction::CallM { receiver, method_id, args, .. }
            if *receiver != Reg(0) && args.count == 1
                && module.get_string(StringId(*method_id)).is_some_and(|s| s.rsplit('.').next() == Some("eq"))
    )), "missing candidate key equality in {candidate:?}");

    // Follow the computed address across the optional specialization
    // marker and register moves. A clobber or a jump breaks the chain.
    let mut tail = write[after..].iter();
    let field_ref = tail.find(|op| match op {
        Instruction::Spec { reg, expected_type } if *reg == pointer && *expected_type == slot.0 => false,
        Instruction::Mov { dst, src } if *src == pointer => {
            pointer = *dst;
            false
        }
        _ => true,
    });
    assert!(field_ref.is_some_and(|op| {
        let Instruction::CbgrExtended { sub_op, operands } = op else { return false };
        if *sub_op != CbgrSubOpcode::RefField as u8 { return false; }
        let mut cursor = 0;
        let _dst = decode_reg(operands, &mut cursor).unwrap();
        let base = decode_reg(operands, &mut cursor).unwrap();
        let field = decode_varint(operands, &mut cursor).unwrap();
        base == pointer && field == 1 && cursor == operands.len()
    }), "missing reference to the bucket's value in {write:?}");
}

fn assert_runtime_carrier_callers(module: &VbcModule) {
    for name in [
        "read_control",
        "direct_write_through",
        "empty_and_missing_keys",
        "forwarded_mutable_receiver_and_key",
        "record_field_receiver_and_key",
        "whole_variant_replacement",
        "nested_payload_mutation",
        "collision_chain",
        "shared_tag_scalar",
        "grow_after_borrow_ends",
    ] {
        let qualified = format!("mutable_map_values.{name}");
        let function = module
            .functions
            .iter()
            .find(|function| module.get_string(function.name) == Some(qualified.as_str()))
            .expect("exact caller body");
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let instructions = decode_instructions(&module.bytecode[start..end]).expect("caller body");
        assert!(
            instructions
                .iter()
                .any(|instruction| matches!(instruction, Instruction::NewMap { .. })),
            "{name}: real literal constructor selects runtime Map carrier"
        );
        if name != "read_control" {
            assert!(
                instructions.iter().any(|instruction| match instruction {
                    Instruction::CallM { method_id, .. } => module
                        .get_string(verum_vbc::types::StringId(*method_id))
                        .is_some_and(|method| method == "get_mut" || method.ends_with(".get_mut")),
                    // Two cases intentionally call the parsed forwarding helper.
                    Instruction::Call { func_id, .. } =>
                        module
                            .get_function(verum_vbc::module::FunctionId(*func_id))
                            .and_then(|callee| module.get_string(callee.name))
                            == Some("mutable_map_values.replace"),
                    _ => false,
                }),
                "{name}: selected mutable method or reference-forwarding helper"
            );
        }
    }
}

fn check(name: &str, expected: i64) {
    let mut failures: List<Text> = List::new();
    for (route, module) in [("source", source()), ("wire", wire())] {
        let qualified = format!("mutable_map_values.{name}");
        let entry = module
            .functions
            .iter()
            .find(|function| module.get_string(function.name) == Some(qualified.as_str()))
            .expect("exact caller entry")
            .id;
        match Interpreter::new(module).execute_function(entry) {
            Ok(value) if value.is_int() && value.as_i64() == expected => {}
            outcome => failures
                .push(format!("{route}/{name}: expected {expected}, got {outcome:?}").into()),
        }
    }
    assert!(failures.is_empty(), "{failures:?}");
}

#[test]
fn existing_owned_lookup_control() {
    check("read_control", 719);
}

#[test]
fn sparse_and_signed_map_keys_project_through_the_declared_index() {
    let caller = r#"
        module mutable_map_values;
        mount core.collections.map.Map;
        fn read_signed_key(values: &Map<Int, Int>, key: Int) -> Int {
            values[key]
        }
        fn signed_key_projection() -> Int {
            let mut scores: Map<Int, Int> = Map.new();
            scores.insert(73, 123);
            scores.insert(0, 13);
            scores.insert(-1, 27);
            assert_eq(scores[73], 123);
            assert_eq(scores[0], 13);
            assert_eq(scores[-1], 27);
            scores.insert(73, 89);
            read_signed_key(&scores, 73)
        }
    "#;
    for module in map_images(&[caller], true) {
        assert!(module.functions.iter().any(|f| {
            matches!(module.get_string(f.name), Some("core.collections.map.Map.index" | "Map.index"))
                && f.has_source_body && f.bytecode_length > 1
        }), "must retain the actual Index<K> implementation");
        for (name, expected) in [("read_signed_key", 1), ("signed_key_projection", 3)] {
            let entry = module.find_function_by_name(&format!("mutable_map_values.{name}")).unwrap();
            let caller = module.get_function(entry).unwrap();
            let start = caller.bytecode_offset as usize;
            let end = start + caller.bytecode_length as usize;
            let code = decode_instructions(&module.bytecode[start..end]).unwrap();
            let mut calls = 0;
            for op in &code {
                match op {
                    Instruction::CallM { method_id, .. } => {
                        let method = module.get_string(verum_vbc::types::StringId(*method_id)).unwrap();
                        if method == "index" || method.ends_with(".index") {
                            calls += 1;
                        }
                    }
                    Instruction::GetE { .. } | Instruction::MapGet { .. } =>
                        panic!("{name}: a key must never bypass Index via {op:?}"),
                    _ => {}
                }
            }
            assert_eq!(calls, expected, "{name}: {code:?}");
        }
        let entry = module.find_function_by_name("mutable_map_values.signed_key_projection").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(89));
    }
}

#[test]
fn implicit_map_index_uses_only_the_returned_owners_relocated_slot() {
    use verum_common::Map;
    use verum_vbc::{codegen::CodegenConfig, module::FunctionId, types::StringId};

    // No client import, local declaration, method call, or annotation names Map.
    // Even a same-named lexical function must not stand in for the hidden slot.
    let [_, provider] = map_images(&[r#"
        module score_provider;
        mount core.collections.map.Map;
        public type Scores is { public entries: Map<Int, Int> };
    "#], true);
    let client = Parser::new(r#"
        module score_client;
        mount score_provider.Scores;
        fn index(key: Int) -> Int { key }
        fn relay(src: &Scores) -> &Scores { src }
        fn probe(src: &Scores) -> Int { relay(src).entries[-1] }
    "#).parse_module().unwrap();
    let method = provider.functions.iter().find(|f| {
        matches!(provider.get_string(f.name), Some("core.collections.map.Map.index" | "Map.index"))
            && f.has_source_body && f.bytecode_length > 1
    }).expect("production Map.index must be present in the wire image");
    let offset = provider.functions.iter().map(|f| f.id.0).max().unwrap() + 64;
    let id = FunctionId(offset + method.id.0);
    for omit in [true, false] {
        let mut consumer = VbcCodegen::with_config(CodegenConfig::new("score_client"));
        consumer.import_archive_module_types(&provider);
        let ids: Map<_, _> = provider.functions.iter()
            .filter(|f| !omit || f.id != method.id)
            .map(|f| (f.id.0, FunctionId(offset + f.id.0)))
            .collect();
        assert!(consumer.merge_archive_function_bodies(&provider, &ids.into()) > 0);
        consumer.check_source_declaration_error().unwrap();
        consumer.collect_unit_declarations(&[&client]).unwrap();
        consumer.resolve_pending_imports();
        assert!(consumer.ctx_mut().lookup_function_by_id(id).is_none());
        let result = consumer.compile_unit_items(&[&client], ItemFailurePolicy::Strict);
        if omit {
            let error = result.expect_err("a declaration without its relocated slot cannot execute");
            assert!(error.to_string().contains("no declared read projection"), "{error}");
            continue;
        }
        result.unwrap();
        assert!(consumer.ctx_mut().functions.values().all(|f| f.id != id));
        let linked = consumer.finalize_module().unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&linked).unwrap();
        let linked = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let caller = linked.find_function_by_name("score_client.probe").unwrap();
        let caller = linked.get_function(caller).unwrap();
        let start = caller.bytecode_offset as usize;
        let code = decode_instructions(&linked.bytecode[start..start + caller.bytecode_length as usize]).unwrap();
        let mut calls = 0;
        for op in &code {
            match op {
                Instruction::CallM { method_id, .. } => {
                    let name = linked.get_string(StringId(*method_id)).unwrap();
                    if name.ends_with(".index") || name == "index" {
                        assert_eq!(name, "core.collections.map.Map.index");
                        calls += 1;
                    }
                }
                Instruction::GetE { .. } | Instruction::MapGet { .. } =>
                    panic!("an opaque return is still a keyed projection: {op:?}"),
                _ => {}
            }
        }
        assert_eq!(calls, 1, "{code:?}");
        assert!(linked.functions.iter().any(|f| {
            f.source_definition.is_some() && f.source_definition == method.source_definition
                && f.has_source_body && f.bytecode_length > 1
        }));
    }
}

#[test]
fn missing_index_body_is_not_a_forward_or_a_flat_collection_access() {
    let protocols = selected_stdlib::nominal_declaration("base/protocols.vr", "Index IndexMut", 0);
    let owner = Parser::new(r#"
        module score_store;
        mount core.base.protocols.Index;
        public type Map is { measurement: Int };
        implement Index<Int> for Map {
            type Output = Int;
            fn index(&self, key: Int) -> &Int { &self.measurement }
        }
    "#).parse_module().unwrap();
    let consumer = Parser::new(r#"
        module score_reader;
        mount score_store.Map;
        fn probe(table: &Map) -> Int { table[73] }
    "#).parse_module().unwrap();
    let mut cg = VbcCodegen::with_config(verum_vbc::codegen::CodegenConfig::new(""));
    cg.initialize();
    cg.collect_unit_declarations(&[&protocols, &owner, &consumer]).unwrap();
    cg.resolve_pending_imports();
    // The declaration is linked, but the providing module's body is absent.
    cg.compile_unit_items(&[&consumer], ItemFailurePolicy::Strict).unwrap();
    let error = cg.finalize_module().expect_err("the real Index body is required");
    let message = error.to_string();
    assert!(message.contains("index") && message.contains("no loaded implementation"), "{message}");
}

#[test]
fn foreign_map_name_uses_its_own_index_and_cannot_write_without_index_mut() {
    let protocols = selected_stdlib::nominal_declaration("base/protocols.vr", "Index IndexMut", 0);
    let compile = |operation: &str| {
        let source = format!(r#"
            module local_scores;
            mount core.base.protocols.Index;
            type Map is {{ stamp: Int, measurement: Int }};
            implement Index<Int> for Map {{
                type Output = Int;
                fn index(&self, idx: Int) -> &Int {{ &self.measurement }}
            }}
            fn read() -> Int {{
                let mut table = Map {{ stamp: 17, measurement: 53 }};
                {operation}
            }}
        "#);
        let caller = Parser::new(&source).parse_module().expect("local Map grammar");
        let mut cg = VbcCodegen::with_config(verum_vbc::codegen::CodegenConfig::new(""));
        cg.initialize();
        cg.collect_unit_declarations(&[&protocols, &caller])?;
        cg.resolve_pending_imports();
        cg.compile_unit_items(&[&caller], ItemFailurePolicy::Strict)?;
        cg.finalize_module()
    };
    let module = compile("table[-1]").expect("local Index implementation");
    let entry = module.find_function_by_name("local_scores.read").unwrap();
    let value = Interpreter::new(Arc::new(module)).execute_function(entry).unwrap();
    assert_eq!(value.try_as_i64(), Some(53));
    let error = compile("table[0] = 11; table[0]").expect_err("no IndexMut implementation");
    assert!(error.to_string().contains("mutable"), "{error}");
}

#[test]
fn length_of_source_maps_literals_and_structural_sequences() {
    let caller = Parser::new(r#"
module projected_lengths;
mount core.collections.map.Map;
type Holder is { padding: Int, values: Map<Text, Int>, key: Text };

implement Holder {
    fn value_count(&self) -> Int { self.values.len() }
}

fn source_map_count() -> Int {
    let empty: Map<Text, Int> = Map.new();
    if empty.len() != 0 { return -1; }
    let table = Holder { padding: 11, values: Map.new(), key: "owner" };
    table.value_count()
}

fn literal_map_count() -> Int {
    let table = Holder { padding: 11, values: { "one": 1, "two": 2 }, key: "owner" };
    table.value_count()
}

type Measure is { value: Int };
implement Measure {
    fn len(&self) -> Int { self.value }
}
type Readings is { measure: Measure, items: [Int; 3] };

fn slice_count(values: &[Byte]) -> Int { values.len() }
fn observed<T>(value: T) -> T { value }

fn measure_lengths() -> Int {
    let readings = Readings { measure: Measure { value: 47 }, items: [18, 6, 9] };
    let bytes: [Byte; 5] = [0_u8; 5];
    if observed(readings.items.len()) != 3 { return -1; }
    if observed(bytes.len()) != 5 { return -2; }
    if slice_count(b"abc") != 3 { return -3; }
    if slice_count(b"") != 0 { return -4; }
    readings.measure.len()
}
"#).parse_module().expect("projected length program");
    let declarations = |source: &str, file: verum_ast::FileId, names: &[&str]| {
        let mut module = verum_fast_parser::FastParser::new()
            .parse_module_str(source, file).expect("production collection declarations");
        module.items.retain(|item| match &item.kind {
            verum_ast::ItemKind::Module(decl) => decl.items.is_none(),
            verum_ast::ItemKind::Mount(_) => true,
            kind => kind.type_or_protocol_name().is_some_and(|name| names.contains(&name.as_str())),
        });
        module
    };
    let protocols = declarations(include_str!("../../../core/base/protocols.vr"),
        verum_ast::FileId::new(1), &["Hash", "Eq", "PartialEq", "Hasher"]);
    let map_file = verum_ast::FileId::new(2);
    let mut map = declarations(PRODUCTION_MAP, map_file, &["Map", "Slot"]);
    let methods = cursor_methods(PRODUCTION_MAP, map_file, &[("Map", &["new", "len"])]);
    map.items.extend(methods.items.into_iter().filter(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Impl(decl)
            if matches!(decl.kind, verum_ast::decl::ImplKind::Inherent(_)))
    }));
    // Map.new calls the real mounted null pointer producer.
    let memory = selected_stdlib::source_unit("intrinsics/memory.vr", "null_ptr_mut", 2);
    let units = [&protocols, &memory, &map, &caller];
    let mut codegen = VbcCodegen::with_config(verum_vbc::codegen::CodegenConfig::new(""));
    codegen.initialize();
    codegen.collect_unit_declarations(&units).expect("declared Map and caller");
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).expect("actual Map.new and Map.len");
    let mut original = codegen.finalize_module().expect("projected length program");
    original.resolve_protocol_dispatch();
    let bytes = verum_vbc::serialize::serialize_module(&original).expect("wire writer");
    let loaded = verum_vbc::deserialize::deserialize_module(&bytes).expect("wire reader");
    for (route, module) in [("source", original), ("wire", loaded)] {
        let module = Arc::new(module);
        for (name, expected) in [
            ("source_map_count", 0), ("literal_map_count", 2),
            ("measure_lengths", 47),
        ] {
            let entry = module.find_function_by_name(&format!("projected_lengths.{name}")).unwrap();
            let result = Interpreter::new(module.clone()).execute_function(entry);
            assert!(matches!(result, Ok(value) if value.try_as_i64() == Some(expected)),
                "{route}/{name}: {result:?}");
        }
    }
}

#[test]
fn foreign_map_name_preserves_its_length_method() {
    use verum_vbc::bytecode::encode_instruction;
    use verum_vbc::instruction::Reg;
    use verum_vbc::interpreter::InterpreterError;

    let ast = Parser::new(r#"
        module local_measurement;
        type Map is { initial: Int, multiplier: Int };
        implement Map {
            fn len(&self) -> Int { self.initial * self.multiplier }
        }
        type Holder is { table: Map };
        fn projected(holder: &Holder) -> Int { holder.table.len() }
        fn measure() -> Int {
            let table = Map { initial: 6, multiplier: 7 };
            assert_eq(table.len(), 42);
            projected(&Holder { table: Map { initial: 3, multiplier: 17 } })
        }
    "#).parse_module().expect("user Map grammar");
    let mut module = VbcCodegen::new().compile_module(&ast).expect("user Map program");
    let entry = module.find_function_by_name("local_measurement.measure").expect("entry");
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("wire writer");
    let loaded = verum_vbc::deserialize::deserialize_module(&bytes).expect("wire reader");
    for module in [module.clone(), loaded] {
        let value = Interpreter::new(Arc::new(module)).execute_function(entry).expect("user length");
        assert_eq!(value.try_as_i64(), Some(51));
    }

    // Replay the former lowering of the field read. The hint cannot grant
    // the canonical Map layout to an unrelated record.
    let projected = module.find_function_by_name("local_measurement.projected").unwrap();
    let start = module.bytecode.len() as u32;
    for instruction in [
        Instruction::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 },
        Instruction::Len { dst: Reg(2), arr: Reg(1), type_hint: 2 },
        Instruction::Ret { value: Reg(2) },
    ] {
        encode_instruction(&instruction, &mut module.bytecode);
    }
    let body = &mut module.functions[projected.0 as usize];
    body.bytecode_offset = start;
    body.bytecode_length = module.bytecode.len() as u32 - start;
    body.register_count = body.register_count.max(3);
    body.instructions = None;
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let loaded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let error = Interpreter::new(Arc::new(loaded)).execute_function(entry).unwrap_err();
    assert!(matches!(error, InterpreterError::InvalidOperand { ref message }
        if message.contains("Map length")), "{error}");
}

#[test]
fn unit_is_a_valid_hash_key_across_lookup_growth_and_removal() {
    check("unit_keys_are_values", 18725);
}

#[test]
fn unit_is_a_valid_set_element_across_insert_remove_and_clear() {
    check("unit_set_membership", 0);
}

#[test]
fn fallible_insert_returns_the_replaced_value() {
    check("fallible_insert_contract", 17144);
}
#[test]
fn vacant_insert_borrows_its_own_collision_slot() {
    check("conditional_insert_contract", 26751);
}
#[test]
fn rejected_growth_returns_typed_allocation_failure_and_preserves_map() {
    check("fallible_growth_preserves_entries", 17);
}
#[test]
fn shared_entry_lookup_reads_both_stored_slots() {
    check("borrowed_entry", 1719);
}
#[test]
fn keys_and_values_preserve_the_source_iterator_contract() {
    check("key_and_value_iterators", 1830);
}
#[test]
fn source_collection_helpers_consume_key_and_value_iterators() {
    check("collected_keys_and_values", 1830);
}
#[test]
fn iterators_preserve_record_values_and_handle_unallocated_maps() {
    check("record_values_and_fresh_empty_iterators", 40426);
}
#[test]
fn scalar_replacement_writes_the_original_value_slot() {
    check("direct_write_through", 4319);
}
#[test]
fn absent_keys_never_create_a_reference_or_entry() {
    check("empty_and_missing_keys", 7);
}
#[test]
fn forwarded_map_and_key_references_keep_the_original_slot() {
    check("forwarded_mutable_receiver_and_key", 43);
}
#[test]
fn record_field_map_and_key_references_keep_the_original_slot() {
    check("record_field_receiver_and_key", 43);
}
#[test]
fn owned_lookup_is_independent_of_later_slot_mutation() {
    check("owned_record_lookup", 610731);
}
#[test]
fn replacing_a_variant_replaces_the_stored_value() {
    check("whole_variant_replacement", 61);
}
#[test]
fn nested_variant_mutation_is_observable_through_the_original_map() {
    check("nested_payload_mutation", 173711);
}

#[test]
fn full_width_hash_collisions_wrap_without_boxing_probe_arithmetic() {
    use verum_vbc::value::{BoxedIntegerCapacityGuard, Value, ValueTableUsage};

    for (route, module) in [("source", source()), ("wire", wire())] {
        let seed = module.find_function_by_name("core.collections.map.seeded_collision_table").unwrap();
        let lookup = module.find_function_by_name("core.collections.map.repeated_collision_lookup").unwrap();
        let mut vm = Interpreter::new(module);
        // Both hashes start in the last bucket. Only MAX + 1 overflows i64.
        let hashes = [Value::from_i64((1_i64 << 62) - 1), Value::from_i64(i64::MAX)];
        for [hash, other] in [hashes, [hashes[1], hashes[0]]] {
            let table = vm.execute_function_with_args(seed, &[hash]).unwrap();
            let before = ValueTableUsage::current_thread();
            // Reject even transient boxes that frame cleanup might retire.
            let _guard = BoxedIntegerCapacityGuard::with_max_entries(
                before.boxed_i64.entries as u64,
                before.boxed_i128.entries as u64,
            );
            let rounds = 64;
            let result = vm
                .execute_function_with_args(lookup, &[table, hash, other, Value::from_i64(rounds)])
                .unwrap_or_else(|err| panic!("{route}, hash={hash:?}: {err:?}"));
            assert_eq!(result.try_as_i64(), Some(rounds), "{route}, hash={hash:?}");
            let after = ValueTableUsage::current_thread();
            assert_eq!(after.boxed_i64, before.boxed_i64, "{route}, hash={hash:?}");
            assert_eq!(after.boxed_i128, before.boxed_i128, "{route}, hash={hash:?}");
        }
    }
}

#[test]
fn colliding_keys_and_missing_chain_keep_their_own_slots() {
    check("collision_chain", 743);
}
#[test]
fn scalar_with_shared_type_bits_is_still_a_value_slot() {
    check("shared_tag_scalar", 731);
}
#[test]
fn growth_after_the_borrow_ends_preserves_prior_writes() {
    check("grow_after_borrow_ends", 211);
}


#[test]
fn flat_map_runs_nested_value_destructors_once() {
    check("owned_entries_dropped_once", 2);
}

#[test]
fn flat_map_copies_an_unrestricted_key_and_preserves_its_source() {
    // One drop per independently owned value and the original id is readable.
    check("copied_key_lifetimes", 27);
}

#[test]
fn flat_map_runs_owned_key_destructor_once() {
    check("owned_key_dropped_once", 1);
}

#[test]
fn flat_map_leaves_borrowed_values_alive() {
    check("borrowed_entry_survives", 0);
}

#[test]
fn managed_map_slots_reject_reads_and_writes_after_ownership_ends() {
    use verum_vbc::interpreter::{CbgrViolationKind, InterpreterError};
    for (route, module) in [("source", source()), ("wire", wire())] {
        for name in [
            "read_after_drop",
            "read_after_remove_reinsert",
            "read_after_growth",
            "write_after_clear",
        ] {
            let entry = module
                .find_function_by_name(&format!("mutable_map_values.{name}"))
                .unwrap();
            let error = Interpreter::new(module.clone())
                .execute_function(entry)
                .unwrap_err();
            assert!(
                matches!(
                    error,
                    InterpreterError::CbgrViolation {
                        kind: CbgrViolationKind::UseAfterFree,
                        ..
                    }
                ),
                "{route}/{name}: {error}"
            );
        }
    }
}

#[test]
fn raw_bytecode_cannot_export_a_live_managed_slot() {
    use verum_vbc::bytecode::encode_instruction;
    use verum_vbc::instruction::CbgrSubOpcode;
    use verum_vbc::interpreter::InterpreterError;

    let mut module = (*source()).clone();
    let caller = module
        .find_function_by_name("mutable_map_values.pass_slot")
        .unwrap();
    let callee = module
        .find_function_by_name("mutable_map_values.inspect_slot")
        .unwrap();
    let start = module.bytecode.len() as u32;
    encode_instruction(
        &Instruction::CbgrExtended {
            sub_op: CbgrSubOpcode::RefRawAddr as u8,
            operands: vec![1, 0],
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::RetV, &mut module.bytecode);
    let body = &mut module.functions[callee.0 as usize];
    body.bytecode_offset = start;
    body.bytecode_length = module.bytecode.len() as u32 - start;
    body.register_count = body.register_count.max(2);
    body.instructions = None;
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    for module in [module, wire] {
        let error = Interpreter::new(Arc::new(module))
            .execute_function(caller)
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidOperand { ref message } if message.contains("managed slot")),
            "{error}"
        );
    }
}

// T1200 exercises the bodies reached by the declared cursor and its cleanup.
// The complete Map owner is compiled independently by source() above.
fn cursor_methods(
    source: &str,
    file: verum_ast::span::FileId,
    methods: &[(&str, &[&str])],
) -> verum_ast::Module {
    use verum_ast::ItemKind;
    use verum_ast::decl::{ImplItemKind, ImplKind};
    let mut module = verum_fast_parser::FastParser::new()
        .parse_module_str(source, file)
        .expect("production collection grammar");
    module.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Module(decl) => decl.items.is_none(),
        ItemKind::Impl(decl) => {
            let receiver = match &decl.kind {
                ImplKind::Inherent(ty) | ImplKind::Protocol { for_type: ty, .. } => ty,
            };
            let name = verum_ast::pretty::format_type(receiver);
            let base = name.as_str().split('<').next().unwrap();
            let Some((_, selected)) = methods.iter().find(|(owner, _)| *owner == base) else {
                return false;
            };
            decl.items.retain(|member| match &member.kind {
                ImplItemKind::Function(f) => selected.contains(&f.name.as_str()),
                ImplItemKind::Type { .. } => true,
                _ => false,
            });
            !decl.items.is_empty()
        }
        _ => false,
    });
    module
}

#[test]
fn public_map_cursors_report_remaining_entries_on_source_and_wire() {
    let caller = Parser::new(
        r#"
module cursor_lengths;
mount core.collections.map.Map;
mount core.encoding.json.JsonValue;

fn remaining() -> Int {
    let mut values: Map<Text, JsonValue> = { "first": JsonValue.JsonInt(31) };
    let mut keys = values.keys();
    let mut items = values.values();
    assert_eq(keys.len(), 1);
    assert_eq(items.len(), 1);
    let mut direct = values.iter();
    match direct.next() {
        Maybe.Some((key, JsonValue.JsonInt(n))) => { assert_eq(*key, "first"); assert_eq(*n, 31); },
        _ => panic("expected pair on the direct cursor"),
    }
    assert_eq(direct.len(), 0);
    match keys.next() {
        Maybe.Some(key) => assert_eq(*key, "first"),
        _ => panic("expected first key"),
    }
    match items.next() {
        Maybe.Some(JsonValue.JsonInt(n)) => assert_eq(*n, 31),
        _ => panic("expected JSON integer"),
    }
    assert_eq(keys.len(), 0);
    assert_eq(items.len(), 0);
    assert(keys.next() is Maybe.None);
    assert(items.next() is Maybe.None);
    values.clear();
    assert_eq(values.keys().len(), 0);
    assert_eq(values.values().len(), 0);
    19
}

fn copies() -> Int {
    let values: Map<Int, Int> = { 1: 11, 17: 19 };
    let mut keys = values.keys();
    let mut copied = keys;
    let mut direct = values.iter();
    assert(direct.next() is Maybe.Some(_));
    let mut seen: Int = 0;
    for (key, value) in direct { seen = seen + 1; assert(key == 1 || key == 17); assert(value == 11 || value == 19); }
    assert_eq(seen, 1);
    assert_eq(keys.len(), 2);
    assert(keys.next() is Maybe.Some(_));
    assert_eq(copied.len(), 2);
    assert_eq(keys.len(), 1);
    assert(copied.next() is Maybe.Some(_));
    assert_eq(copied.len(), 1);
    29
}

fn wrong_size() -> Int {
    let values: Map<Text, JsonValue> = { "first": JsonValue.JsonInt(31) };
    assert_eq(values.keys().len(), 0, "one occupied key");
    0
}
"#,
    )
    .parse_module()
    .expect("public caller grammar");
    let mut codegen = VbcCodegen::new();
    let mut source = codegen
        .compile_mounted_program(
            &caller,
            concat!(env!("CARGO_MANIFEST_DIR"), "/tests/cursor_lengths.vr"),
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../core"),
            |units, target| {
                checked_stdlib::check_pure_declarations_for_target(units, target);
                Ok(())
            },
            |codegen, declarations, sources| {
                let map = &sources[&mounted_file(&declarations, "Map")].1;
                let list = &sources[&mounted_file(&declarations, "ListIter")].1;
                // core.base.panic snapshots Maybe<Shared<PanicHandler>> on
                // assertion failure, including when the handler is None.
                // Retaining a handle requires the real Clone implementation.
                let memory = &sources[&mounted_file(&declarations, "Shared")].1;
                drop(declarations);
                codegen.compile_unit_items(&[map, list, memory], ItemFailurePolicy::Strict)?;
                Ok(())
            },
        )
        .expect("real Map and JsonValue declarations and public caller");
    source.resolve_protocol_dispatch();
    let encoded = verum_vbc::serialize::serialize_module(&source).expect("bytecode writer");
    let wire = verum_vbc::deserialize::deserialize_module(&encoded).expect("bytecode reader");
    for module in [source, wire] {
        let image = Arc::new(module);
        for body in [
            "Map.keys",
            "Map.values",
            "Map.iter",
            "Map.occupied_pair_at",
            "MapIter.next",
            "MapKeys.len",
            "MapKeys.next",
            "MapValues.len",
            "MapValues.next",
        ] {
            let id = image
                .find_function_by_name(&format!("core.collections.map.{body}"))
                .expect(body);
            let f = image.get_function(id).unwrap();
            assert!(f.has_source_body && f.bytecode_length > 1, "{body}");
        }
        let run = |name: &str| {
            let entry = image
                .find_function_by_name(&format!("cursor_lengths.{name}"))
                .expect(name);
            let mut vm = Interpreter::new(image.clone());
            vm.run_global_ctors().unwrap();
            vm.execute_function(entry)
        };
        assert_eq!(
            run("remaining").expect("key and value cursor").try_as_i64(),
            Some(19)
        );
        assert_eq!(run("copies").expect("copied cursor").try_as_i64(), Some(29));
        let negative = run("wrong_size");
        assert!(
            matches!(negative, Err(verum_vbc::interpreter::InterpreterError::Panic { ref message })
                if message == "one occupied key"),
            "{negative:?}"
        );
        let mut malformed = (*image).clone();
        let maker = malformed
            .find_function_by_name("core.collections.map.Map.iter")
            .unwrap();
        malformed.get_function_mut(maker).unwrap().return_type =
            verum_vbc::types::TypeRef::Concrete(verum_vbc::types::TypeId::BOOL);
        let entry = malformed
            .find_function_by_name("cursor_lengths.remaining")
            .unwrap();
        let mut vm = Interpreter::new(Arc::new(malformed));
        vm.run_global_ctors().unwrap();
        let error = vm.execute_function(entry).unwrap_err();
        assert!(
            matches!(error, verum_vbc::interpreter::InterpreterError::InvalidOperand { ref message }
            if message.contains("compatible source cursor layout")),
            "{error}"
        );
    }
}

fn map_images(callers: &[&str], with_index: bool) -> [VbcModule; 2] {
    map_images_with_sites(callers, with_index, |_, _| {})
}

fn map_images_with_sites(
    callers: &[&str],
    with_index: bool,
    setup: impl FnOnce(&mut VbcCodegen, &verum_ast::Module),
) -> [VbcModule; 2] {
    let mut units: List<_> = include_str!("fixtures/map_mutable_cursor.symbols")
        .lines()
        .enumerate()
        .map(|(i, line)| {
            let (path, symbols) = line.split_once(' ').unwrap_or((line, ""));
            let extra = match (path, with_index) {
                ("base/protocols.vr", true) => " Index IndexMut",
                ("collections/map.vr", true) => " Index@Map<K,V>.index Map<K,V>.occupied_pair_at Map<K,V>.get_ref_by_owned_key",
                _ => "",
            };
            selected_stdlib::source_unit(path, &format!("{symbols}{extra}"), i)
        })
        .collect();
    let parser = verum_fast_parser::FastParser::new();
    for source in callers {
        units.push(parser.parse_module_str(source, verum_ast::FileId::new(units.len() as u32 + 1)).unwrap());
    }
    checked_stdlib::check_pure_declarations(&mut units);
    let units: List<_> = units.iter().collect();
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    setup(&mut codegen, units.last().unwrap());
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    let mut module = codegen.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    [module, wire]
}

#[test]
fn mutable_cursors_borrow_distinct_keys_and_values_in_both_images() {
    let public = format!(
        "module public_map_storage;\n{}",
        include_str!("../../../vcs/specs/L2-standard/collections/map_empty_storage.vr")
    );
    for image in map_images(&[public.as_str(), include_str!("fixtures/map_mutable_cursor.vr")], false) {
        let source = image.find_function_by_name("public_map_storage.write_first_entry").unwrap();
        let values = image.find_function_by_name("public_map_storage.update_entries").unwrap();
        let literal = image.find_function_by_name("mutable_map_cursor.main").unwrap();
        let stale = image.find_function_by_name("mutable_map_cursor.overlapping_value_borrows").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(source).unwrap().try_as_i64(), Some(40));
        assert_eq!(vm.execute_function(values).unwrap().try_as_i64(), Some(1));
        assert_eq!(vm.execute_function(literal).unwrap().try_as_i64(), Some(73));
        let error = vm.execute_function(stale).unwrap_err();
        assert!(
            matches!(error, verum_vbc::interpreter::InterpreterError::CbgrViolation {
                kind: verum_vbc::interpreter::CbgrViolationKind::UseAfterFree, ..
            }),
            "{error}"
        );
    }
}

#[test]
fn checked_literal_uses_the_same_storage_and_index_as_the_declared_factory() {
    use verum_ast::{ItemKind, StmtKind, decl::FunctionBody};
    use verum_common::Map;

    let source = r#"
        module mutable_map_values;
        mount core.collections.map.Map;
        fn project_literal() -> Int {
            let first: core.collections.map.Map<Int, Int> = { 73: 123, 0: 17, 73: 91 };
            let second = { -1: 9, 0: 41 };
            first[73] + second[-1]
        }
    "#;
    let images = map_images_with_sites(&[source], true, |cg, unit| {
        let ItemKind::Function(function) = &unit.items.last().unwrap().kind else { panic!() };
        let Some(FunctionBody::Block(body)) = &function.body else { panic!() };
        let StmtKind::Let { ty: Some(application), .. } = &body.stmts[0].kind else { panic!() };
        let mut sites = Map::new();
        for stmt in body.stmts.iter().take(2) {
            let StmtKind::Let { value: Some(init), .. } = &stmt.kind else { panic!() };
            let mut witness = application.clone();
            witness.span = init.span;
            sites.insert(init.span, witness);
        }
        cg.set_checked_map_literals(sites);
    });
    for image in images {
        let entry = image.find_function_by_name("mutable_map_values.project_literal").unwrap();
        let function = image.get_function(entry).unwrap();
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let ops = decode_instructions(&image.bytecode[start..end]).unwrap();
        assert!(!ops.iter().any(|op| matches!(op,
            Instruction::NewMap { .. } | Instruction::MapGet { .. } | Instruction::GetE { .. }
        )));
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(100));
    }
}

#[test]
fn checked_literal_and_factory_copy_reads_but_borrow_index_projections() {
    use verum_ast::{ItemKind, StmtKind, decl::FunctionBody};
    use verum_vbc::{Value, interpreter::InterpreterError, types::TypeRef};

    let source = r#"
        module mutable_map_values;
        mount core.collections.map.Map;
        type Cell is { padding: Int, value: Int };

        fn borrowed_read(values: &Map<Int, Cell>) -> Int {
            let slot: &Cell = &values[17];
            slot.value
        }

        fn compare_reads(values: &mut Map<Int, Cell>, missing: Bool) -> Int {
            assert(values.get(33) is Maybe.None);
            if missing { return values[33].value; }
            let projected: Cell = values[17];
            let observed = values.get(17);
            match values.get_mut(&17) {
                Maybe.Some(cell) => cell.value = 31,
                Maybe.None => panic("present key lost"),
            }
            assert_eq(projected.padding, 61);
            assert_eq(projected.value, 7);
            match observed {
                Maybe.Some(cell) => {
                    assert_eq(cell.padding, projected.padding);
                    assert_eq(cell.value, projected.value);
                },
                Maybe.None => panic("owned read lost"),
            }
            assert_eq(values[1].value, 11);
            assert_eq(borrowed_read(values), 31);
            match values.get(17) {
                Maybe.Some(cell) => cell.padding * 100 + cell.value,
                Maybe.None => panic("updated key lost"),
            }
        }

        fn from_factory(missing: Bool) -> Int {
            let mut values: Map<Int, Cell> = Map.new();
            values.insert(1, Cell { padding: 9, value: 11 });
            values.insert(17, Cell { padding: 61, value: 7 });
            compare_reads(&mut values, missing)
        }

        fn from_literal(missing: Bool) -> Int {
            let mut values: core.collections.map.Map<Int, Cell> = {
                1: Cell { padding: 9, value: 11 },
                17: Cell { padding: 61, value: 7 },
            };
            compare_reads(&mut values, missing)
        }
    "#;
    let images = map_images_with_sites(&[source], true, |cg, unit| {
        let ItemKind::Function(function) = &unit.items.last().unwrap().kind else { panic!() };
        let Some(FunctionBody::Block(body)) = &function.body else { panic!() };
        let StmtKind::Let { ty: Some(application), value: Some(init), .. } = &body.stmts[0].kind
            else { panic!() };
        let mut witness = application.clone();
        witness.span = init.span;
        let mut sites = verum_common::Map::new();
        sites.insert(init.span, witness);
        cg.set_checked_map_literals(sites);
    });
    for image in images {
        let image = Arc::new(image);
        let function = |name: &str| image.find_function_by_name(&format!("mutable_map_values.{name}")).unwrap();
        for name in ["compare_reads", "borrowed_read", "from_factory", "from_literal"] {
            let body = image.get_function(function(name)).unwrap();
            let start = body.bytecode_offset as usize;
            let code = decode_instructions(&image.bytecode[start..start + body.bytecode_length as usize]).unwrap();
            assert!(!code.iter().any(|op| matches!(op,
                Instruction::NewMap { .. } | Instruction::MapGet { .. } | Instruction::GetE { .. }
            )), "{name}: {code:?}");
            if matches!(name, "compare_reads" | "borrowed_read") {
                let copied_cell = code.iter().any(|op| matches!(op,
                    Instruction::CloneTyped { type_ref: TypeRef::Concrete(id), .. }
                        if image.get_type(*id).and_then(|ty| image.get_string(ty.name))
                            .is_some_and(|n| n.rsplit('.').next() == Some("Cell"))
                ));
                assert_eq!(copied_cell, name == "compare_reads", "{name}: {code:?}");
            }
        }
        for name in ["from_factory", "from_literal"] {
            for missing in [false, true] {
                let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
                vm.run_global_ctors().unwrap();
                let result = vm.execute_function_with_args(function(name), &[Value::from_bool(missing)]);
                if missing {
                    assert!(matches!(result,
                        Err(InterpreterError::Panic { ref message } | InterpreterError::LocatedPanic { ref message, .. })
                            if message.contains("Key not found in Map")
                    ), "{name}: {result:?}");
                } else {
                    assert_eq!(result.unwrap().try_as_i64(), Some(6131), "{name}");
                }
            }
        }
    }
}

#[test]
fn checked_literal_without_evidence_does_not_drop_to_raw_storage() {
    let source = "module receiver; fn read() -> Int { let scores = { 73: 123 }; 7 }";
    let unit = verum_fast_parser::FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .unwrap();
    let units = List::from_iter([&unit]);
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    codegen.set_checked_map_literals(verum_common::Map::new());
    let error = codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).err().unwrap();
    assert!(format!("{error:?}").contains("map literal requires a checked application"));
}
