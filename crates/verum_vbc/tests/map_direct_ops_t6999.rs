//! End-to-end and negative-control verification for VBC 2.167 direct Map
//! intrinsics (T6999):
//! - `MemSubOpcode::MapProbeKey` (`0x3D`, `@intrinsic("map_storage_probe_key")`)
//! - `MemSubOpcode::MapReadValue` (`0x3E`, `@intrinsic("map_storage_read_value")`)
//! - `MemSubOpcode::MapReplaceValue` (`0x3F`, `@intrinsic("map_storage_replace_value")`)
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::bytecode::encode_instruction;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::encoding::encode_reg;
use verum_vbc::format::MAP_DIRECT_OPS_VERSION;
use verum_vbc::instruction::{Instruction as I, MemSubOpcode, Reg};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::TypeId;
use verum_vbc::validate::validate_module;

fn compile(owner: &str, source: &str) -> Result<VbcModule, String> {
    let ast = Parser::new(source)
        .parse_module()
        .map_err(|e| format!("{e:?}"))?;
    VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&ast)
        .map_err(|e| format!("{e:?}"))
}

fn find_fn(module: &VbcModule, suffix: &str) -> FunctionId {
    module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n == suffix || n.ends_with(&format!(".{suffix}")))
        })
        .unwrap_or_else(|| panic!("function {suffix} not found"))
        .id
}

#[test]
fn map_direct_ops_handle_text_int_bool_custom_eq_record_copy_and_replace() {
    let source = r#"
module core.collections.map;

const EMPTY: Int = 0;
const TOMBSTONE: Int = -1;

type Slot<K, V> is {
    key: K,
    value: V,
    hash: Int,
    psl: Int,
};

public type Map<K, V> is {
    len: Int,
    cap: Int,
    entries: *mut Slot<K, V>,
    tombstones: Int,
};

type CustomKey is {
    id: Int,
    tag: Int,
};

type BoxedPair is {
    left: Int,
    right: Int,
};

implement<K, V> Map<K, V> {
    fn init_bucket(&mut self, idx: Int, slot: Slot<K, V>) {
        unsafe { @intrinsic("map_storage_init", self, idx, slot); }
    }

    fn take_bucket(&mut self, idx: Int, next_hash: Int) -> Slot<K, V> {
        unsafe { @intrinsic("map_storage_take", self, idx, next_hash) }
    }

    fn clear_bucket(&mut self, idx: Int, next_hash: Int) {
        unsafe { @intrinsic("map_storage_clear_control", self, idx, next_hash); }
    }

    fn probe_key(&self, start_probed: Int, hash: Int, key: &K) -> Int {
        @intrinsic("map_storage_probe_key", self, start_probed, hash, key)
    }

    fn read_val(&self, idx: Int) -> V {
        unsafe { @intrinsic("map_storage_read_value", self, idx) }
    }

    fn replace_val(&mut self, idx: Int, value: V) -> V {
        unsafe { @intrinsic("map_storage_replace_value", self, idx, value) }
    }
}

public fn exercise_text_collisions_and_wraparound() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 128, 8) };
    let mut m: Map<Text, Int> = Map {
        len: 3,
        cap: 4,
        entries: raw as *mut Slot<Text, Int>,
        tombstones: 1,
    };
    m.clear_bucket(0, EMPTY);
    m.clear_bucket(1, EMPTY);
    m.clear_bucket(2, EMPTY);
    m.clear_bucket(3, EMPTY);

    // Bucket 3 = tombstone, bucket 0 (wraparound!) = colliding key1, bucket 1 = target key2.
    let h = 103; // 103 & 3 == 3
    m.clear_bucket(3, TOMBSTONE);
    m.init_bucket(0, Slot { key: "long_colliding_alpha_012345", value: 11, hash: h, psl: 1 });
    m.init_bucket(1, Slot { key: "long_target_beta_9876543210", value: 42, hash: h, psl: 2 });

    let k1 = "long_colliding_alpha_012345";
    let k2 = "long_target_beta_9876543210";
    let km = "long_missing_gamma_00000000";
    let idx1 = m.probe_key(0, h, &k1);
    let idx2 = m.probe_key(0, h, &k2);
    let miss = m.probe_key(0, h, &km);

    let v1 = m.read_val(idx1);
    let v2 = m.read_val(idx2);
    let old2 = m.replace_val(idx2, 99);
    let new2 = m.read_val(idx2);

    let _s0 = m.take_bucket(0, EMPTY);
    let _s1 = m.take_bucket(1, EMPTY);
    unsafe { @intrinsic("cbgr_deallocate", raw); }

    // Expect: idx1=0, idx2=1, miss=-1, v1=11, v2=42, old2=42, new2=99
    if idx1 == 0 && idx2 == 1 && miss == -1 && v1 == 11 && v2 == 42 && old2 == 42 && new2 == 99 {
        1
    } else {
        0
    }
}

public fn exercise_int_and_bool_keys() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 64, 8) };
    let mut mi: Map<Int, Int> = Map {
        len: 1,
        cap: 2,
        entries: raw as *mut Slot<Int, Int>,
        tombstones: 0,
    };
    mi.clear_bucket(0, EMPTY);
    mi.clear_bucket(1, EMPTY);
    mi.init_bucket(1, Slot { key: 777, value: 55, hash: 19, psl: 0 });
    let k_hit = 777;
    let k_miss = 778;
    let i_hit = mi.probe_key(0, 19, &k_hit);
    let i_miss = mi.probe_key(0, 19, &k_miss);
    let v = mi.read_val(i_hit);
    let _ = mi.take_bucket(1, EMPTY);
    unsafe { @intrinsic("cbgr_deallocate", raw); }

    let raw_b = unsafe { @intrinsic("cbgr_allocate", 64, 8) };
    let mut mb: Map<Bool, Int> = Map {
        len: 1,
        cap: 2,
        entries: raw_b as *mut Slot<Bool, Int>,
        tombstones: 0,
    };
    mb.clear_bucket(0, EMPTY);
    mb.clear_bucket(1, EMPTY);
    mb.init_bucket(0, Slot { key: true, value: 88, hash: 20, psl: 0 });
    let bt = true;
    let bf = false;
    let b_hit = mb.probe_key(0, 20, &bt);
    let b_miss = mb.probe_key(0, 20, &bf);
    let bv = mb.read_val(b_hit);
    let _ = mb.take_bucket(0, EMPTY);
    unsafe { @intrinsic("cbgr_deallocate", raw_b); }

    if i_hit == 1 && i_miss == -1 && v == 55 && b_hit == 0 && b_miss == -1 && bv == 88 {
        1
    } else {
        0
    }
}

public fn exercise_custom_key_falls_back_with_encoded_probe_distance() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 128, 8) };
    let mut m: Map<CustomKey, Int> = Map {
        len: 1,
        cap: 4,
        entries: raw as *mut Slot<CustomKey, Int>,
        tombstones: 1,
    };
    m.clear_bucket(0, EMPTY);
    m.clear_bucket(1, EMPTY);
    m.clear_bucket(2, EMPTY);
    m.clear_bucket(3, EMPTY);
    // hash = 5 -> start = 1; bucket 1 = tombstone, bucket 2 = occupied (probed = 1).
    m.clear_bucket(1, TOMBSTONE);
    m.init_bucket(2, Slot { key: CustomKey { id: 7, tag: 1 }, value: 33, hash: 5, psl: 1 });
    let query = CustomKey { id: 7, tag: 999 };
    // Must NEVER compare user struct directly; must return -(probed + 2) = -(1 + 2) = -3.
    let res = m.probe_key(0, 5, &query);
    let _ = m.take_bucket(2, EMPTY);
    unsafe { @intrinsic("cbgr_deallocate", raw); }
    res
}

public fn exercise_read_value_clones_record_without_aliasing() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 64, 8) };
    let mut m: Map<Int, BoxedPair> = Map {
        len: 1,
        cap: 2,
        entries: raw as *mut Slot<Int, BoxedPair>,
        tombstones: 0,
    };
    m.clear_bucket(0, EMPTY);
    m.clear_bucket(1, EMPTY);
    m.init_bucket(0, Slot { key: 1, value: BoxedPair { left: 10, right: 20 }, hash: 4, psl: 0 });
    let mut copy = m.read_val(0);
    copy.left = 999;
    let stored = m.read_val(0);
    let _ = m.take_bucket(0, EMPTY);
    unsafe { @intrinsic("cbgr_deallocate", raw); }
    // `copy` mutation must not alias `stored`.
    copy.left * 1000 + stored.left * 10 + (stored.right / 10)
}
"#;
    let compiled = compile("core.collections.map", source).expect("compile Map direct ops");
    let wire = verum_vbc::serialize::serialize_module(&compiled).expect("serialize");
    let module = Arc::new(
        verum_vbc::deserialize::deserialize_module_validated(&wire).expect("validate wire"),
    );
    let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();

    let text_fn = find_fn(&module, "exercise_text_collisions_and_wraparound");
    // First call materializes the 3 module-literal heap strings into `literal_cache`.
    assert_eq!(vm.execute_function(text_fn).unwrap().try_as_i64(), Some(1));
    let before_objs = vm.state.heap.object_count();
    for _ in 0..16 {
        assert_eq!(vm.execute_function(text_fn).unwrap().try_as_i64(), Some(1));
    }
    assert_eq!(
        vm.state.heap.object_count(),
        before_objs,
        "repeated MapProbeKey/MapReadValue/MapReplaceValue calls must not leak"
    );

    let int_bool_fn = find_fn(&module, "exercise_int_and_bool_keys");
    assert_eq!(vm.execute_function(int_bool_fn).unwrap().try_as_i64(), Some(1));

    let custom_fn = find_fn(&module, "exercise_custom_key_falls_back_with_encoded_probe_distance");
    assert_eq!(
        vm.execute_function(custom_fn).unwrap().try_as_i64(),
        Some(-3),
        "custom user Eq key must return -(probed + 2) instead of bypassing Eq"
    );

    let copy_fn = find_fn(&module, "exercise_read_value_clones_record_without_aliasing");
    assert_eq!(
        vm.execute_function(copy_fn).unwrap().try_as_i64(),
        Some(999 * 1000 + 10 * 10 + 2)
    );
}

#[test]
fn map_direct_ops_negative_controls_reject_pre_2_167_bad_layout_oob_and_safe_context() {
    // 1. Safe-context and non-canonical Map rejections at codegen.
    let safe_read = r#"
module core.collections.map;
type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
public type Map<K, V> is { entries: *mut Slot<K, V>, len: Int, cap: Int };
implement<K, V> Map<K, V> {
    fn bad(&self, idx: Int) -> V { @intrinsic("map_storage_read_value", self, idx) }
}
"#;
    assert!(compile("core.collections.map", safe_read).is_err());

    let foreign_probe = r#"
module example.fake;
type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
public type Map<K, V> is { entries: *mut Slot<K, V>, len: Int, cap: Int };
implement<K, V> Map<K, V> {
    fn bad(&self, k: &K) -> Int { @intrinsic("map_storage_probe_key", self, 0, 1, k) }
}
"#;
    assert!(compile("example.fake", foreign_probe).is_err());

    // 2. Pre-2.167 version rejection in validator and interpreter.
    let build_module = |minor: u16, sub_op: MemSubOpcode, operands: Vec<u8>| {
        let mut m = VbcModule::new("neg".into());
        m.header.version_minor = minor;
        let mut f = FunctionDescriptor::new(m.intern_string("main"));
        f.id = FunctionId(0);
        f.register_count = 8;
        encode_instruction(&I::LoadI { dst: Reg(1), value: 0 }, &mut m.bytecode);
        encode_instruction(&I::LoadI { dst: Reg(2), value: 4 }, &mut m.bytecode);
        encode_instruction(&I::LoadI { dst: Reg(3), value: 0 }, &mut m.bytecode);
        encode_instruction(&I::LoadI { dst: Reg(4), value: 7 }, &mut m.bytecode);
        encode_instruction(&I::LoadI { dst: Reg(5), value: 1 }, &mut m.bytecode);
        encode_instruction(
            &I::MemExtended {
                sub_op: sub_op.to_byte(),
                operands,
            },
            &mut m.bytecode,
        );
        encode_instruction(&I::Ret { value: Reg(0) }, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32;
        m.functions.push(f);
        m.header.function_table_count = 1;
        m.header.bytecode_size = m.bytecode.len() as u32;
        m
    };

    let encoded_int_ty: &[u8] = &[0x00, TypeId::INT.0 as u8];

    let mut valid_probe_key = Vec::new();
    for r in [Reg(0), Reg(1), Reg(2), Reg(3), Reg(4), Reg(5)] {
        encode_reg(r, &mut valid_probe_key);
    }
    valid_probe_key.extend_from_slice(&[32, 16, 0]);
    valid_probe_key.extend_from_slice(encoded_int_ty);

    let mut valid_read = Vec::new();
    for r in [Reg(0), Reg(1), Reg(2), Reg(3)] {
        encode_reg(r, &mut valid_read);
    }
    valid_read.extend_from_slice(&[32, 8]);

    let mut valid_replace = Vec::new();
    for r in [Reg(0), Reg(1), Reg(2), Reg(3), Reg(4)] {
        encode_reg(r, &mut valid_replace);
    }
    valid_replace.extend_from_slice(&[32, 8]);

    for (sub_op, ops) in [
        (MemSubOpcode::MapProbeKey, valid_probe_key.clone()),
        (MemSubOpcode::MapReadValue, valid_read.clone()),
        (MemSubOpcode::MapReplaceValue, valid_replace.clone()),
    ] {
        let old = build_module(MAP_DIRECT_OPS_VERSION - 1, sub_op, ops.clone());
        let old_err = format!("{:?}", validate_module(&old).expect_err("must reject pre-2.167"));
        assert!(
            old_err.contains("167"),
            "expected VBC 2.167 version error for {sub_op:?}, got {old_err}"
        );
        let mut vm = Interpreter::new(Arc::new(old));
        assert!(vm.execute_function(FunctionId(0)).is_err(), "{sub_op:?} must fail at runtime on VBC 2.166");

        let cur = build_module(MAP_DIRECT_OPS_VERSION, sub_op, ops);
        validate_module(&cur).unwrap_or_else(|e| panic!("{sub_op:?} must pass validation on VBC 2.167: {e:?}"));
    }

    // 3. Malformed layout (hash_offset == key_offset) rejected by validator.
    let mut bad_layout = Vec::new();
    for r in [Reg(0), Reg(1), Reg(2), Reg(3), Reg(4), Reg(5)] {
        encode_reg(r, &mut bad_layout);
    }
    bad_layout.extend_from_slice(&[32, 16, 16]);
    bad_layout.extend_from_slice(encoded_int_ty);
    assert!(
        validate_module(&build_module(MAP_DIRECT_OPS_VERSION, MemSubOpcode::MapProbeKey, bad_layout))
            .is_err()
    );

    // 4. Out-of-bounds index panics cleanly on MapReadValue and MapReplaceValue.
    let oob_src = r#"
module core.collections.map;
type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
public type Map<K, V> is { len: Int, cap: Int, entries: *mut Slot<K, V>, tombstones: Int };
implement<K, V> Map<K, V> {
    fn read_oob(&self, idx: Int) -> V { unsafe { @intrinsic("map_storage_read_value", self, idx) } }
    fn replace_oob(&mut self, idx: Int, v: V) -> V { unsafe { @intrinsic("map_storage_replace_value", self, idx, v) } }
}
public fn test_read_oob() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 64, 8) };
    let m: Map<Int, Int> = Map { len: 0, cap: 2, entries: raw as *mut Slot<Int, Int>, tombstones: 0 };
    m.read_oob(2)
}
public fn test_replace_oob() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 64, 8) };
    let mut m: Map<Int, Int> = Map { len: 0, cap: 2, entries: raw as *mut Slot<Int, Int>, tombstones: 0 };
    m.replace_oob(-1, 5)
}
"#;
    let oob_mod = Arc::new(compile("core.collections.map", oob_src).unwrap());
    let mut vm = Interpreter::try_new_validated(oob_mod.clone()).unwrap();
    let e1 = vm.execute_function(find_fn(&oob_mod, "test_read_oob")).unwrap_err();
    assert!(format!("{e1}").contains("outside the allocation"), "got {e1}");
    let e2 = vm.execute_function(find_fn(&oob_mod, "test_replace_oob")).unwrap_err();
    assert!(format!("{e2}").contains("outside the allocation"), "got {e2}");
}

const DIRECT_MAP_SOURCE: &str = r#"
module core.collections.map;

type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
public type Map<K, V> is { len: Int, cap: Int, entries: *mut Slot<K, V>, tombstones: Int };
public type Maybe<T> is None | Some(T);

implement<T> Maybe<T> {
    public fn unwrap_or(self, default: T) -> T {
        match self {
            Maybe.Some(v) => v,
            Maybe.None => default,
        }
    }
    public fn unwrap(self) -> T {
        match self {
            Maybe.Some(v) => v,
            Maybe.None => panic("called unwrap on None"),
        }
    }
}

implement<K, V> Map<K, V> {
    public fn get(&self, key: K) -> Maybe<V> {
        let raw_hash: Int = @intrinsic("text_fxhash", &key) & 9223372036854775807;
        let hash: Int = if raw_hash == 0 { 1 } else { raw_hash };
        let idx: Int = @intrinsic("map_storage_probe_key", self, 0, hash, &key);
        if idx >= 0 {
            Maybe.Some(unsafe { @intrinsic("map_storage_read_value", self, idx) })
        } else {
            Maybe.None
        }
    }

    public fn insert(&mut self, key: K, value: V) -> Maybe<V> {
        let raw_hash: Int = @intrinsic("text_fxhash", &key) & 9223372036854775807;
        let hash: Int = if raw_hash == 0 { 1 } else { raw_hash };
        let idx: Int = @intrinsic("map_storage_probe_key", self, 0, hash, &key);
        if idx >= 0 {
            return Maybe.Some(unsafe { @intrinsic("map_storage_replace_value", self, idx, value) });
        }
        // Vacant insert fallback path (allocates initial cap=16 if empty).
        if self.cap == 0 {
            let raw = unsafe { @intrinsic("cbgr_allocate", 512, 8) };
            self.entries = raw as *mut Slot<K, V>;
            self.cap = 16;
            let mut i = 0;
            while i < 16 {
                unsafe { @intrinsic("map_storage_clear_control", self, i, 0); }
                i = i + 1;
            }
        }
        let mask = self.cap - 1;
        let mut pos = hash & mask;
        let mut steps = 0;
        while steps < self.cap {
            let slot = unsafe { self.entries.offset(pos) };
            if unsafe { (*slot).hash } == 0 {
                unsafe {
                    @intrinsic("map_storage_init", self, pos, Slot {
                        key: key,
                        value: value,
                        hash: hash,
                        psl: steps,
                    });
                }
                self.len = self.len + 1;
                return Maybe.None;
            }
            pos = (pos + 1) & mask;
            steps = steps + 1;
        }
        Maybe.None
    }

    // This standalone module has no stdlib Drop implementation. Consume
    // occupied slots before releasing the table, as Map.drop does.
    fn release_table(&mut self) {
        let mut index = 0;
        while index < self.cap {
            let slot = unsafe { self.entries.offset(index) };
            if unsafe { (*slot).hash } != 0 {
                let _removed: Slot<K, V> = unsafe { @intrinsic("map_storage_take", self, index, 0) };
            }
            index = index + 1;
        }
        unsafe { @intrinsic("cbgr_deallocate", self.entries as *mut Byte); }
        self.entries = 0 as *mut Slot<K, V>;
        self.cap = 0;
        self.len = 0;
    }
}

public fn exercise_direct_map_ops() -> Int {
    let mut m: Map<Text, Int> = Map {
        len: 0,
        cap: 0,
        entries: 0 as *mut Slot<Text, Int>,
        tombstones: 0,
    };
    // Empty map miss with small and heap (>6 byte) keys.
    let miss0 = m.get("a").unwrap_or(11);
    let heap_miss_key: Text = "missing_" + "heap_key";
    let miss1 = m.get(heap_miss_key).unwrap_or(22);

    // Vacant inserts (miss path falls back cleanly to VBC body).
    let _ = m.insert("a", 10);
    let _ = m.insert("long_route_key_one", 100);
    let _ = m.insert("long_route_key_two", 200);

    // Hit lookups + hit replacements in a loop (tests owned heap Text key release & zero leaks).
    let mut i = 0;
    let mut acc = miss0 + miss1;
    while i < 40 {
        let k_small: Text = "a";
        let prev_small = m.get(k_small).unwrap_or(0);
        let old_small = m.insert("a", prev_small + 1).unwrap();
        acc = acc + old_small;

        let k_heap1: Text = "long_route_" + "key_one";
        let prev_h1 = m.get(k_heap1).unwrap_or(0);
        let k_heap2: Text = "long_route_" + "key_one";
        let old_h1 = m.insert(k_heap2, prev_h1 + 2).unwrap();
        acc = acc + old_h1;
        i = i + 1;
    }

    let final_a = m.get("a").unwrap();
    let final_h1 = m.get("long_route_key_one").unwrap();
    let final_h2 = m.get("long_route_key_two").unwrap();
    let final_miss = m.get("absent_long_key").unwrap_or(7);
    m.release_table();
    acc + final_a + final_h1 + final_h2 + final_miss
}

public fn exercise_unwrap_none_panics() -> Int {
    let m: Map<Text, Int> = Map {
        len: 0,
        cap: 0,
        entries: 0 as *mut Slot<Text, Int>,
        tombstones: 0,
    };
    m.get("missing_key_long").unwrap()
}
"#;

// Text.new() adopts a null buffer with length and capacity zero. Construct
// the descriptor directly so this isolated module needs no baked stdlib.
fn check_empty_map_key(stored: &str, query: &str) {
    let src = format!(r#"{DIRECT_MAP_SOURCE}
fn empty_descriptor() -> Text {{
    unsafe {{ @intrinsic("text_adopt_owned", 0 as *mut Byte, 0, 0) }}
}}

implement<K, V> Map<K, V> {{
    fn init_bucket(&mut self, slot: Slot<K, V>) {{
        unsafe {{
            @intrinsic("map_storage_clear_control", self, 0, 0);
            @intrinsic("map_storage_init", self, 0, slot);
        }}
    }}

    fn take_bucket(&mut self) -> Slot<K, V> {{
        unsafe {{ @intrinsic("map_storage_take", self, 0, 0) }}
    }}
}}

public fn exercise_empty_key() -> Int {{
    let raw = unsafe {{ @intrinsic("cbgr_allocate", 32, 8) }};
    let mut m: Map<Text, Int> = Map {{
        len: 1, cap: 1, entries: raw as *mut Slot<Text, Int>, tombstones: 0,
    }};
    m.init_bucket(Slot {{ key: {stored}, value: 17, hash: 1, psl: 0 }});
    let first = m.get({query}).unwrap();
    let old = m.insert({query}, 23).unwrap();
    let last = m.get({query}).unwrap();
    let n = m.len;
    let slot = m.take_bucket();
    unsafe {{ @intrinsic("cbgr_deallocate", raw); }}
    if first == 17 && old == 17 && last == 23 && n == 1 && slot.value == 23 {{ 1 }} else {{ 0 }}
}}
"#);
    let module = Arc::new(compile("core.collections.map", &src).unwrap());
    let f = find_fn(&module, "exercise_empty_key");
    let run = |limit| {
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        vm.state.config.max_instructions = limit;
        assert_eq!(vm.execute_function(f).unwrap().try_as_i64(), Some(1));
        let first = vm.state.global_instruction_count;
        let warm = vm.state.heap.object_count();
        assert_eq!(vm.state.cbgr_allocations.len(), 0);
        assert_eq!(vm.execute_function(f).unwrap().try_as_i64(), Some(1));
        assert_eq!(vm.state.heap.object_count(), warm);
        assert_eq!(vm.state.cbgr_allocations.len(), 0);
        first
    };
    let direct = run(0);
    let ordinary = run(200_000);
    assert!(direct < ordinary, "expected direct Map calls to skip the VBC bodies");
}

#[test]
fn map_empty_descriptor_slot_matches_inline_query() {
    check_empty_map_key("empty_descriptor()", r#""""#);
}

#[test]
fn map_inline_empty_slot_matches_descriptor_query() {
    check_empty_map_key(r#""""#, "empty_descriptor()");
}

#[test]
fn direct_map_get_insert_and_maybe_unwrap_preserve_semantics_and_zero_leaks() {
    let module = Arc::new(compile("core.collections.map", DIRECT_MAP_SOURCE).unwrap());
    let f_ok = find_fn(&module, "exercise_direct_map_ops");
    let f_panic = find_fn(&module, "exercise_unwrap_none_panics");

    // 1. Unmetered direct fast-path vs metered Tier-0 fallback must produce bit-identical results,
    //    with the unmetered run executing drastically fewer VBC instructions.
    let mut vm_fast = Interpreter::try_new_validated(module.clone()).unwrap();
    vm_fast.state.config.max_instructions = 0;
    let fast_res = vm_fast.execute_function(f_ok).unwrap().try_as_i64().unwrap();
    let fast_insns = vm_fast.state.global_instruction_count;
    let fast_res_2 = vm_fast.execute_function(f_ok).unwrap().try_as_i64().unwrap();
    assert_eq!(fast_res, fast_res_2);

    let mut vm_metered = Interpreter::try_new_validated(module.clone()).unwrap();
    vm_metered.state.config.max_instructions = 200_000;
    let metered_res = vm_metered.execute_function(f_ok).unwrap().try_as_i64().unwrap();
    let metered_insns = vm_metered.state.global_instruction_count;
    assert_eq!(fast_res, metered_res, "fast-path and metered Tier-0 must match exactly");
    assert!(
        fast_insns * 2 < metered_insns,
        "direct Map.get/insert fast-path should cut VBC instructions sharply: fast={fast_insns} metered={metered_insns}"
    );

    // Equal successive deltas would also accept a constant leak per call.
    for vm in [&mut vm_fast, &mut vm_metered] {
        let warm = vm.state.heap.object_count();

        assert_eq!(vm.state.cbgr_allocations.len(), 0);
        for _ in 0..4 {
            let value = vm.execute_function(f_ok).unwrap();
            assert_eq!(value.try_as_i64(), Some(fast_res));

            assert_eq!(vm.state.heap.object_count(), warm);
            assert_eq!(vm.state.cbgr_allocations.len(), 0);
        }
    }

    // 3. Direct Maybe.{unwrap_or, unwrap}<Scalar> under canonical module core.base.maybe.
    let maybe_src = r#"
module core.base.maybe;

public type Maybe<T> is None | Some(T);

implement<T> Maybe<T> {
    public fn unwrap_or(self, default: T) -> T {
        match self {
            Maybe.Some(v) => v,
            Maybe.None => default,
        }
    }
    public fn unwrap(self) -> T {
        match self {
            Maybe.Some(v) => v,
            Maybe.None => panic("called unwrap on None"),
        }
    }
}

public fn exercise_maybe_direct() -> Int {
    let mut i = 0;
    let mut acc = 0;
    while i < 60 {
        let a: Maybe<Int> = Maybe.Some(i * 3);
        let b: Maybe<Int> = Maybe.None;
        let c: Maybe<Int> = Maybe.Some(i + 1);
        acc = acc + a.unwrap_or(999) + b.unwrap_or(7) + c.unwrap();
        i = i + 1;
    }
    acc
}

public fn exercise_maybe_unwrap_none_panics() -> Int {
    let x: Maybe<Int> = Maybe.None;
    x.unwrap()
}
"#;
    let maybe_mod = Arc::new(compile("core.base.maybe", maybe_src).unwrap());
    let f_m_ok = find_fn(&maybe_mod, "exercise_maybe_direct");
    let f_m_panic = find_fn(&maybe_mod, "exercise_maybe_unwrap_none_panics");
    let mut vm_m_fast = Interpreter::try_new_validated(maybe_mod.clone()).unwrap();
    vm_m_fast.state.config.max_instructions = 0;
    let m_fast = vm_m_fast.execute_function(f_m_ok).unwrap().try_as_i64().unwrap();
    let m_fast_insns = vm_m_fast.state.global_instruction_count;
    let m_heap_1 = vm_m_fast.state.heap.object_count();
    let m_fast_2 = vm_m_fast.execute_function(f_m_ok).unwrap().try_as_i64().unwrap();
    let m_heap_2 = vm_m_fast.state.heap.object_count();
    assert_eq!(m_fast, m_fast_2);
    assert_eq!(m_heap_1, m_heap_2, "direct Maybe unwrap must free Maybe allocation cleanly");

    let mut vm_m_metered = Interpreter::try_new_validated(maybe_mod.clone()).unwrap();
    vm_m_metered.state.config.max_instructions = 200_000;
    let m_metered = vm_m_metered.execute_function(f_m_ok).unwrap().try_as_i64().unwrap();
    let m_metered_insns = vm_m_metered.state.global_instruction_count;
    assert_eq!(m_fast, m_metered);
    assert!(
        m_fast_insns + 1800 < m_metered_insns,
        "direct Maybe unwrap fast-path should cut >10 VBC instructions per call: fast={m_fast_insns} metered={m_metered_insns}"
    );

    // 4. Negative controls: unwrap() on None must still panic cleanly on both Map and Maybe.
    let err = vm_fast.execute_function(f_panic).unwrap_err();
    assert!(
        format!("{err}").contains("called unwrap on None"),
        "expected unwrap None panic, got: {err}"
    );
    let err_m = vm_m_fast.execute_function(f_m_panic).unwrap_err();
    assert!(
        format!("{err_m}").contains("called unwrap on None"),
        "expected Maybe unwrap None panic, got: {err_m}"
    );
}

// T7027: the method, nominal receiver and witnesses have the same spelling
// as in core. Each VM must still observe the selected source definition.
fn check_selected_maybe_body(
    method: &str,
    variant: &str,
    call: &str,
    expected: Result<i64, &str>,
) {
    use verum_vbc::interpreter::InterpreterError;

    let src = format!(
        r#"
module core.base.maybe;

public type Maybe<T> is None | Some(T);
implement<T> Maybe<T> {{
    {method}
}}
public fn select() -> Int {{
    let a: Maybe<Int> = Maybe.{variant};
    a.{call}
}}
"#
    );
    let module = Arc::new(compile("core.base.maybe", &src).unwrap());
    let f = find_fn(&module, "select");
    for limit in [200_000, 0] {
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        vm.state.config.max_instructions = limit;
        let actual = match vm.execute_function(f) {
            Ok(v) => Ok(v.try_as_i64().expect("select returns Int")),
            Err(
                InterpreterError::Panic { message }
                | InterpreterError::LocatedPanic { message, .. },
            ) => Err(message),
            Err(err) => panic!("unexpected error at limit {limit} for {call}: {err}"),
        };
        assert_eq!(
            actual.as_ref().copied().map_err(|message| message.as_str()),
            expected,
            "limit {limit}, Maybe.{variant}.{call} with {method}"
        );
    }
}

#[test]
fn selected_maybe_body_is_observable() {
    let standard = r#"
    public fn unwrap_or(self, default: T) -> T {
        match self {
            Maybe.Some(v) => v,
            Maybe.None => default,
        }
    }"#;
    let alternate = standard.replace("Maybe.Some(v) => v", "Maybe.Some(v) => default");
    check_selected_maybe_body(standard, "Some(7)", "unwrap_or(91)", Ok(7));
    check_selected_maybe_body(&alternate, "Some(7)", "unwrap_or(91)", Ok(91));
}

#[test]
fn selected_maybe_unwrap_can_return_a_different_integer() {
    check_selected_maybe_body(
        r#"public fn unwrap(self) -> Int {
            match self {
                Maybe.Some(v) => 43,
                Maybe.None => panic("missing"),
            }
        }"#,
        "Some(7)",
        "unwrap()",
        Ok(43),
    );
}

#[test]
fn selected_maybe_reordered_arms_preserve_the_none_action() {
    let reordered = r#"public fn unwrap_or(self, default: T) -> T {
        match self {
            Maybe.None => panic("selected None"),
            Maybe.Some(v) => v,
        }
    }"#;
    check_selected_maybe_body(reordered, "Some(7)", "unwrap_or(91)", Ok(7));
    check_selected_maybe_body(reordered, "None", "unwrap_or(91)", Err("selected None"));
}

#[test]
fn selected_maybe_unwrap_preserves_action_before_payload_return() {
    check_selected_maybe_body(
        r#"public fn unwrap(self) -> T {
            match self {
                Maybe.Some(v) => { panic("before payload"); v },
                Maybe.None => panic("missing"),
            }
        }"#,
        "Some(7)",
        "unwrap()",
        Err("before payload"),
    );
}
