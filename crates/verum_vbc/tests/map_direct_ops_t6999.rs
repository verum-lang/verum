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

// T7027. Keep the receiver, declarations and Text/Int witnesses unchanged.
// Even an occupied slot must observe the selected get body in both modes.
#[test]
fn selected_map_get_body_is_observable_on_an_occupied_slot() {
    use verum_vbc::jit::JitPolicy;

    let source = [
        DIRECT_MAP_SOURCE,
        r#"
public fn observe_selected_get() -> Int {
    let mut table: Map<Text, Int> = Map {
        len: 0, cap: 0, entries: 0 as *mut Slot<Text, Int>, tombstones: 0
    };
    let _ = table.insert("hit", 17);
    let answer: Maybe<Int> = table.get("hit");
    table.release_table();
    match answer {
        Maybe.Some(v) => v,
        Maybe.None => 91,
    }
}
"#,
    ]
    .concat();
    let always_none = source.replacen(
        r#"Maybe.Some(unsafe { @intrinsic("map_storage_read_value", self, idx) })"#,
        "Maybe.None",
        1,
    );
    assert_ne!(always_none, source);
    let ignored = source.replacen(
        r#"Maybe.Some(unsafe { @intrinsic("map_storage_read_value", self, idx) })"#,
        r#"let unused_word: V = unsafe { @intrinsic("map_storage_read_value", self, idx) }; Maybe.None"#,
        1,
    );
    for (body, input, expected) in [
        ("slot", &source, 17),
        ("always None", &always_none, 91),
        ("unused read", &ignored, 91),
    ] {
        let module = Arc::new(compile("core.collections.map", input).unwrap());
        let entry = find_fn(&module, "observe_selected_get");
        let run = |limit| {
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            vm.state.config.jit_policy = JitPolicy::Disabled;
            vm.state.config.max_instructions = limit;
            vm.state.config.timeout_ms = 0;
            vm.execute_function(entry).unwrap().try_as_i64().unwrap()
        };
        let limited = run(200_000);
        let unlimited = run(0);
        assert_eq!(
            (limited, unlimited),
            (expected, expected),
            "Map.get<Text, Int> {body}, max_instructions=200000 returned {limited}, max_instructions=0 returned {unlimited}, expected {expected}"
        );
    }
}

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

#[test]
fn routes_main_osr_executes_natively_with_direct_map_maybe_and_tagged_call() {
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::aarch64::emit_aarch64;
    use verum_vbc::jit::verify::{
        CalleeResolution, VerifiedNativeCall, verify_osr_loop_regions_with_callees,
        verify_scalar_region_with_callees,
    };
    use verum_vbc::jit::x86_64::emit_region_for_abi;
    use verum_vbc::jit::{JitPolicy, X86CallingConv, host_supports_native_jit};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::typed_facts::TypedExecutionFacts;

    // Mirror `routes.main` end-to-end through real `VbcCodegen` + `copy_elision`:
    //   - `route(filename: Text) -> Text` (whole-function native JIT callee)
    //   - `routes_count(rows: List<Text>) -> Int`:
    //     loops `i < rows.len()`, calls `route(line)`, takes `&group` (`Ref -> ChkRef -> Deref`),
    //     calls `counts.get(group).unwrap_or(0)`, cold branch on `prev == 0`,
    //     calls `counts.insert(group, prev + 1)` (`RefLocal + SetCallWitness + CallM` + `DropTyped(Maybe<Int>)`).
    // Also check negative control: `Maybe.unwrap(None)` inside the native OSR loop must panic identically to Tier-0.
    let src = format!(
        r#"{DIRECT_MAP_SOURCE}

fn route(filename: Text) -> Text {{
    let parts = filename.split("/");
    let n = parts.len();
    if n >= 3 && parts[0] == "crates" {{
        return f"rust/{{parts[1]}}";
    }}
    if n >= 2 && parts[0] == "docs" {{
        return f"docs/{{parts[1]}}";
    }}
    "other"
}}

public fn exercise_routes_main_osr(rows: List<Text>) -> Int {{
    let mut counts: Map<Text, Int> = Map {{
        len: 0,
        cap: 0,
        entries: 0 as *mut Slot<Text, Int>,
        tombstones: 0,
    }};
    let mut distinct = 0;
    let mut total = 0;
    let mut i = 0;
    while i < rows.len() {{
        let line: Text = rows[i];
        if line.len() > 0 {{
            let group: Text = route(line);
            let prev = counts.get(*(&group)).unwrap_or(0);
            if prev == 0 {{
                distinct = distinct + 1;
            }}
            let _ = counts.insert(group, prev + 1);
            total = total + prev + 1;
        }}
        i = i + 1;
    }}
    let check_rust = counts.get("rust/verum_vbc").unwrap();
    let check_docs = counts.get("docs/architecture").unwrap();
    let check_other = counts.get("other").unwrap();
    counts.release_table();
    distinct * 100000 + total * 10 + check_rust + check_docs + check_other
}}

public fn exercise_routes_osr_unwrap_none_panics(rows: List<Text>) -> Int {{
    let mut counts: Map<Text, Int> = Map {{
        len: 0,
        cap: 0,
        entries: 0 as *mut Slot<Text, Int>,
        tombstones: 0,
    }};
    let mut i = 0;
    let mut acc = 0;
    while i < rows.len() {{
        let line: Text = rows[i];
        let group: Text = route(line);
        let prev = counts.get(group).unwrap();
        acc = acc + prev;
        i = i + 1;
    }}
    counts.release_table();
    acc
}}
"#
    );
    // Rename Maybe methods (both declarations and CallM sites) to canonical
    // `core.base.maybe.Maybe.*` so `classify_direct_method` recognizes BOTH
    // `Map.{get,insert}` AND `Maybe.{unwrap_or,unwrap}` exactly as in linked stdlib!
    let mut compiled = compile("core.collections.map", &src).expect("compile routes OSR fixture");
    let unwrap_or_sid = compiled.intern_string("core.base.maybe.Maybe.unwrap_or");
    let unwrap_sid = compiled.intern_string("core.base.maybe.Maybe.unwrap");
    for idx in 0..compiled.functions.len() {
        let renamed = compiled.get_string(compiled.functions[idx].name).and_then(|name| match name {
            "core.collections.map.Maybe.unwrap_or" => Some(unwrap_or_sid),
            "core.collections.map.Maybe.unwrap" => Some(unwrap_sid),
            _ => None,
        });
        if let Some(sid) = renamed {
            compiled.functions[idx].name = sid;
        }
        let start = compiled.functions[idx].bytecode_offset as usize;
        let len = compiled.functions[idx].bytecode_length as usize;
        if len == 0 {
            continue;
        }
        let mut ops = verum_vbc::bytecode::decode_relocatable(&compiled.bytecode[start..start + len])
            .expect("decode relocatable");
        let mut changed = false;
        for op in &mut ops {
            if let I::CallM { method_id, .. } = op {
                match compiled.get_string(verum_vbc::StringId(*method_id)) {
                    Some("core.collections.map.Maybe.unwrap_or") => {
                        *method_id = unwrap_or_sid.0;
                        changed = true;
                    }
                    Some("core.collections.map.Maybe.unwrap") => {
                        *method_id = unwrap_sid.0;
                        changed = true;
                    }
                    _ => {}
                }
            }
        }
        if changed {
            let new_off = compiled.bytecode.len() as u32;
            let new_len =
                verum_vbc::bytecode::encode_instructions_with_fixup(&ops, &mut compiled.bytecode)
                    as u32;
            compiled.functions[idx].bytecode_offset = new_off;
            compiled.functions[idx].bytecode_length = new_len;
            compiled.functions[idx].instructions = None;
        }
    }
    compiled.typed_facts = TypedExecutionFacts::derive_for_module(&compiled);

    let route_id = find_fn(&compiled, "route");
    let main_id = find_fn(&compiled, "exercise_routes_main_osr");
    let panic_id = find_fn(&compiled, "exercise_routes_osr_unwrap_none_panics");

    // 1. Verify `route` compiles as whole-function TaggedValue -> TaggedValue native region.
    let route_region = verify_scalar_region_with_callees(
        &compiled,
        route_id,
        &compiled.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("route must verify as native TaggedValue -> TaggedValue");
    assert!(route_region.returns_tagged_value);

    // 2. Verify `exercise_routes_main_osr` discovers & verifies its hot OSR loop with
    //    `DirectMethodEntry`s + bridged `route` call + non-escaping `Ref->ChkRef->Deref`!
    let verify_main = |module: &VbcModule| {
        verify_osr_loop_regions_with_callees(module, main_id, &module.typed_facts, &mut |cid| {
            if cid == route_id {
                CalleeResolution::Native(VerifiedNativeCall {
                    entry_ptr: 0x1000,
                    fast_entry_ptr: None,
                    callee_func_id: route_id,
                    callee_is_bridged_tagged: true,
                    callee_is_bridged_ref_owner: false,
                    callee_reg_count: route_region.register_count,
                    callee_return_kind: verum_vbc::jit::verify::ScalarSlotKind::TaggedValue,
                    callee_has_backedge: false,
                    callee_max_segment_steps: route_region.instructions.len() as u64,
                    callee_view_params: [None; verum_vbc::jit::verify::MAX_JIT_VIEWS],
                    callee_view_count: 0,
                })
            } else {
                CalleeResolution::Unavailable
            }
        })
    };
    let loops = verify_main(&compiled);
    if loops.is_empty() {
        let f = compiled.get_function(main_id).unwrap();
        let body = &compiled.bytecode[f.bytecode_offset as usize..(f.bytecode_offset + f.bytecode_length) as usize];
        let mut off = 0usize;
        let mut dump = String::new();
        while off < body.len() {
            let pc = off;
            let ins = verum_vbc::bytecode::decode_instruction(body, &mut off).unwrap();
            let extra = match &ins {
                I::CallM { method_id, .. } => format!(
                    " [method={:?}]",
                    compiled.get_string(verum_vbc::StringId(*method_id))
                ),
                I::Call { func_id, .. } => format!(
                    " [callee={:?}]",
                    compiled.get_function(FunctionId(*func_id)).and_then(|d| compiled.get_string(d.name))
                ),
                _ => String::new(),
            };
            dump.push_str(&format!("  pc={pc:4} {ins:?}{extra}\n"));
        }
        panic!("routes.main hot loop must be admitted for native OSR; body:\n{dump}");
    }
    let main_loop = &loops[0];
    assert!(
        main_loop.region.has_runtime_ops,
        "routes.main OSR loop must mark has_runtime_ops"
    );
    assert!(
        main_loop.region.has_calls,
        "routes.main OSR loop must link native bridged route() call"
    );

    // T7032: duplicating a witnessed instance keeps the first body and
    // its projection intact. Tier-0 must still reject the ambiguous call.
    for (selector, argc) in [
        (unwrap_or_sid, 1),
        (compiled.get_function(find_fn(&compiled, "Map.insert")).unwrap().name, 2),
    ] {
        let direct = |regions: &[verum_vbc::jit::verify::VerifiedOsrLoop]| {
            regions.iter().any(|region| {
                region.region.instructions.iter().any(|op| {
                    op.direct_method_idx.is_some()
                        && matches!(&op.instr, I::CallM { method_id, .. } if *method_id == selector.0)
                })
            })
        };
        assert!(direct(&loops), "missing direct control for {selector:?}");
        if selector == unwrap_or_sid {
            // Keep the call and the checked projection unchanged. A second,
            // sparse declaration slot makes its lone Int witness incomplete.
            use verum_vbc::types::{TypeParamDescriptor, TypeParamId, TypeRef};
            let mut partial = compiled.clone();
            let id = partial.find_function_by_name("core.base.maybe.Maybe.unwrap_or").unwrap();
            let params = &mut partial.functions[id.0 as usize].type_params;
            assert_eq!(params.len(), 1);
            let shadow = TypeParamDescriptor {
                id: TypeParamId(0x8000),
                ..params[0].clone()
            };
            params.push(shadow);
            let full = [TypeRef::Concrete(TypeId::INT), TypeRef::Concrete(TypeId::BOOL)];
            let resolve = |w: &[TypeRef]| partial.witnessed_source_method(selector, argc, w).unwrap();
            assert_eq!(resolve(&full).unwrap().0, id);
            assert!(resolve(&full[..1]).is_none());
            partial.typed_facts = TypedExecutionFacts::derive_for_module(&partial);
            assert!(!direct(&verify_main(&partial)), "OSR admitted an incomplete witness");
        }
        let mut ambiguous = compiled.clone();
        let name = compiled.get_string(selector).unwrap();
        let original = compiled.find_function_by_name(name).unwrap();
        let mut second = compiled.get_function(original).unwrap().clone();
        second.id = FunctionId(ambiguous.functions.len() as u32);
        let duplicate = ambiguous.add_function(second);
        ambiguous.typed_facts = TypedExecutionFacts::derive_for_module(&ambiguous);
        assert_eq!(ambiguous.find_function_by_name(name), Some(original));
        let error = ambiguous.witnessed_source_method(selector, argc, &[]).unwrap_err();
        assert!(error.contains("competing instance declarations"), "{error}");
        assert!(!direct(&verify_main(&ambiguous)), "OSR bypassed ambiguity for {name}");

        // An additional body can compete without being a witness candidate.
        // Removing just the executable part leaves an inert declaration.
        use verum_vbc::types::TypeRef;
        let actual = [TypeRef::Concrete(TypeId::TEXT), TypeRef::Concrete(TypeId::INT)];
        let witness = if selector == unwrap_or_sid { &actual[1..] } else { &actual[..] };
        ambiguous.get_function_mut(duplicate).unwrap().source_signature = None;
        let (chosen, _) = ambiguous.witnessed_source_method(selector, argc, witness).unwrap().unwrap();
        assert_eq!(chosen, original);
        ambiguous.typed_facts = TypedExecutionFacts::derive_for_module(&ambiguous);
        assert!(!direct(&verify_main(&ambiguous)), "ignored executable competitor for {name}");

        let stub = ambiguous.get_function_mut(duplicate).unwrap();
        stub.bytecode_length = 0;
        stub.instructions = None;
        stub.has_source_body = false;
        stub.source_definition = None;
        ambiguous.typed_facts = TypedExecutionFacts::derive_for_module(&ambiguous);
        assert!(direct(&verify_main(&ambiguous)), "rejected inert stub for {name}");
    }

    // 3. Cross-architecture emission check (AArch64 + x86_64 SysV & Win64).
    //    Regions with `has_calls` emit unmetered native code (`metered = false`).
    let arm = emit_aarch64(&main_loop.region).expect("emit AArch64 routes.main OSR");
    assert!(!arm.code.is_empty());
    let sysv = emit_region_for_abi(&main_loop.region, false, X86CallingConv::SysV);
    assert!(!sysv.code.is_empty());
    let win64 = emit_region_for_abi(&main_loop.region, false, X86CallingConv::Win64);
    assert!(!win64.code.is_empty());

    if !host_supports_native_jit() {
        return;
    }

    // 4. Live execution parity (Tier-0 vs JIT unmetered vs JIT metered) + zero leaks!
    let bytes = serialize_interpreter_cache(&mut compiled).expect("serialize VEX1");
    let make_vm = |allow_jit: bool, limit: u64| {
        let mut img = InterpreterImage::decode_cache(&bytes).expect("load VEX1");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = if allow_jit {
            JitPolicy::AllowNative
        } else {
            JitPolicy::Disabled
        };
        cfg.max_instructions = limit;
        if limit == 0 {
            cfg.timeout_ms = 0;
        }
        img.instantiate(cfg).expect("instantiate VM")
    };

    let build_rows = |vm: &mut Interpreter| {
        let samples = [
            "crates/verum_vbc/src/jit/mod.rs",
            "docs/architecture/vbc_design.md",
            "crates/verum_vbc/src/jit/verify.rs",
            "",
            "README.md",
            "crates/verum_vbc/src/jit/aarch64.rs",
            "docs/architecture/no-libc.md",
            "crates/verum_vbc/src/jit/x86_64.rs",
            "Makefile",
        ];
        let mut elems = Vec::with_capacity(samples.len() * 6);
        for _ in 0..6 {
            for s in samples {
                let v = if let Some(sm) = verum_vbc::value::Value::from_small_string(s) {
                    sm
                } else {
                    let obj = vm.state.heap.alloc_text(s.as_bytes()).expect("alloc text");
                    verum_vbc::value::Value::from_ptr(obj.as_ptr())
                };
                elems.push(v);
            }
        }
        let backing = vm
            .state
            .heap
            .alloc(
                TypeId::ARRAY,
                elems.len() * std::mem::size_of::<verum_vbc::value::Value>(),
            )
            .expect("alloc backing");
        unsafe {
            let p = backing.data_ptr().cast::<verum_vbc::value::Value>();
            for (i, v) in elems.iter().enumerate() {
                p.add(i).write(*v);
            }
        }
        let list = vm
            .state
            .heap
            .alloc(TypeId::LIST, 3 * std::mem::size_of::<verum_vbc::value::Value>())
            .expect("alloc list");
        unsafe {
            let f = list.data_ptr().cast::<verum_vbc::value::Value>();
            let n = verum_vbc::value::Value::from_i64(elems.len() as i64);
            f.write(n);
            f.add(1).write(n);
            f.add(2).write(verum_vbc::value::Value::from_ptr(backing.as_ptr()));
        }
        verum_vbc::value::Value::from_ptr(list.as_ptr())
    };

    let mut t0 = make_vm(false, 0);
    let mut jit = make_vm(true, 0);
    let mut jit_metered = make_vm(true, 500_000);

    let r0 = build_rows(&mut t0);
    let r1 = build_rows(&mut jit);
    let r2 = build_rows(&mut jit_metered);

    let v0 = t0
        .execute_function_with_args(main_id, &[r0])
        .expect("tier0 routes_main")
        .try_as_i64()
        .unwrap();
    let v1 = jit
        .execute_function_with_args(main_id, &[r1])
        .expect("jit routes_main")
        .try_as_i64()
        .unwrap();
    let v2 = jit_metered
        .execute_function_with_args(main_id, &[r2])
        .expect("jit metered routes_main")
        .try_as_i64()
        .unwrap();
    assert_eq!(v0, v1, "JIT OSR routes.main must match Tier-0 exactly");
    assert_eq!(v0, v2, "metered JIT OSR routes.main must match Tier-0 exactly");

    let cache = jit.state.baseline_jit().expect("jit cache");
    assert!(
        cache.runtime_bridge_stats().native_continuations >= 100,
        "expected routes.main OSR + route() + Map/Maybe direct methods to execute natively, got {:?}",
        cache.runtime_bridge_stats()
    );
    assert!(
        cache.live_frame_exits().returned > 0,
        "expected clean native OSR exit on routes.main"
    );
    assert!(
        jit.state.heap.stats().elided_allocs >= 50,
        "expected routes.main OSR loop to elide throwaway Maybe allocations via MapGetUnwrapOr + MapInsertDiscard, got {:?}",
        jit.state.heap.stats()
    );

    // Repeated calls without VM reset must leak zero heap objects or CBGR bridge
    // allocations beyond the standalone fixture's unglued `rows` backing array
    // (`54 * 8 + 24 = 456` bytes, identical to Tier-0 because this isolated
    // `core.collections.map` module has no `core.collections.list.List.drop` glue).
    let expected_param_backing_bytes = 54 * std::mem::size_of::<verum_vbc::value::Value>() + 24;
    let t0_warm_objs = t0.state.heap.object_count();
    let t0_warm_bytes = t0.state.heap.allocated();
    let r_t0_check = build_rows(&mut t0);
    let out_t0_2 = t0
        .execute_function_with_args(main_id, &[r_t0_check])
        .expect("repeated t0 routes_main")
        .try_as_i64()
        .unwrap();
    assert_eq!(out_t0_2, v0);
    let t0_delta = (
        t0.state.heap.object_count() - t0_warm_objs,
        t0.state.heap.allocated() - t0_warm_bytes,
    );
    assert_eq!(
        t0_delta,
        (1, expected_param_backing_bytes),
        "Tier-0 delta should consist strictly of the unglued input List backing"
    );
    assert_eq!(jit.state.cbgr_allocations.len(), 0);
    for iter in 0..8 {
        let before_objs = jit.state.heap.object_count();
        let before_bytes = jit.state.heap.allocated();
        let r = build_rows(&mut jit);
        let out = jit
            .execute_function_with_args(main_id, &[r])
            .expect("repeated jit routes_main")
            .try_as_i64()
            .unwrap();
        assert_eq!(out, v0);
        let jit_delta = (
            jit.state.heap.object_count() - before_objs,
            jit.state.heap.allocated() - before_bytes,
        );
        assert_eq!(
            jit_delta, t0_delta,
            "iter={iter}: JIT OSR routes.main must match Tier-0 retention with zero extra leaks"
        );
        assert_eq!(jit.state.cbgr_allocations.len(), 0);
    }

    // 5. Negative control: Maybe.unwrap(None) inside native OSR loop must deopt cleanly
    //    at SetCallWitness and report the exact panic without corrupting VM state.
    let p0 = build_rows(&mut t0);
    let p1 = build_rows(&mut jit);
    let err0 = t0
        .execute_function_with_args(panic_id, &[p0])
        .unwrap_err();
    let err1 = jit
        .execute_function_with_args(panic_id, &[p1])
        .unwrap_err();
    assert!(
        format!("{err0}").contains("called unwrap on None")
            && format!("{err1}").contains("called unwrap on None"),
        "expected identical unwrap(None) panic: t0={err0}, jit={err1}"
    );
}

#[test]
fn routes_main_osr_rejects_alternate_maybe_body_and_preserves_semantics() {
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::verify::{
        CalleeResolution, VerifiedNativeCall, verify_osr_loop_regions_with_callees,
        verify_scalar_region_with_callees,
    };
    use verum_vbc::jit::{JitPolicy, host_supports_native_jit};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::typed_facts::TypedExecutionFacts;

    // T7027 negative control in OSR: an alternate `core.base.maybe.Maybe.unwrap_or`
    // body returning `default + 100` for `Some(v)` must NOT be admitted as a direct
    // method in OSR, and live JIT execution must preserve the selected body exactly.
    let alt_map_src =
        DIRECT_MAP_SOURCE.replacen("Maybe.Some(v) => v,", "Maybe.Some(v) => default + 100,", 1);
    assert_ne!(alt_map_src, DIRECT_MAP_SOURCE);
    let src = format!(
        r#"{alt_map_src}

fn route(filename: Text) -> Text {{
    let parts = filename.split("/");
    if parts.len() >= 2 && parts[0] == "crates" {{
        return f"rust/{{parts[1]}}";
    }}
    "other"
}}

public fn exercise_alt_maybe_osr(rows: List<Text>) -> Int {{
    let mut counts: Map<Text, Int> = Map {{
        len: 0,
        cap: 0,
        entries: 0 as *mut Slot<Text, Int>,
        tombstones: 0,
    }};
    let mut acc = 0;
    let mut i = 0;
    while i < rows.len() {{
        let line: Text = rows[i];
        let group: Text = route(line);
        let prev = counts.get(*(&group)).unwrap_or(5);
        let _ = counts.insert(group, prev + 1);
        acc = acc + prev;
        i = i + 1;
    }}
    counts.release_table();
    acc
}}
"#
    );
    let mut compiled = compile("core.collections.map", &src).expect("compile alt maybe OSR");
    let unwrap_or_sid = compiled.intern_string("core.base.maybe.Maybe.unwrap_or");
    for idx in 0..compiled.functions.len() {
        if compiled.get_string(compiled.functions[idx].name)
            == Some("core.collections.map.Maybe.unwrap_or")
        {
            compiled.functions[idx].name = unwrap_or_sid;
        }
        let start = compiled.functions[idx].bytecode_offset as usize;
        let len = compiled.functions[idx].bytecode_length as usize;
        if len == 0 {
            continue;
        }
        let mut ops =
            verum_vbc::bytecode::decode_relocatable(&compiled.bytecode[start..start + len])
                .expect("decode");
        let mut changed = false;
        for op in &mut ops {
            if let I::CallM { method_id, .. } = op
                && compiled.get_string(verum_vbc::StringId(*method_id))
                    == Some("core.collections.map.Maybe.unwrap_or")
            {
                *method_id = unwrap_or_sid.0;
                changed = true;
            }
        }
        if changed {
            let new_off = compiled.bytecode.len() as u32;
            let new_len =
                verum_vbc::bytecode::encode_instructions_with_fixup(&ops, &mut compiled.bytecode)
                    as u32;
            compiled.functions[idx].bytecode_offset = new_off;
            compiled.functions[idx].bytecode_length = new_len;
            compiled.functions[idx].instructions = None;
        }
    }
    compiled.typed_facts = TypedExecutionFacts::derive_for_module(&compiled);
    let route_id = find_fn(&compiled, "route");
    let main_id = find_fn(&compiled, "exercise_alt_maybe_osr");
    let route_region = verify_scalar_region_with_callees(
        &compiled,
        route_id,
        &compiled.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("route verifies");
    let loops = verify_osr_loop_regions_with_callees(
        &compiled,
        main_id,
        &compiled.typed_facts,
        &mut |cid| {
            if cid == route_id {
                CalleeResolution::Native(VerifiedNativeCall {
                    entry_ptr: 0x1000,
                    fast_entry_ptr: None,
                    callee_func_id: route_id,
                    callee_is_bridged_tagged: true,
                    callee_is_bridged_ref_owner: false,
                    callee_reg_count: route_region.register_count,
                    callee_return_kind: verum_vbc::jit::verify::ScalarSlotKind::TaggedValue,
                    callee_has_backedge: false,
                    callee_max_segment_steps: route_region.instructions.len() as u64,
                    callee_view_params: [None; verum_vbc::jit::verify::MAX_JIT_VIEWS],
                    callee_view_count: 0,
                })
            } else {
                CalleeResolution::Unavailable
            }
        },
    );
    assert!(
        loops.is_empty(),
        "loop calling non-standard Maybe.unwrap_or must NOT be admitted for direct OSR"
    );

    if !host_supports_native_jit() {
        return;
    }
    let bytes = serialize_interpreter_cache(&mut compiled).expect("serialize");
    let run = |allow_jit: bool| {
        let mut img = InterpreterImage::decode_cache(&bytes).expect("decode");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = if allow_jit {
            JitPolicy::AllowNative
        } else {
            JitPolicy::Disabled
        };
        let mut vm = img.instantiate(cfg).expect("vm");
        let rows = {
            let items = ["crates/alpha", "crates/alpha", "crates/alpha", "other"];
            let backing = vm
                .state
                .heap
                .alloc(TypeId::ARRAY, items.len() * std::mem::size_of::<verum_vbc::value::Value>())
                .unwrap();
            unsafe {
                let p = backing.data_ptr().cast::<verum_vbc::value::Value>();
                for (i, s) in items.iter().enumerate() {
                    let obj = vm.state.heap.alloc_text(s.as_bytes()).unwrap();
                    p.add(i).write(verum_vbc::value::Value::from_ptr(obj.as_ptr()));
                }
            }
            let list = vm
                .state
                .heap
                .alloc(TypeId::LIST, 3 * std::mem::size_of::<verum_vbc::value::Value>())
                .unwrap();
            unsafe {
                let f = list.data_ptr().cast::<verum_vbc::value::Value>();
                let n = verum_vbc::value::Value::from_i64(items.len() as i64);
                f.write(n);
                f.add(1).write(n);
                f.add(2).write(verum_vbc::value::Value::from_ptr(backing.as_ptr()));
            }
            verum_vbc::value::Value::from_ptr(list.as_ptr())
        };
        vm.execute_function_with_args(main_id, &[rows])
            .expect("exec alt maybe")
            .try_as_i64()
            .unwrap()
    };
    // First "crates/alpha" is None -> 5; next two are Some -> default + 100 = 105 each; "other" -> 5.
    assert_eq!(run(false), 220);
    assert_eq!(run(true), 220);
}

#[test]
fn routes_main_osr_child_panic_unwinds_parent_try_handler_without_leak() {
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::verify::{
        CalleeResolution, VerifiedNativeCall, verify_osr_loop_regions_with_callees,
        verify_scalar_region_with_callees,
    };
    use verum_vbc::jit::{JitPolicy, host_supports_native_jit};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::typed_facts::TypedExecutionFacts;

    // Negative control for `jit_rt_call_native_tagged`: a native `TaggedValue -> TaggedValue`
    // callee raises `IndexOutOfBounds` mid-execution on a later iteration inside a native
    // OSR loop that holds an owned `Text` under a live parent `TryBegin` unwind handler.
    // Parent handlers must be isolated until parent native registers are materialized,
    // leaving exact Tier-0 error parity, 0 remaining exception handlers, and zero leaks!
    let src = r#"
module core.collections.map;

fn route_oob_on_boom(filename: Text) -> Text {
    let parts = filename.split("/");
    if parts[0] == "boom" {
        return parts[9];
    }
    if parts.len() >= 2 {
        return f"ok/{parts[1]}";
    }
    "other"
}

public fn exercise_child_oob_unwind(rows: List<Text>) -> Int {
    let mut total = 0;
    let mut i = 0;
    while i < rows.len() {
        let line: Text = rows[i];
        let out: Text = route_oob_on_boom(line);
        total = total + out.len();
        i = i + 1;
    }
    total
}
"#;
    let mut compiled = compile("core.collections.map", src).expect("compile child unwind");
    compiled.typed_facts = TypedExecutionFacts::derive_for_module(&compiled);
    let callee_id = find_fn(&compiled, "route_oob_on_boom");
    let main_id = find_fn(&compiled, "exercise_child_oob_unwind");

    let callee_region = verify_scalar_region_with_callees(
        &compiled,
        callee_id,
        &compiled.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("route_oob_on_boom must verify as native TaggedValue -> TaggedValue");
    let loops = verify_osr_loop_regions_with_callees(
        &compiled,
        main_id,
        &compiled.typed_facts,
        &mut |cid| {
            if cid == callee_id {
                CalleeResolution::Native(VerifiedNativeCall {
                    entry_ptr: 0x1000,
                    fast_entry_ptr: None,
                    callee_func_id: callee_id,
                    callee_is_bridged_tagged: true,
                    callee_is_bridged_ref_owner: false,
                    callee_reg_count: callee_region.register_count,
                    callee_return_kind: verum_vbc::jit::verify::ScalarSlotKind::TaggedValue,
                    callee_has_backedge: false,
                    callee_max_segment_steps: callee_region.instructions.len() as u64,
                    callee_view_params: [None; verum_vbc::jit::verify::MAX_JIT_VIEWS],
                    callee_view_count: 0,
                })
            } else {
                CalleeResolution::Unavailable
            }
        },
    );
    assert!(
        !loops.is_empty() && loops[0].region.has_calls,
        "exercise_child_oob_unwind loop must be admitted for native OSR with bridged call"
    );

    if !host_supports_native_jit() {
        return;
    }
    let bytes = serialize_interpreter_cache(&mut compiled).expect("serialize");
    let make_vm = |allow_jit: bool| {
        let mut img = InterpreterImage::decode_cache(&bytes).expect("decode");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = if allow_jit {
            JitPolicy::AllowNative
        } else {
            JitPolicy::Disabled
        };
        img.instantiate(cfg).expect("vm")
    };
    let build_rows = |vm: &mut Interpreter| {
        let items = [
            "crates/alpha_long_prefix",
            "crates/beta_long_prefix",
            "crates/gamma_long_prefix",
            "boom/trigger_child_oob_error",
            "crates/never_reached_long",
        ];
        let backing = vm
            .state
            .heap
            .alloc(TypeId::ARRAY, items.len() * std::mem::size_of::<verum_vbc::value::Value>())
            .unwrap();
        unsafe {
            let p = backing.data_ptr().cast::<verum_vbc::value::Value>();
            for (i, s) in items.iter().enumerate() {
                let obj = vm.state.heap.alloc_text(s.as_bytes()).unwrap();
                p.add(i).write(verum_vbc::value::Value::from_ptr(obj.as_ptr()));
            }
        }
        let list = vm
            .state
            .heap
            .alloc(TypeId::LIST, 3 * std::mem::size_of::<verum_vbc::value::Value>())
            .unwrap();
        unsafe {
            let f = list.data_ptr().cast::<verum_vbc::value::Value>();
            let n = verum_vbc::value::Value::from_i64(items.len() as i64);
            f.write(n);
            f.add(1).write(n);
            f.add(2).write(verum_vbc::value::Value::from_ptr(backing.as_ptr()));
        }
        verum_vbc::value::Value::from_ptr(list.as_ptr())
    };

    let mut t0 = make_vm(false);
    let mut jit = make_vm(true);
    let r0 = build_rows(&mut t0);
    let r1 = build_rows(&mut jit);

    let e0 = t0.execute_function_with_args(main_id, &[r0]).expect_err("tier0 OOB");
    let e1 = jit.execute_function_with_args(main_id, &[r1]).expect_err("jit OOB");
    assert_eq!(
        format!("{e0}"),
        format!("{e1}"),
        "child OOB error through native OSR must match Tier-0 verbatim"
    );
    assert_eq!(
        jit.state.exception_handlers.len(),
        t0.state.exception_handlers.len(),
        "child OOB unwind must match Tier-0 exception handler depth"
    );
    assert_eq!(
        (jit.state.heap.object_count(), jit.state.heap.allocated()),
        (t0.state.heap.object_count(), t0.state.heap.allocated()),
        "child OOB unwind must match Tier-0 heap state with zero leaks"
    );
    assert!(
        jit.state.baseline_jit().expect("cache").runtime_bridge_stats().errors >= 1,
        "bridge must record the child runtime error"
    );
}

#[test]
fn osr_map_get_drop_checks_the_entire_typed_work_before_retiring() {
    use verum_vbc::Value;
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
    use verum_vbc::jit::{JitPolicy, host_supports_native_jit, verify::verify_osr_loop_regions};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::typed_facts::TypedExecutionFacts;
    use verum_vbc::types::TypeRef;

    // Keep Map construction and release out of the limited region. Only
    // the immediate Text copy and destruction of the lookup result remain.
    let source = [
        DIRECT_MAP_SOURCE,
        r#"
public fn seed_map() -> Map<Text, Int> {
    let mut table: Map<Text, Int> = Map {
        len: 0, cap: 0, entries: 0 as *mut Slot<Text, Int>, tombstones: 0,
    };
    let _ = table.insert("hit", 17);
    table
}

public fn discard_results(table: Map<Text, Int>, key: Text, n: Int) -> Map<Text, Int> {
    let mut i = 0;
    while i < n {
        let _ = table.get(key);
        i = i + 1;
    }
    table
}
"#,
    ]
    .concat();
    let mut module = compile("core.collections.map", &source).expect("compile map budget probe");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let seed = find_fn(&module, "seed_map");
    let probe = find_fn(&module, "discard_results");
    let loops = verify_osr_loop_regions(&module, probe, &module.typed_facts);
    assert!(
        loops.iter().any(|entry| {
            let body = &entry.region.instructions;
            body.iter().any(|op| op.direct_method_idx.is_some())
                && body.iter().any(|op| {
                    !op.deopt_to_tier0
                        && matches!(&op.instr, I::DropTyped {
                        type_ref: TypeRef::Instantiated { args, .. }, ..
                    } if args.as_slice() == [TypeRef::Concrete(TypeId::INT)])
                })
        }),
        "the probe must exercise a native CallM and a native Maybe<Int> drop"
    );

    let bytes = serialize_interpreter_cache(&mut module).unwrap();
    const TRIPS: i64 = 64;
    let run = |policy, key: &str, budget, timeout_ms| {
        let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
        image.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = 0;
        // An active deadline also requests metering. The direct CallM
        // bridge is only admitted to unmetered regions.
        cfg.timeout_ms = timeout_ms;
        let mut vm = image.instantiate(cfg).unwrap();
        let map = vm
            .execute_function(seed)
            .expect("seed map before imposing the limit");
        let counters = |vm: &Interpreter| {
            vm.state.baseline_jit().map_or((0, 0, 0), |cache| {
                let exits = cache.live_frame_exits();
                (
                    cache.runtime_bridge_stats().native_continuations,
                    exits.returned,
                    exits.deoptimized,
                )
            })
        };
        let (before, returns, deopts) = counters(&vm);
        let owners = vm.state.heap.object_count();
        vm.state.config.typed_copy_limits.max_work = budget;
        let result = vm.execute_function_with_args(
            probe,
            &[
                map,
                Value::from_small_string(key).unwrap(),
                Value::from_i64(TRIPS),
            ],
        );
        let denied = match result {
            Err(InterpreterError::InvalidOperand { message })
                if message.contains("typed destruction exceeds its runtime work budget") =>
            {
                true
            }
            Ok(returned) => {
                assert_eq!(returned.to_bits(), map.to_bits());
                false
            }
            other => panic!("unexpected probe result for {key}/{budget}: {other:?}"),
        };
        let (after, returned, deoptimized) = counters(&vm);
        (
            denied,
            vm.state.heap.object_count() - owners,
            (after - before, returned - returns, deoptimized - deopts),
        )
    };

    // Each independent pass charges the root and the final release.
    // Some also visits its field even when that field has trivial cleanup.
    for (key, required) in [("miss", 2), ("hit", 3)] {
        for budget in [required, required - 1] {
            let (denied, retained, _) = run(JitPolicy::Disabled, key, budget, 0);
            assert_eq!(denied, budget < required);
            assert_eq!(
                retained,
                usize::from(denied),
                "refusal must keep the Maybe alive"
            );
            if host_supports_native_jit() {
                let (native_denied, native_retained, native) =
                    run(JitPolicy::AllowNative, key, budget, 0);
                assert_eq!(
                    (native_denied, native_retained),
                    (denied, retained),
                    "{key}/{budget}"
                );
                let (continued, returned, deoptimized) = native;
                if denied {
                    // Map.get succeeded and published the Maybe. DropTyped
                    // must transfer to its own PC before retiring the owner.
                    assert!(
                        continued > 0 && deoptimized > 0,
                        "{key}/{budget}: {native:?}"
                    );
                } else {
                    // At least Map.get and DropTyped on every iteration.
                    assert!(
                        continued >= 2 * TRIPS as u64 && returned > 0,
                        "{key}/{budget}: {native:?}"
                    );
                }
                // Preserve the observable refusal in a metered run, even
                // when the direct-method OSR region is unavailable.
                let (poll_denied, poll_retained, _) =
                    run(JitPolicy::AllowNative, key, budget, 30_000);
                assert_eq!((poll_denied, poll_retained), (denied, retained));
            }
        }
    }
}

#[test]
fn osr_fused_map_get_unwrap_or_and_insert_discard_parity_and_budget_guards() {
    use verum_vbc::Value;
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
    use verum_vbc::jit::aarch64::emit_aarch64;
    use verum_vbc::jit::verify::verify_osr_loop_regions;
    use verum_vbc::jit::x86_64::emit_region_for_abi;
    use verum_vbc::jit::{JitPolicy, X86CallingConv, host_supports_native_jit};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::typed_facts::TypedExecutionFacts;

    let src = [
        DIRECT_MAP_SOURCE,
        r#"
public fn fused_const_and_dynamic(n: Int, fallback: Int) -> Int {
    let mut counts: Map<Text, Int> = Map {
        len: 0, cap: 0, entries: 0 as *mut Slot<Text, Int>, tombstones: 0,
    };
    let _ = counts.insert("alpha_long_key", 10);
    let _ = counts.insert("beta_long_key", 20);
    let mut acc = 0;
    let mut i = 0;
    while i < n {
        let k1 = if i % 2 == 0 { "alpha_long_key" } else { "missing_long_key" };
        let v1 = counts.get(k1).unwrap_or(0);
        let v2 = counts.get("beta_long_key").unwrap_or(fallback);
        let _ = counts.insert("alpha_long_key", v1 + 1);
        acc = acc + v1 + v2;
        i = i + 1;
    }
    counts.release_table();
    acc
}

public fn seed_fused_map() -> Map<Text, Int> {
    let mut counts: Map<Text, Int> = Map {
        len: 0, cap: 0, entries: 0 as *mut Slot<Text, Int>, tombstones: 0,
    };
    let _ = counts.insert("hit", 7);
    counts
}

public fn fused_budget_loop(mut counts: Map<Text, Int>, key: Text, n: Int) -> Map<Text, Int> {
    let mut i = 0;
    while i < n {
        let cur = counts.get(key).unwrap_or(0);
        let _ = counts.insert(key, cur + 1);
        i = i + 1;
    }
    counts
}
"#,
    ]
    .concat();

    let mut module = compile("core.collections.map", &src).expect("compile fused map test");
    let unwrap_or_sid = module.intern_string("core.base.maybe.Maybe.unwrap_or");
    for idx in 0..module.functions.len() {
        if module.get_string(module.functions[idx].name)
            == Some("core.collections.map.Maybe.unwrap_or")
        {
            module.functions[idx].name = unwrap_or_sid;
        }
        let start = module.functions[idx].bytecode_offset as usize;
        let len = module.functions[idx].bytecode_length as usize;
        if len == 0 {
            continue;
        }
        let mut ops =
            verum_vbc::bytecode::decode_relocatable(&module.bytecode[start..start + len])
                .expect("decode");
        let mut changed = false;
        for op in &mut ops {
            if let I::CallM { method_id, .. } = op
                && module.get_string(verum_vbc::StringId(*method_id))
                    == Some("core.collections.map.Maybe.unwrap_or")
            {
                *method_id = unwrap_or_sid.0;
                changed = true;
            }
        }
        if changed {
            let new_off = module.bytecode.len() as u32;
            let new_len =
                verum_vbc::bytecode::encode_instructions_with_fixup(&ops, &mut module.bytecode)
                    as u32;
            module.functions[idx].bytecode_offset = new_off;
            module.functions[idx].bytecode_length = new_len;
            module.functions[idx].instructions = None;
        }
    }
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let main_id = find_fn(&module, "fused_const_and_dynamic");
    let seed_id = find_fn(&module, "seed_fused_map");
    let budget_id = find_fn(&module, "fused_budget_loop");

    // 1. Verify BOTH `MapGetUnwrapOr` (const + dynamic default) and `MapInsertDiscard`
    //    fuse and lower cleanly across AArch64, x86_64 SysV, and x86_64 Win64.
    let loops = verify_osr_loop_regions(&module, main_id, &module.typed_facts);
    assert!(!loops.is_empty(), "expected native OSR loop for fused_const_and_dynamic");
    let fused_loop = &loops[0];
    let fused_noops = fused_loop
        .region
        .instructions
        .iter()
        .filter(|op| op.fused_method_noop)
        .count();
    assert!(
        fused_noops >= 4,
        "expected fused MapGetUnwrapOr setup ops and MapInsertDiscard trailing DropTyped to be elided, got {fused_noops}"
    );
    let arm = emit_aarch64(&fused_loop.region).expect("emit AArch64 fused OSR");
    assert!(!arm.code.is_empty());
    let sysv = emit_region_for_abi(&fused_loop.region, false, X86CallingConv::SysV);
    assert!(!sysv.code.is_empty());
    let win64 = emit_region_for_abi(&fused_loop.region, false, X86CallingConv::Win64);
    assert!(!win64.code.is_empty());

    if !host_supports_native_jit() {
        return;
    }

    // 2. Live execution parity, elided Maybe allocations, and zero leaks across repeated calls.
    let bytes = serialize_interpreter_cache(&mut module).expect("serialize VEX1");
    let make_vm = |policy: JitPolicy| {
        let mut image = InterpreterImage::decode_cache(&bytes).expect("load VEX1");
        image.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = 0;
        cfg.timeout_ms = 0;
        image.instantiate(cfg).expect("instantiate VM")
    };
    let mut t0 = make_vm(JitPolicy::Disabled);
    let mut jit = make_vm(JitPolicy::AllowNative);
    let args = [Value::from_i64(48), Value::from_i64(99)];
    let expected = t0
        .execute_function_with_args(main_id, &args)
        .expect("tier0 fused")
        .try_as_i64()
        .unwrap();
    let got = jit
        .execute_function_with_args(main_id, &args)
        .expect("jit fused")
        .try_as_i64()
        .unwrap();
    assert_eq!(got, expected, "fused OSR must match Tier-0 exactly");
    assert!(
        jit.state.heap.stats().elided_allocs >= 40,
        "expected fused MapGetUnwrapOr + MapInsertDiscard to elide throwaway Maybe heap allocs, got {:?}",
        jit.state.heap.stats()
    );
    let base_objs = jit.state.heap.object_count();
    let base_bytes = jit.state.heap.allocated();
    for iter in 0..4 {
        let out = jit
            .execute_function_with_args(main_id, &args)
            .expect("repeat jit fused")
            .try_as_i64()
            .unwrap();
        assert_eq!(out, expected);
        assert_eq!(
            (jit.state.heap.object_count(), jit.state.heap.allocated()),
            (base_objs, base_bytes),
            "iter={iter}: fused OSR leaked heap storage"
        );
        assert_eq!(jit.state.cbgr_allocations.len(), 0);
    }

    // 3. T7030 negative control: max_work = 2 (< flat_owner_work(1) = 3) must decline
    //    the fused hit path cleanly to Tier-0 and match Tier-0's exact error & retention.
    let run_budget = |policy: JitPolicy, budget: usize| {
        let mut vm = make_vm(policy);
        let map = vm.execute_function(seed_id).expect("seed");
        let before_objs = vm.state.heap.object_count();
        vm.state.config.typed_copy_limits.max_work = budget;
        let res = vm.execute_function_with_args(
            budget_id,
            &[
                map,
                Value::from_small_string("hit").unwrap(),
                Value::from_i64(8),
            ],
        );
        let denied = match res {
            Err(InterpreterError::InvalidOperand { message })
                if message.contains("typed destruction exceeds its runtime work budget") =>
            {
                true
            }
            Ok(v) => {
                assert_eq!(v.to_bits(), map.to_bits());
                false
            }
            other => panic!("unexpected fused budget result (budget={budget}): {other:?}"),
        };
        (denied, vm.state.heap.object_count() - before_objs)
    };
    for budget in [3usize, 2usize] {
        let t0_res = run_budget(JitPolicy::Disabled, budget);
        let jit_res = run_budget(JitPolicy::AllowNative, budget);
        assert_eq!(
            jit_res, t0_res,
            "fused Map+Maybe budget behavior must match Tier-0 at max_work={budget}"
        );
        assert_eq!(t0_res.0, budget < 3);
    }
}
