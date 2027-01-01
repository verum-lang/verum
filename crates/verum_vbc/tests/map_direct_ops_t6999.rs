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
