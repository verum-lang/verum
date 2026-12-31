//! Checked linear-probe hash scan over canonical `Map<K, V>` storage
//! (`MemSubOpcode::MapProbeHash`, 0x3B, VBC 2.162) (T6610).
//!
//! Covers:
//! - End-to-end VBC codegen + Tier-0 execution through canonical `core.collections.map.Map`
//!   (empty table cap=0, immediate hit, miss on EMPTY, skip TOMBSTONE, wraparound,
//!   hash collision resuming at `probed = hit + 1` with Verum key equality, and
//!   63-bit boxed FxHash values).
//! - Non-canonical Map codegen rejection.
//! - Direct VBC bytecode negative controls: pre-2.162 validator rejection, malformed
//!   layout immediates, target_hash <= 0, non-power-of-2 capacity, out-of-range
//!   `start_probed`, unmapped/null entries pointer, and freed CBGR allocation.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::bytecode::encode_instruction;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::encoding::encode_reg;
use verum_vbc::format::MAP_PROBE_HASH_VERSION;
use verum_vbc::instruction::{Instruction as I, MemSubOpcode, Reg};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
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

fn probe_operands(
    dst: Reg,
    entries: Reg,
    cap: Reg,
    start_probed: Reg,
    target_hash: Reg,
    slot_size: u8,
    hash_offset: u8,
) -> Vec<u8> {
    let mut ops = Vec::new();
    for r in [dst, entries, cap, start_probed, target_hash] {
        encode_reg(r, &mut ops);
    }
    ops.push(slot_size);
    ops.push(hash_offset);
    ops
}

#[test]
fn map_probe_distance_requires_exact_registers_and_slot_layout() {
    use verum_vbc::{TypeId, TypeRef};

    let result = |operands| {
        I::MemExtended {
            sub_op: MemSubOpcode::MapProbeHash.to_byte(),
            operands,
        }
        .intrinsic_result_type()
    };
    let valid = probe_operands(Reg(512), Reg(1), Reg(2), Reg(3), Reg(257), 32, 16);
    assert_eq!(
        result(valid.clone()),
        Some((Reg(512), TypeRef::Concrete(TypeId::INT)))
    );
    for end in 0..valid.len() {
        assert_eq!(result(valid[..end].to_vec()), None);
    }
    let mut extra = valid.clone();
    extra.push(0);
    assert_eq!(result(extra), None);
    for layout in [[0, 0], [12, 0], [32, 4], [32, 32], [248, 248]] {
        let mut bad = valid.clone();
        bad[valid.len() - 2..].copy_from_slice(&layout);
        assert_eq!(result(bad), None);
    }
    for register in [[0x80, 1], [0xc0, 0]] {
        let mut bad = valid.clone();
        bad[valid.len() - 4..valid.len() - 2].copy_from_slice(&register);
        assert_eq!(result(bad), None);
    }
}

#[test]
fn map_storage_probe_hash_handles_hits_misses_tombstones_collisions_wraparound_and_boxed_hashes() {
    let source = r#"
module core.collections.map;

const EMPTY: Int = 0;
const TOMBSTONE: Int = -1;

fn accept_distance(distance: Int) -> Int { distance }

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

implement<K, V> Map<K, V> {
    fn init_bucket(&mut self, idx: Int, slot: Slot<K, V>) {
        unsafe { @intrinsic("map_storage_init", self, idx, slot); }
    }

    fn clear_bucket(&mut self, idx: Int, next_hash: Int) {
        unsafe { @intrinsic("map_storage_clear_control", self, idx, next_hash); }
    }

    fn probe(&self, start_probed: Int, hash: Int) -> Int {
        let distance = @intrinsic("map_storage_probe_hash", self, start_probed, hash);
        accept_distance(distance)
    }

    fn find_slot_by_key(&self, target_key: Int, hash: Int) -> Int {
        if self.cap == 0 { return -1; }
        let mask = self.cap - 1;
        let start = hash & mask;
        let mut probed = 0;
        loop {
            let hit = self.probe(probed, hash);
            if hit < 0 { return -1; }
            let idx = (start + hit) & mask;
            let k = unsafe { (*self.entries.offset(idx)).key };
            if k == target_key { return idx; }
            probed = hit + 1;
        }
    }
}

public fn exercise_probe_cases() -> Int {
    // 1. Empty map (cap == 0, entries == null) -> -1
    let empty_map: Map<Int, Int> = Map {
        len: 0,
        cap: 0,
        entries: 0 as *mut Slot<Int, Int>,
        tombstones: 0,
    };
    if empty_map.probe(0, 42) != -1 { return 1; }

    // Four buckets, first searched at 7 & 3 == 3.
    //      slot 3 (probed=0): TOMBSTONE (-1)
    //      slot 0 (probed=1): hash=7, key=111 (first hash match, wrong key)
    //      slot 1 (probed=2): hash=7, key=222 (second hash match, right key!)
    //      slot 2 (probed=3): EMPTY (0)
    let raw = unsafe { @intrinsic("cbgr_allocate", 128, 8) };
    let mut m: Map<Int, Int> = Map {
        len: 2,
        cap: 4,
        entries: raw as *mut Slot<Int, Int>,
        tombstones: 1,
    };
    m.clear_bucket(2, EMPTY);
    m.clear_bucket(3, TOMBSTONE);
    m.init_bucket(0, Slot { key: 111, value: 1000, hash: 7, psl: 1 });
    m.init_bucket(1, Slot { key: 222, value: 2000, hash: 7, psl: 2 });

    // Skip tombstone at probed=0 -> first hit at probed=1 (slot 0)
    if m.probe(0, 7) != 1 { return 2; }
    // Resume at probed=2 -> second hit at probed=2 (slot 1)
    if m.probe(2, 7) != 2 { return 3; }
    // Resume at probed=3 -> hits EMPTY at slot 2 -> -1
    if m.probe(3, 7) != -1 { return 4; }
    // Resume at probed=4 (== cap) -> -1
    if m.probe(4, 7) != -1 { return 5; }
    // Full find_slot_by_key resolves collision via key equality!
    if m.find_slot_by_key(111, 7) != 0 { return 6; }
    if m.find_slot_by_key(222, 7) != 1 { return 7; }
    if m.find_slot_by_key(333, 7) != -1 { return 8; }
    // Probe starting directly at EMPTY slot 2 (hash=6 -> 6 & 3 == 2) -> -1
    if m.probe(0, 6) != -1 { return 9; }

    // 3. 63-bit boxed Int hash (> 2^47 - 1): must compare exact 64-bit value!
    //    h_big = 0x1234_5678_9ABC_DEF2 (even, low 2 bits = 2 -> starts at slot 2)
    let h_big: Int = 1311768467463790322;
    let h_big_other: Int = 1311768467463790326; // same low 2 bits (2), different 64-bit hash
    m.init_bucket(2, Slot { key: 999, value: 9000, hash: h_big, psl: 0 });
    // Now table has NO empty slots: slot 2=h_big, slot 3=TOMBSTONE, slot 0=7, slot 1=7.
    if m.probe(0, h_big) != 0 { return 10; }
    // Full table with no EMPTY and no match for h_big_other -> exhausts all 4 slots -> -1
    if m.probe(0, h_big_other) != -1 { return 11; }
    if m.find_slot_by_key(999, h_big) != 2 { return 12; }

    // Reuse the four scalar slots with a different full hash in the home
    // bucket. Both exact matches wrap past the maximum signed hash.
    m.clear_bucket(0, EMPTY);
    m.clear_bucket(1, EMPTY);
    m.clear_bucket(2, EMPTY);
    m.len = 3;
    m.tombstones = 0;
    let largest: Int = 9223372036854775807;
    m.init_bucket(3, Slot { key: 300, value: 1, hash: 9223372036854775803, psl: 0 });
    m.init_bucket(0, Slot { key: 301, value: 2, hash: largest, psl: 1 });
    m.init_bucket(1, Slot { key: 302, value: 3, hash: largest, psl: 2 });
    if m.probe(0, largest) != 1 { return 13; }
    if m.probe(2, largest) != 2 { return 14; }
    if m.find_slot_by_key(302, largest) != 1 { return 15; }
    if m.find_slot_by_key(300, largest) != -1 { return 16; }

    0
}
"#;
    let module = compile("core.collections.map", source).expect("compile canonical Map probe");
    let fid = find_fn(&module, "exercise_probe_cases");
    let mut interp = Interpreter::new(Arc::new(module));
    let res = interp
        .execute_function(fid)
        .expect("execute exercise_probe_cases");
    assert_eq!(res.as_i64(), 0, "all canonical Map probe assertions must pass");
}

#[test]
fn non_canonical_map_probe_hash_is_rejected_by_codegen() {
    let source = r#"
module user.fake_map;

type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
type Map<K, V> is { len: Int, cap: Int, entries: *mut Slot<K, V>, tombstones: Int };

implement<K, V> Map<K, V> {
    fn bad_probe(&self, h: Int) -> Int {
        @intrinsic("map_storage_probe_hash", self, 0, h)
    }
}
"#;
    assert!(
        compile("user.fake_map", source).is_err(),
        "map_storage_probe_hash on non-canonical Map must fail codegen"
    );
}

#[test]
fn validator_rejects_pre_2_162_and_malformed_map_probe_hash() {
    let make_mod = |minor: u16, ops: Vec<u8>| {
        let mut m = VbcModule::new("probe_validate".into());
        m.header.version_minor = minor;
        let mut bc = Vec::new();
        encode_instruction(
            &I::MemExtended {
                sub_op: MemSubOpcode::MapProbeHash.to_byte(),
                operands: ops,
            },
            &mut bc,
        );
        encode_instruction(&I::Ret { value: Reg(0) }, &mut bc);
        let name = m.intern_string("main");
        let mut d = FunctionDescriptor::new(name);
        d.id = FunctionId(0);
        d.bytecode_offset = 0;
        d.bytecode_length = bc.len() as u32;
        d.register_count = 8;
        m.bytecode = bc;
        m.add_function(d);
        let bytes = verum_vbc::serialize::serialize_module(&m).expect("serialize");
        let mut decoded = verum_vbc::deserialize::deserialize_module(&bytes).expect("deserialize");
        decoded.header.version_minor = minor;
        decoded
    };

    use verum_vbc::{VbcError, interpreter::InterpreterError};

    // Ret immediately after the envelope must never become part of a probe.
    let execute = |module| Interpreter::new(Arc::new(module)).execute_function(FunctionId(0));
    let bad = make_mod(MAP_PROBE_HASH_VERSION - 1, vec![8, 9, 2, 3, 4, 32]);
    let Err(VbcError::MultipleErrors(errors)) = validate_module(&bad) else {
        panic!("expected the version, frame and suffix errors together");
    };
    assert!(matches!(
        errors.as_slice(),
        [
            VbcError::InvalidInstructionEncoding { reason: version, .. },
            VbcError::RegisterOutOfBounds { reg: 8, .. },
            VbcError::RegisterOutOfBounds { reg: 9, .. },
            VbcError::InvalidInstructionEncoding { reason: suffix, .. }
        ] if version.contains("requires VBC") && suffix.contains("immediates")
    ), "{errors:?}");
    assert!(matches!(execute(bad), Err(InterpreterError::InvalidOperand { message })
        if message.contains("requires VBC")));

    // The instruction starts with opcode, sub-opcode and a one-byte length.
    for (operands, offset) in [
        (vec![0, 1, 2, 3, 0x81], 4),             // truncated wide register
        (vec![0, 1, 2, 3, 4], 5),                // missing slot size
        (vec![0, 1, 2, 3, 4, 32], 6),            // missing hash offset
        (vec![0, 1, 2, 3, 4, 32, 16, 0], 7),     // trailing byte
        (vec![0, 1, 2, 3, 0x80, 4, 32, 16], 4), // noncanonical register
        (vec![0, 1, 2, 3, 0xc0, 0, 32, 16], 4), // outside the wire range
    ] {
        let module = make_mod(MAP_PROBE_HASH_VERSION, operands);
        assert!(validate_module(&module).is_err());
        let error = execute(module).unwrap_err();
        assert!(matches!(error, InterpreterError::InvalidBytecode { pc, .. } if pc == 3 + offset),
            "{error:?}");
    }
    let outside = make_mod(MAP_PROBE_HASH_VERSION, vec![8, 1, 2, 3, 4, 32, 16]);
    assert!(matches!(validate_module(&outside), Err(VbcError::RegisterOutOfBounds { reg: 8, .. })));
    assert!(matches!(execute(outside), Err(InterpreterError::InvalidBytecode { .. })));

    // Valid VBC 2.162 passes validation
    let valid_ops = probe_operands(Reg(0), Reg(1), Reg(2), Reg(3), Reg(4), 32, 16);
    validate_module(&make_mod(MAP_PROBE_HASH_VERSION, valid_ops.clone()))
        .expect("valid VBC 2.162 MapProbeHash must pass validation");

    // Pre-2.162 rejected
    assert!(
        validate_module(&make_mod(MAP_PROBE_HASH_VERSION - 1, valid_ops)).is_err(),
        "pre-2.162 validator must reject MapProbeHash"
    );

    // Invalid slot layouts rejected
    for (slot_size, hash_off) in [
        (0u8, 0u8),  // slot_size < 8
        (12, 0),     // slot_size % 8 != 0
        (32, 4),     // hash_offset % 8 != 0
        (32, 32),    // hash_offset + 8 > slot_size
        (16, 16),    // hash_offset + 8 > slot_size
    ] {
        let bad_ops = probe_operands(Reg(0), Reg(1), Reg(2), Reg(3), Reg(4), slot_size, hash_off);
        let module = make_mod(MAP_PROBE_HASH_VERSION, bad_ops);
        assert!(matches!(validate_module(&module),
            Err(VbcError::InvalidInstructionEncoding { reason, .. })
            if reason.contains("invalid slot layout")));
        assert!(matches!(execute(module), Err(InterpreterError::InvalidOperand { message })
            if message.contains("invalid slot layout")));
    }
}

#[test]
fn interpreter_rejects_bad_hash_cap_bounds_and_unmapped_entries() {
    let run_probe = |entries: i64, cap: i64, start_probed: i64, target_hash: i64| {
        let mut m = VbcModule::new("probe_neg".into());
        let mut bc = Vec::new();
        encode_instruction(&I::LoadI { dst: Reg(1), value: entries }, &mut bc);
        encode_instruction(&I::LoadI { dst: Reg(2), value: cap }, &mut bc);
        encode_instruction(&I::LoadI { dst: Reg(3), value: start_probed }, &mut bc);
        encode_instruction(&I::LoadI { dst: Reg(4), value: target_hash }, &mut bc);
        encode_instruction(
            &I::MemExtended {
                sub_op: MemSubOpcode::MapProbeHash.to_byte(),
                operands: probe_operands(Reg(0), Reg(1), Reg(2), Reg(3), Reg(4), 32, 16),
            },
            &mut bc,
        );
        encode_instruction(&I::Ret { value: Reg(0) }, &mut bc);
        let name = m.intern_string("main");
        let mut d = FunctionDescriptor::new(name);
        d.id = FunctionId(0);
        d.bytecode_offset = 0;
        d.bytecode_length = bc.len() as u32;
        d.register_count = 8;
        m.bytecode = bc;
        m.add_function(d);
        let mut interp = Interpreter::new(Arc::new(m));
        interp.execute_function(FunctionId(0))
    };

    // Valid empty cap=0 -> -1
    assert_eq!(run_probe(0, 0, 0, 7).unwrap().as_i64(), -1);

    // Invalid target_hash (EMPTY=0, TOMBSTONE=-1)
    assert!(run_probe(0, 0, 0, 0).is_err(), "target_hash=0 must fail");
    assert!(run_probe(0, 0, 0, -1).is_err(), "target_hash=-1 must fail");

    // Invalid cap / start_probed
    assert!(run_probe(0, -4, 0, 7).is_err(), "negative cap must fail");
    assert!(run_probe(0, 0, 1, 7).is_err(), "start_probed > cap must fail");
    assert!(run_probe(0, 0, -1, 7).is_err(), "negative start_probed must fail");
    assert!(run_probe(0x1000, 3, 0, 7).is_err(), "non-power-of-2 cap must fail");

    // Null or unmapped non-zero backing
    assert!(run_probe(0, 4, 0, 7).is_err(), "null entries with cap > 0 must fail");
    assert!(run_probe(0x1000, 4, 0, 7).is_err(), "unmapped entries pointer must fail");
}
