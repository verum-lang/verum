//! Canonical Map bucket move-out (`map_storage_take`) and control-field reset
//! (`map_storage_clear_control`) keep flat slot values and scalar control words
//! coherent across Tier 0 VBC execution and reject unsafe/shape violations.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{Interpreter, InterpreterError};
use verum_vbc::module::FunctionId;

fn compile(owner: &str, source: &str) -> Result<verum_vbc::module::VbcModule, String> {
    let ast = Parser::new(source)
        .parse_module()
        .map_err(|e| format!("{e:?}"))?;
    VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&ast)
        .map_err(|e| format!("{e:?}"))
}

fn find_fn(module: &verum_vbc::module::VbcModule, suffix: &str) -> FunctionId {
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
fn map_storage_take_and_clear_control_round_trip_flat_buckets() {
    let source = r#"
module core.collections.map;

const EMPTY: Int = 0;
const TOMBSTONE: Int = 1;

type Slot<K, V> is {
    key: K,
    value: V,
    hash: Int,
    psl: Int,
};

public type Map<K, V> is {
    entries: *mut Slot<K, V>,
    len: Int,
    cap: Int,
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

    fn bucket_hash(&self, idx: Int) -> Int {
        unsafe {
            let addr = self.entries.offset(idx);
            (*addr).hash
        }
    }

    fn bucket_psl(&self, idx: Int) -> Int {
        unsafe {
            let addr = self.entries.offset(idx);
            (*addr).psl
        }
    }
}

public fn exercise_roundtrip() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 64, 8) };
    let mut m: Map<Int, Int> = Map {
        entries: raw as *mut Slot<Int, Int>,
        len: 0,
        cap: 2,
    };
    // Clear freshly allocated buckets to EMPTY before storing.
    m.clear_bucket(0, EMPTY);
    m.clear_bucket(1, EMPTY);
    let h0_before = m.bucket_hash(0);
    let p0_before = m.bucket_psl(0);

    // Store an occupied slot at index 1 and move it out as a tombstone.
    m.init_bucket(1, Slot { key: 17, value: 42, hash: 99, psl: 3 });
    let taken = m.take_bucket(1, TOMBSTONE);
    let h1_after_take = m.bucket_hash(1);
    let p1_after_take = m.bucket_psl(1);

    // Clear the tombstone back to EMPTY.
    m.clear_bucket(1, EMPTY);
    let h1_after_clear = m.bucket_hash(1);

    // Encode all invariants into one deterministic checksum:
    // h0_before(0) + p0_before(0) + taken.key(17)*1000 + taken.value(42)*10
    // + taken.hash(99) + taken.psl(3)*100000 + h1_after_take(1)*1000000
    // + p1_after_take(0) + h1_after_clear(0)
    h0_before * 10000000
        + p0_before * 10000000
        + h1_after_clear * 10000000
        + p1_after_take * 10000000
        + h1_after_take * 1000000
        + taken.psl * 100000
        + taken.key * 1000
        + taken.value * 10
        + taken.hash
}

public fn exercise_oob_take() -> Int {
    let raw = unsafe { @intrinsic("cbgr_allocate", 64, 8) };
    let mut m: Map<Int, Int> = Map {
        entries: raw as *mut Slot<Int, Int>,
        len: 0,
        cap: 2,
    };
    let s = m.take_bucket(2, TOMBSTONE);
    s.key
}
"#;
    let module = compile("core.collections.map", source).expect("compile Map bucket ops");
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .expect("wire validation must pass without any new opcodes");

    let rt_id = find_fn(&wire, "exercise_roundtrip");
    let result = Interpreter::try_new_validated(Arc::new(wire.clone()))
        .unwrap()
        .execute_function(rt_id)
        .expect("roundtrip executes cleanly");
    assert_eq!(
        result.try_as_i64(),
        Some(1_000_000 + 300_000 + 17_000 + 420 + 99),
        "unexpected roundtrip checksum"
    );

    let oob_id = find_fn(&wire, "exercise_oob_take");
    let err = Interpreter::try_new_validated(Arc::new(wire))
        .unwrap()
        .execute_function(oob_id)
        .expect_err("out-of-bounds take must panic");
    assert!(
        matches!(err, InterpreterError::Panic { .. }),
        "expected panic on out-of-bounds bucket index, got {err:?}"
    );
}

#[test]
fn map_storage_bucket_ops_reject_safe_context_and_non_canonical_tables() {
    let safe_call = r#"
module core.collections.map;
type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
public type Map<K, V> is { entries: *mut Slot<K, V>, len: Int, cap: Int };
implement<K, V> Map<K, V> {
    fn bad_take(&mut self, idx: Int) -> Slot<K, V> {
        @intrinsic("map_storage_take", self, idx, 1)
    }
}
"#;
    assert!(
        compile("core.collections.map", safe_call).is_err(),
        "map_storage_take outside unsafe must fail codegen"
    );

    let wrong_owner = r#"
module example.fake;
type Slot<K, V> is { key: K, value: V, hash: Int, psl: Int };
public type Map<K, V> is { entries: *mut Slot<K, V>, len: Int, cap: Int };
implement<K, V> Map<K, V> {
    fn bad_clear(&mut self, idx: Int) {
        unsafe { @intrinsic("map_storage_clear_control", self, idx, 0); }
    }
}
"#;
    assert!(
        compile("example.fake", wrong_owner).is_err(),
        "map_storage_clear_control on non-canonical Map must fail codegen"
    );
}
