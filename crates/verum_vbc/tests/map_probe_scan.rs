//! T7029. One four-slot table layout, three result conventions. Execute the
//! wire instructions directly so method selection cannot bypass the probes.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Value, VbcModule,
    bytecode::encode_instruction,
    encoding::encode_varint,
    instruction::{MemSubOpcode, Reg},
    interpreter::{Interpreter, InterpreterResult},
    types::TypeId,
};

fn scan(
    kind: Option<TypeId>,
    keys: [Value; 4],
    hashes: [Value; 4],
    query: Value,
) -> impl FnMut(i64, i64) -> InterpreterResult<i64> {
    let mut m = VbcModule::new("scan".into());
    let mut f = FunctionDescriptor::new(m.intern_string("scan"));
    // r5 <- (entries, capacity, starting distance, target hash [, key]).
    let (op, operands) = if let Some(key) = kind {
        let mut bytes = vec![5, 0, 1, 2, 3, 4, 32, 16, 0, 0];
        encode_varint(u64::from(key.0), &mut bytes);
        (MemSubOpcode::MapProbeKey, bytes)
    } else {
        (MemSubOpcode::MapProbeHash, vec![5, 0, 1, 2, 3, 32, 16])
    };
    encode_instruction(
        &Instruction::MemExtended {
            sub_op: op.to_byte(),
            operands,
        },
        &mut m.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(5) }, &mut m.bytecode);
    f.register_count = 6;
    f.bytecode_length = m.bytecode.len() as u32;
    f.id = FunctionId(0);
    m.add_function(f);
    m.header.function_table_count = 1;
    m.header.bytecode_size = m.bytecode.len() as u32;

    let mut vm = Interpreter::try_new_validated(m.into()).unwrap();
    let table = vm.state.heap.alloc(TypeId::U8, 4 * 32).unwrap();
    let slots = table.data_ptr().cast::<[Value; 4]>();
    for i in 0..4 {
        // SAFETY: four aligned, newly allocated 32-byte slots. Every word
        // is initialized before entry and the VM owns the table throughout.
        unsafe {
            slots
                .add(i)
                .write([keys[i], Value::unit(), hashes[i], Value::from_i64(0)])
        };
    }
    let entries = Value::from_ptr(table.data_ptr());
    move |start, capacity| {
        let args = [
            entries,
            Value::from_i64(capacity),
            Value::from_i64(start),
            Value::from_i64(7),
            query,
        ];
        vm.execute_function_with_args(FunctionId(0), &args)
            .map(|value| value.try_as_i64().expect("integer probe result"))
    }
}

#[test]
fn wrapped_resume_keeps_distance_index_and_deferred_equality_distinct() {
    // Hash 7 visits slots 3, 0, 1, 2. All four hashes collide. Resume at
    // distance 1, reject the wrong key at slot 0, then return slot 1.
    let hashes = [Value::from_i64(7); 4];
    let a = Value::from_i64(11);
    let b = Value::from_i64(22);
    let mut distance = scan(None, [a, b, a, a], hashes, b);
    // Float uses the ordinary Eq path, even when the two values are identical.
    let k = Value::from_f64(3.5);
    let mut candidate = scan(Some(TypeId::FLOAT), [k; 4], hashes, k);
    for start in 0..4 {
        assert_eq!(distance(start, 4).unwrap(), start);
        assert_eq!(candidate(start, 4).unwrap(), -(start + 2));
    }
    assert_eq!(distance(4, 4).unwrap(), -1);
    assert_eq!(candidate(4, 4).unwrap(), -1);

    for (kind, other, wanted) in [
        (TypeId::INT, a, b),
        (
            TypeId::BOOL,
            Value::from_bool(false),
            Value::from_bool(true),
        ),
        (TypeId::CHAR, Value::from_char('a'), Value::from_char('b')),
        (
            TypeId::TEXT,
            Value::from_small_string("a").unwrap(),
            Value::from_small_string("b").unwrap(),
        ),
    ] {
        let mut index = scan(Some(kind), [other, wanted, other, other], hashes, wanted);
        for (start, expected) in [(0, 1), (1, 1), (2, 1), (3, -1), (4, -1)] {
            assert_eq!(index(start, 4).unwrap(), expected, "{kind:?} at {start}");
        }
        let mut miss = scan(Some(kind), [other; 4], hashes, wanted);
        assert_eq!(miss(0, 4).unwrap(), -1);
    }
}

#[test]
fn empty_stops_before_later_hits_and_bad_hashes_but_never_waives_backing_checks() {
    let hashes = [
        Value::from_i64(0),
        Value::from_i64(7),
        Value::unit(),
        Value::from_i64(-1),
    ];
    for (kind, key, hit) in [
        (None, Value::from_i64(11), 2),
        (Some(TypeId::INT), Value::from_i64(11), 1),
        (Some(TypeId::FLOAT), Value::from_f64(3.5), -4),
    ] {
        let mut probe = scan(kind, [key; 4], hashes, key);
        assert_eq!(probe(0, 0).unwrap(), -1);
        assert_eq!(probe(0, 4).unwrap(), -1); // Tombstone then empty.
        assert_eq!(probe(2, 4).unwrap(), hit); // Do not read the next hash.
        assert!(
            probe(3, 4)
                .unwrap_err()
                .to_string()
                .contains("non-Int slot hash")
        );
        // Even an exhausted cursor requires coverage of the entire table.
        assert!(
            probe(8, 8)
                .unwrap_err()
                .to_string()
                .contains("no live backing")
        );
        assert_eq!(probe(2, 4).unwrap(), hit);
    }
}
