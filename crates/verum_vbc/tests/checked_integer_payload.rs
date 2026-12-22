//! Integer tags are not proof that their side-table payload exists.
use verum_vbc::{
    Instruction, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions,
    interpreter::{Interpreter, InterpreterError},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor},
    unicode_category,
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

fn absent_words() -> [Value; 2] {
    // Keep each actual producer's width marker; choose an unused 44-bit index.
    let unavailable = (1_u64 << 44) - 1;
    [
        Value::from_i64(i64::MAX),
        Value::from_i128_raw(1_u128 << 100),
    ]
    .map(|value| Value::from_bits(value.bits() | unavailable))
}

#[test]
fn checked_integer_projection_preserves_real_low_words_only() {
    for value in [
        i64::MIN,
        MIN_SMALL_INT - 1,
        MIN_SMALL_INT,
        -1,
        0,
        1,
        MAX_SMALL_INT,
        MAX_SMALL_INT + 1,
        i64::MAX,
    ] {
        let word = Value::from_i64(value);
        assert_eq!(
            word.is_inline_int(),
            (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&value)
        );
        assert_eq!(word.try_as_i64(), Some(value));
    }
    for bits in [0, 1_u128 << 64, u128::MAX] {
        assert_eq!(Value::from_i128_raw(bits).try_as_i64(), Some(bits as i64));
    }
    for word in absent_words() {
        assert!(word.is_int());
        assert_eq!(word.try_as_i64(), None);
    }
    assert_eq!(Value::from_bool(false).try_as_i64(), None);
}

#[test]
fn missing_boxed_payload_is_not_the_nul_character() {
    let mut image = VbcModule::new("checked_projection".into());
    let mut entry = FunctionDescriptor::new(image.intern_string("category"));
    entry.id = FunctionId(0);
    entry.register_count = 2;
    entry.params.push(ParamDescriptor {
        name: image.intern_string("scalar"),
        type_ref: TypeRef::Concrete(TypeId::CHAR),
        ..Default::default()
    });
    entry.return_type = TypeRef::Concrete(TypeId::U8);
    encode_instructions(
        &[
            unicode_category::instruction(Reg(1), Reg(0)),
            Instruction::Ret { value: Reg(1) },
        ],
        &mut image.bytecode,
    );
    entry.bytecode_length = image.bytecode.len() as u32;
    image.add_function(entry);
    image.header.function_table_count = 1;
    let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
    let mut category = |word| vm.execute_function_with_args(FunctionId(0), &[word]);
    let nul = category(Value::from_char('\0')).unwrap();
    assert_eq!(
        nul.try_as_i64(),
        Some(i64::from(unicode_category::code('\0')))
    );
    for word in absent_words() {
        let error = category(word).unwrap_err();
        assert!(
            matches!(&error, InterpreterError::InvalidBytecode { message, .. }
            if message.contains("requires a valid Char")),
            "{error:?}"
        );
    }
}
