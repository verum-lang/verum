//! A carrier is immutable once published, including across reset and eviction.
use super::InterpreterState;
use crate::{VbcModule, value::Value};

#[test]
fn reject_a_slot_that_resolves_to_another_payload() {
    let mut state = InterpreterState::new(VbcModule::new("test".into()).into());
    let wrong = Value::from_i64(i64::MIN);
    state.word_results.insert(i64::MAX, wrong);
    let corrected = state.wide_word(i64::MAX).unwrap();
    assert_eq!(corrected.try_as_i64(), Some(i64::MAX));
    assert_eq!(wrong.try_as_i64(), Some(i64::MIN));
    assert_eq!(state.wide_word(i64::MAX).unwrap().bits(), corrected.bits());
    state.reset();
    assert!(state.word_results.is_empty());
    assert_ne!(state.wide_word(i64::MAX).unwrap().bits(), corrected.bits());
    assert_eq!(corrected.try_as_i64(), Some(i64::MAX));
}

#[test]
fn saturated_index_never_overwrites_a_published_word_or_confuses_high_bits() {
    let mut state = InterpreterState::new(VbcModule::new("test".into()).into());
    let first = state.wide_word(i64::MIN).unwrap();
    for i in 1..=2048 {
        let n = i64::MIN | (i << 48);
        assert_eq!(state.wide_word(n).unwrap().try_as_i64(), Some(n));
    }
    assert_eq!(state.word_results.len(), 1024);
    assert_eq!(state.wide_word(i64::MIN).unwrap().bits(), first.bits());
    assert_eq!(first.try_as_i64(), Some(i64::MIN));
}

#[test]
fn exhausted_word_table_preserves_hits_and_does_not_publish_failed_replacements() {
    use crate::{interpreter::InterpreterError, value::BoxedIntegerCapacityGuard};
    let mut state = InterpreterState::new(VbcModule::new("exhaustion".into()).into());
    let issued = state.wide_word(i64::MIN).unwrap();
    state.word_results.insert(i64::MAX, issued);
    {
        let _limit = BoxedIntegerCapacityGuard::with_max_entries(0, 0);
        // A cached hit must not consume a new slot. Both a miss and a stale
        // cache entry need a fresh representation before publication.
        assert_eq!(state.wide_word(i64::MIN).unwrap().bits(), issued.bits());
        for word in [i64::MAX - 1, i64::MAX] {
            assert!(matches!(
                state.wide_word(word),
                Err(InterpreterError::OutOfMemory { .. })
            ));
        }
        assert_eq!(state.word_results.len(), 2);
        assert_eq!(state.word_results[&i64::MAX].bits(), issued.bits());
        assert_eq!(issued.try_as_i64(), Some(i64::MIN));
    }
    let replacement = state.wide_word(i64::MAX).unwrap();
    assert_eq!(replacement.try_as_i64(), Some(i64::MAX));
    assert_eq!(state.word_results[&i64::MAX].bits(), replacement.bits());
    assert_eq!(issued.try_as_i64(), Some(i64::MIN));
}

#[test]
fn text_fxhash_shares_words_across_opcode_and_declared_call_without_caching_the_text() {
    use crate::{
        bytecode::encode_instruction,
        instruction::{Instruction as I, Reg, RegRange, TextSubOpcode},
        interpreter::{Interpreter, InterpreterError},
        module::{FunctionDescriptor, FunctionId, ParamDescriptor},
        types::{CbgrTier, Mutability, TypeId, TypeRef},
        value::{BoxedIntegerCapacityGuard, MAX_SMALL_INT, MIN_SMALL_INT, ValueTableUsage},
    };
    const OP: FunctionId = FunctionId(0);
    const CALL: FunctionId = FunctionId(1);
    const TARGET: FunctionId = FunctionId(2);
    const DST: Reg = Reg(2);
    let mut m = VbcModule::new("word_results".into());
    let text = TypeRef::Concrete(TypeId::TEXT);
    for (id, name, operation) in [
        (
            OP,
            "via_opcode",
            I::TextExtended {
                sub_op: TextSubOpcode::FxHash as u8,
                operands: vec![2, 1],
            },
        ),
        (
            CALL,
            "via_call",
            I::Call {
                dst: DST,
                func_id: TARGET.0,
                args: RegRange::new(Reg(1), 1),
            },
        ),
    ] {
        let mut entry = FunctionDescriptor::new(m.intern_string(name));
        entry.id = id;
        entry.register_count = 3;
        entry.params.push(ParamDescriptor {
            name: m.intern_string("s"),
            type_ref: text.clone(),
            ..Default::default()
        });
        entry.return_type = TypeRef::Concrete(TypeId::INT);
        entry.bytecode_offset = m.bytecode.len() as u32;
        for op in [
            I::Ref {
                dst: Reg(1),
                src: Reg(0),
            },
            I::LoadI {
                dst: DST,
                value: -7,
            },
            operation,
            I::Ret { value: DST },
        ] {
            encode_instruction(&op, &mut m.bytecode);
        }
        entry.bytecode_length = m.bytecode.len() as u32 - entry.bytecode_offset;
        assert_eq!(m.add_function(entry), id);
    }
    let mut target = FunctionDescriptor::new(m.intern_string("declared_alias"));
    target.id = TARGET;
    target.register_count = 1;
    target.intrinsic_name = Some(m.intern_string("text_fxhash"));
    target.has_source_body = false;
    target.return_type = TypeRef::Concrete(TypeId::INT);
    target.params.push(ParamDescriptor {
        name: m.intern_string("input"),
        type_ref: TypeRef::reference(text, Mutability::Immutable, CbgrTier::Tier0),
        ..Default::default()
    });
    assert_eq!(m.add_function(target), TARGET);
    m.header.function_table_count = 3;

    let word = |byte: u8| i64::from(byte).wrapping_mul(0x517c_c1b7_2722_0a95);
    let [a, b, c] = [b'A', b'B', b'C'].map(word);
    assert!(
        a < MIN_SMALL_INT && b > MAX_SMALL_INT && !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&c)
    );
    let entries = || ValueTableUsage::current_thread().boxed_i64.entries;
    for (first, second) in [(OP, CALL), (CALL, OP)] {
        let mut vm = Interpreter::try_new_validated(m.clone().into()).unwrap();
        // A leading zero leaves the initial zero accumulator unchanged.
        // These two distinct inputs must therefore share the result word.
        let small = vm.alloc_string("A").unwrap();
        let heap = vm.alloc_string("\0A").unwrap();
        assert!(small.is_small_string() && !heap.is_small_string());
        let different = vm.alloc_string("B").unwrap();
        let missing = vm.alloc_string("C").unwrap();
        let empty = vm.alloc_string("").unwrap();
        let before = entries();
        let original = vm.execute_function_with_args(first, &[small]).unwrap();
        let changed = vm.execute_function_with_args(second, &[different]).unwrap();
        assert_eq!(original.try_as_i64(), Some(a));
        assert_eq!(changed.try_as_i64(), Some(b));
        assert_ne!(original.bits(), changed.bits());
        assert_eq!(vm.state.word_results[&a].bits(), original.bits());
        assert_eq!(vm.state.word_results[&b].bits(), changed.bits());
        assert_eq!(entries(), before + 2);

        let _limit = BoxedIntegerCapacityGuard::with_max_entries(0, 0);
        for path in [second, first, second, first] {
            for (input, expected) in [(heap, original), (different, changed), (small, original)] {
                let got = vm.execute_function_with_args(path, &[input]).unwrap();
                assert_eq!(got.bits(), expected.bits());
            }
            let zero = vm.execute_function_with_args(path, &[empty]).unwrap();
            assert!(zero.is_inline_int());
            assert_eq!(zero.try_as_i64(), Some(0));
        }
        // A miss must not change the destination, the cache or earlier results.
        assert!(matches!(
            vm.execute_function_with_args(first, &[missing]),
            Err(InterpreterError::OutOfMemory { .. })
        ));
        assert_eq!(vm.state.get_reg(DST).try_as_i64(), Some(-7));
        assert_eq!(vm.state.word_results.len(), 2);
        assert!(!vm.state.word_results.contains_key(&c));
        assert_eq!(vm.state.word_results[&a].bits(), original.bits());
        assert_eq!(vm.state.word_results[&b].bits(), changed.bits());
        assert_eq!(entries(), before + 2);
    }
}
