//! Primitive operation results retain their type at ordinary value boundaries.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

#[test]
fn slice_length_keeps_its_type_when_passed_through_a_named_binding() {
    run(
        r#"
        fn accept(count: Int) -> Int { count }
        fn count(bytes: &[Int]) -> Int {
            let length = bytes.len();
            accept(length)
        }
        fn probe() -> Int {
            let bytes = [7, 3, 1];
            count(&bytes)
        }
    "#,
        3,
    );
}

#[test]
fn list_storage_results_keep_their_types_at_value_arguments() {
    run(
        r#"
        fn accept(width: Int, resized: Bool) -> Int {
            if resized { width } else { 0 }
        }
        fn probe() -> Int {
            let mut values: List<Byte> = List<Byte>.new();
            let stride = @intrinsic("list_storage_stride", &values);
            let resized = unsafe { @intrinsic("list_storage_resize", &mut values, 2) };
            accept(stride, resized)
        }
    "#,
        1,
    );
}

#[test]
fn list_storage_result_types_require_exact_registers() {
    use verum_vbc::{
        Instruction, TypeId, TypeRef,
        encoding::encode_reg,
        instruction::{MemSubOpcode as M, Reg},
    };

    for (op, count, ty) in [
        (M::ListStorageStride, 2, TypeId::INT),
        (M::ListStorageResize, 3, TypeId::BOOL),
    ] {
        let result = |operands| {
            Instruction::MemExtended {
                sub_op: op.to_byte(),
                operands,
            }
            .intrinsic_result_type()
        };
        let mut operands = vec![];
        for reg in &[Reg(512), Reg(257), Reg(Reg::MAX)][..count] {
            encode_reg(*reg, &mut operands);
        }
        assert_eq!(result(operands.clone()), Some((Reg(512), TypeRef::Concrete(ty))));
        for end in 0..operands.len() {
            assert_eq!(result(operands[..end].to_vec()), None);
        }
        for slot in 0..count {
            for invalid in [[0x80, 1], [0xc0, 0]] {
                let mut bad = operands.clone();
                bad[2 * slot..2 * slot + 2].copy_from_slice(&invalid);
                assert_eq!(result(bad), None);
            }
        }
        operands.push(0);
        assert_eq!(result(operands), None);
    }

    // These same register layouts can also produce element-dependent results.
    for (op, operands) in [
        (M::ListStorageEmptyLike, vec![0, 1]),
        (M::ListStorageRead, vec![0, 1, 2]),
    ] {
        let instruction = Instruction::MemExtended {
            sub_op: op.to_byte(),
            operands,
        };
        assert_eq!(instruction.intrinsic_result_type(), None);
    }
}

#[test]
fn formatted_text_keeps_its_owner_across_repeated_value_arguments() {
    run(
        r#"
        fn accept(value: Text) -> Int { value.len() }
        fn probe() -> Int {
            let value = f"value={73}";
            let first = accept(value);
            let second = accept(value);
            first + second
        }
    "#,
        16,
    );
}

#[test]
fn a_homonymous_user_method_keeps_its_declared_record_result() {
    run(
        r#"
        type Counter is { value: Int };
        implement Counter {
            fn len(&self) -> Counter { Counter { value: self.value } }
        }
        fn probe() -> Int {
            let source = Counter { value: 73 };
            let mut obtained = source.len();
            let copy = obtained;
            obtained.value = 0;
            copy.value
        }
    "#,
        73,
    );
}

#[test]
fn extended_result_authority_requires_complete_operands() {
    use verum_common::List;
    use verum_vbc::{
        Instruction, TypeId, TypeRef,
        instruction::{CbgrSubOpcode, Reg},
    };
    let mut operands = List::<u8>::new().into();
    verum_vbc::encoding::encode_reg(Reg(512), &mut operands);
    verum_vbc::encoding::encode_reg(Reg(257), &mut operands);
    let operation = |operands| Instruction::CbgrExtended {
        sub_op: CbgrSubOpcode::SliceLen as u8,
        operands,
    };
    assert_eq!(
        operation(operands.clone()).intrinsic_result_type(),
        Some((Reg(512), TypeRef::Concrete(TypeId::I64)))
    );
    for end in 0..operands.len() {
        assert!(
            operation(operands[..end].to_vec())
                .intrinsic_result_type()
                .is_none()
        );
    }
    operands.push(0);
    assert!(operation(operands).intrinsic_result_type().is_none());
}

#[test]
fn checked_arithmetic_intrinsics_retain_maybe_declarations_across_match() {
    run(
        r#"
        type Maybe<T> is None | Some(T);
        type CheckedResult<T> is Ok(T) | Overflow;

        fn checked_add(a: Int64, b: Int64) -> CheckedResult<Int64> {
            match @intrinsic("llvm.sadd.with.overflow.i64", a, b) {
                Maybe.Some(value) => CheckedResult.Ok(value),
                Maybe.None => CheckedResult.Overflow,
            }
        }

        fn checked_sub(a: Int64, b: Int64) -> CheckedResult<Int64> {
            match @intrinsic("llvm.ssub.with.overflow.i64", a, b) {
                Maybe.Some(value) => CheckedResult.Ok(value),
                Maybe.None => CheckedResult.Overflow,
            }
        }

        fn checked_mul(a: Int64, b: Int64) -> CheckedResult<Int64> {
            match @intrinsic("llvm.smul.with.overflow.i64", a, b) {
                Maybe.Some(value) => CheckedResult.Ok(value),
                Maybe.None => CheckedResult.Overflow,
            }
        }

        fn checked_add_u(a: UInt64, b: UInt64) -> CheckedResult<UInt64> {
            match @intrinsic("checked_add_u64", a, b) {
                Maybe.Some(value) => CheckedResult.Ok(value),
                Maybe.None => CheckedResult.Overflow,
            }
        }

        fn checked_add_i32(a: Int32, b: Int32) -> CheckedResult<Int32> {
            let sum: Int64 = (a as Int64) + (b as Int64);
            if sum < (Int32.MIN as Int64) || sum > (Int32.MAX as Int64) {
                CheckedResult.Overflow
            } else {
                CheckedResult.Ok(sum as Int32)
            }
        }

        fn checked_mul_i32(a: Int32, b: Int32) -> CheckedResult<Int32> {
            let prod: Int64 = (a as Int64) * (b as Int64);
            if prod < (Int32.MIN as Int64) || prod > (Int32.MAX as Int64) {
                CheckedResult.Overflow
            } else {
                CheckedResult.Ok(prod as Int32)
            }
        }

        fn checked_add_u32(a: UInt32, b: UInt32) -> CheckedResult<UInt32> {
            let sum: UInt64 = (a as UInt64) + (b as UInt64);
            if sum > (UInt32.MAX as UInt64) {
                CheckedResult.Overflow
            } else {
                CheckedResult.Ok(sum as UInt32)
            }
        }

        fn probe() -> Int {
            let s1 = match checked_add(100_i64, 200_i64) {
                CheckedResult.Ok(v) => v,
                CheckedResult.Overflow => -1,
            };
            let s2 = match checked_add(9223372036854775807_i64, 1_i64) {
                CheckedResult.Ok(_) => -10,
                CheckedResult.Overflow => 1,
            };
            let s3 = match checked_sub(300_i64, 100_i64) {
                CheckedResult.Ok(v) => v,
                CheckedResult.Overflow => -1,
            };
            let s4 = match checked_mul(20_i64, 3_i64) {
                CheckedResult.Ok(v) => v,
                CheckedResult.Overflow => -1,
            };
            let u1 = match checked_add_u(0x7FFFFFFFFFFFFFFF_u64, 1_u64) {
                CheckedResult.Ok(v) => if v == 0x8000000000000000_u64 { 1 } else { -100 },
                CheckedResult.Overflow => -200,
            };
            let u2 = match checked_add_u(0xFFFFFFFFFFFFFFFF_u64, 1_u64) {
                CheckedResult.Ok(_) => -300,
                CheckedResult.Overflow => 1,
            };
            let i32_ok = match checked_add_i32(10_i32, 20_i32) {
                CheckedResult.Ok(v) => v as Int,
                CheckedResult.Overflow => -400,
            };
            let i32_ovf = match checked_add_i32(Int32.MAX, 1_i32) {
                CheckedResult.Ok(_) => -500,
                CheckedResult.Overflow => 1,
            };
            let i32_mul_ovf = match checked_mul_i32(Int32.MIN, Int32.MIN) {
                CheckedResult.Ok(_) => -600,
                CheckedResult.Overflow => 1,
            };
            let u32_ovf = match checked_add_u32(UInt32.MAX, 1_u32) {
                CheckedResult.Ok(_) => -700,
                CheckedResult.Overflow => 1,
            };
            s1 + s2 + s3 + s4 + u1 + u2 + i32_ok + i32_ovf + i32_mul_ovf + u32_ovf
        }
    "#,
        596,
    );
}

#[test]
fn target_and_type_query_intrinsics_retain_declarations_in_record_fields() {
    use std::sync::Arc;
    use verum_vbc::target::TargetCapabilities;

    let source = r#"
        type CpuInfo is {
            has_sse2: Bool,
            has_neon: Bool,
            has_atomic_u64: Bool,
            word_size: Int,
            word_id: UInt64,
            word_name: Text,
            word_drops: Bool,
        };

        fn detect() -> CpuInfo {
            let has_sse2 = @intrinsic("target_has_feature", "sse2");
            let has_neon = @intrinsic("target_has_feature", "neon");
            let has_atomic_u64 = @intrinsic("target_has_atomic", UInt64);
            let word_size = @intrinsic("size_of", UInt64);
            let word_id = @intrinsic("type_id", UInt64);
            let word_name = @intrinsic("type_name", UInt64);
            let word_drops = @intrinsic("needs_drop", UInt64);
            CpuInfo {
                has_sse2,
                has_neon,
                has_atomic_u64,
                word_size,
                word_id,
                word_name,
                word_drops,
            }
        }

        fn probe() -> Int {
            let info = detect();
            let a = if info.has_sse2 { 1 } else { 0 };
            let b = if info.has_neon { 10 } else { 0 };
            let c = if info.has_atomic_u64 { 100 } else { 0 };
            let d = if info.word_drops { 1000 } else { 0 };
            let e = if info.word_id != 0_u64 { 2 } else { 0 };
            a + b + c + d + e + info.word_size + info.word_name.len()
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    for unit in [false, true] {
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("primitive_result"));
        let module = if unit {
            compiler.collect_unit_declarations(&[&ast]).unwrap();
            compiler
                .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                .unwrap();
            compiler.finalize_module_from_state().unwrap()
        } else {
            compiler.compile_module(&ast).unwrap()
        };
        let wire = verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&module).unwrap(),
        )
        .unwrap();
        let mut facts = TargetCapabilities {
            triple: "test-unknown-none".into(),
            max_atomic_bits: 64,
            layout: verum_vbc::target_layout::TargetLayout::VBC,
            features: Default::default(),
        };
        facts.features.insert("neon".into(), true);
        let target = Arc::new(facts);
        for module in [module, wire] {
            verum_vbc::validate::validate_module(&module).unwrap();
            let probe = module
                .find_function_by_name("primitive_result.probe")
                .unwrap();
            let mut vm = Interpreter::new(module.into());
            vm.state.config.target_capabilities = Some(target.clone());
            let result = vm.execute_function(probe).unwrap();
            // has_sse2(0) + has_neon(10) + has_atomic_u64(100) + word_drops(0) + word_id(2) + size(8) + "UInt64".len()(6) = 126
            assert_eq!(result.try_as_i64(), Some(126), "unit={unit}");
        }
    }
}

#[test]
fn checked_unsigned_opcode_requires_complete_operands_and_generic_signed_opcode_stays_untyped() {
    use verum_vbc::{
        Instruction, TypeId, TypeRef,
        instruction::{ArithSubOpcode, Reg},
    };
    let mut operands = Vec::new();
    verum_vbc::encoding::encode_reg(Reg(300), &mut operands);
    verum_vbc::encoding::encode_reg(Reg(1), &mut operands);
    verum_vbc::encoding::encode_reg(Reg(2), &mut operands);

    for sub_op in [
        ArithSubOpcode::CheckedAddU,
        ArithSubOpcode::CheckedSubU,
        ArithSubOpcode::CheckedMulU,
    ] {
        let operation = |operands| Instruction::ArithExtended {
            sub_op: sub_op as u8,
            operands,
        };
        assert_eq!(
            operation(operands.clone()).intrinsic_result_type(),
            Some((
                Reg(300),
                TypeRef::Instantiated {
                    base: TypeId::MAYBE,
                    args: vec![TypeRef::Concrete(TypeId::U64)],
                }
            ))
        );
        for end in 0..operands.len() {
            assert!(operation(operands[..end].to_vec()).intrinsic_result_type().is_none());
        }
        let mut extra = operands.clone();
        extra.push(0);
        assert!(operation(extra).intrinsic_result_type().is_none());
    }

    // Negative control: CheckedAddI is shared by generic checked_add<T> and
    // therefore must NOT fabricate a concrete Int64 declaration at opcode level.
    let signed_op = Instruction::ArithExtended {
        sub_op: ArithSubOpcode::CheckedAddI as u8,
        operands,
    };
    assert!(signed_op.intrinsic_result_type().is_none());

    // Negative control: unregistered @intrinsic fails closed at value-copy boundary.
    let bad = r#"
        type Maybe<T> is None | Some(T);
        type CheckedResult<T> is Ok(T) | Overflow;
        fn broken(a: Int64, b: Int64) -> CheckedResult<Int64> {
            match @intrinsic("llvm.nonexistent.overflow.i64", a, b) {
                Maybe.Some(value) => CheckedResult.Ok(value),
                Maybe.None => CheckedResult.Overflow,
            }
        }
    "#;
    let ast = Parser::new(bad).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("primitive_result"));
    assert!(compiler.compile_module(&ast).is_err());
}

fn run(source: &str, expected: i64) {
    let ast = Parser::new(source).parse_module().unwrap();
    for unit in [false, true] {
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("primitive_result"));
        let module = if unit {
            compiler.collect_unit_declarations(&[&ast]).unwrap();
            compiler
                .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                .unwrap();
            compiler.finalize_module_from_state().unwrap()
        } else {
            compiler.compile_module(&ast).unwrap()
        };
        let wire = verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&module).unwrap(),
        )
        .unwrap();
        for module in [module, wire] {
            verum_vbc::validate::validate_module(&module).unwrap();
            let probe = module
                .find_function_by_name("primitive_result.probe")
                .unwrap();
            let result = Interpreter::new(module.into())
                .execute_function(probe)
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(expected), "unit={unit}");
        }
    }
}
