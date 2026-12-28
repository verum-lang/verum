#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
    value::{Value, ValueTableUsage},
};

const PROGRAM: &str = r#"
    module application;
    @intrinsic("fxhash_bytes") fn fold(seed: Int, input: &[Byte]) -> Int;
    fn update(seed: Int, input: &[Byte]) -> Int { fold(seed, input) }
    fn direct(seed: Int, input: &[Byte]) -> Int { @intrinsic("fxhash_bytes", seed, input) }
    fn masked(seed: Int, input: &[Byte], mask: Int) -> Int { fold(seed, input) & mask }
    fn fxhash_bytes(a: Int, b: Int) -> Int { a - b }
    fn ordinary() -> Int { fxhash_bytes(12, 3) }
"#;

fn reference(seed: i64, input: &[u8]) -> i64 {
    input.iter().fold(seed as u64, |acc, &byte| {
        (acc.rotate_left(5) ^ u64::from(byte)).wrapping_mul(0x517cc1b727220a95)
    }) as i64
}

#[test]
fn repeated_hashes_and_masks_reuse_words_across_calls_without_caching_the_input() {
    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    let source = VbcCodegen::new().compile_module(&ast).unwrap();
    let module = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    let entry = module.find_function_by_name("application.masked").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    let input = [b"first".as_slice(), b"other".as_slice()];
    let buffers =
        input.map(|s| Value::from_ptr(vm.state.heap.alloc_byte_literal(s).unwrap().as_ptr()));
    let mask = Value::from_i64(i64::MAX);
    let before = ValueTableUsage::current_thread().boxed_i64.entries;
    let mut warmed = 0;
    for pass in 0..64 {
        for i in 0..2 {
            let args = [Value::from_i64(13), buffers[i], mask];
            let result = vm.execute_function_with_args(entry, &args).unwrap();
            assert_eq!(
                result.try_as_i64(),
                Some(reference(13, input[i]) & i64::MAX)
            );
        }
        let issued = ValueTableUsage::current_thread().boxed_i64.entries - before;
        if pass == 0 {
            assert!((2..=4).contains(&issued));
            warmed = issued;
        }
        assert_eq!(issued, warmed);
    }
}

#[test]
fn seed_order_all_bytes_and_read_only_views_survive_round_trip() {
    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    let source = VbcCodegen::new().compile_module(&ast).unwrap();
    let reopened = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, reopened] {
        let ordinary = module
            .find_function_by_name("application.ordinary")
            .unwrap();
        let entries = [
            "application.update",
            "application.direct",
            "application.fold",
        ]
        .map(|name| module.find_function_by_name(name).unwrap());
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(ordinary).unwrap().try_as_i64(), Some(9));
        let long = [0xff, 0, 0x80, 1, 127].repeat(200_001);
        for entry in entries {
            for input in [&[][..], &[0], &[0xff, 0x80, 0, 1], long.as_slice()] {
                let obj = vm.state.heap.alloc_byte_literal(input).unwrap();
                for seed in [0, i64::MIN, 87] {
                    let args = [Value::from_i64(seed), Value::from_ptr(obj.as_ptr())];
                    let before = ValueTableUsage::current_thread().boxed_i64.entries;
                    let result = vm.execute_function_with_args(entry, &args).unwrap();
                    let after = ValueTableUsage::current_thread().boxed_i64.entries;
                    assert!(after - before <= 1, "intermediate states escaped");
                    assert_eq!(result.try_as_i64(), Some(reference(seed, input)));
                }
            }
        }
    }
}

#[test]
fn wrong_carriers_and_truncated_backing_cannot_produce_an_answer() {
    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let entry = module.find_function_by_name("application.update").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    let obj = vm.state.heap.alloc_byte_literal(&[1, 2, 3]).unwrap();
    let data = obj.data_ptr().wrapping_add(16);
    let view = vm
        .state
        .heap
        .alloc_byte_slice(data.wrapping_add(1), 2)
        .unwrap();
    let valid = Value::from_ptr(view.as_ptr());
    let bad = vm
        .state
        .heap
        .alloc_byte_slice(data.wrapping_add(1), 3)
        .unwrap();
    let seed = Value::from_i64(123);
    let result = vm
        .execute_function_with_args(entry, &[seed, valid])
        .unwrap();
    assert_eq!(result.try_as_i64(), Some(reference(123, &[2, 3])));
    for args in [
        [Value::from_bool(false), valid],
        [seed, Value::unit()],
        [seed, Value::from_ptr(bad.as_ptr())],
    ] {
        assert!(vm.execute_function_with_args(entry, &args).is_err());
    }
}

#[test]
fn a_wrong_signature_fails_at_the_declaration() {
    for bad in [
        "fn fold(a: Bool, b: &[Byte]) -> Int;",
        "fn fold(a: Int, b: &[Int]) -> Int;",
        "fn fold(a: Int, b: &mut [Byte]) -> Int;",
        "fn fold(a: Int, b: &[Byte]) -> Bool;",
        "fn fold(a: Int) -> Int;",
    ] {
        let source = format!(r#"@intrinsic("fxhash_bytes") {bad}"#);
        let error = VbcCodegen::new()
            .compile_module(&Parser::new(&source).parse_module().unwrap())
            .unwrap_err();
        assert!(
            error.span.is_some() && error.to_string().contains("requires ("),
            "{error}"
        );
    }
}

#[test]
fn register_envelope_is_identical_to_native_for_aliases_and_bad_operands() {
    use verum_vbc::bytecode::encode_instruction;
    use verum_vbc::instruction::{ArithSubOpcode, Instruction, Reg};
    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    for (operands, success) in [
        (&[0, 0, 1][..], true),
        (&[1, 0, 1], true),
        (&[0x81, 0x2c, 0, 1], true),
        (&[0x80, 0, 0, 1], false),
        (&[0, 0x80, 0, 1], false),
        (&[0, 0, 0x80, 1], false),
        (&[0, 0, 1, 0], false),
        (&[0x81, 0x2d, 0, 1], false),
        (&[0, 0, 0x80], false),
    ] {
        let mut module = VbcCodegen::new().compile_module(&ast).unwrap();
        let entry = module.find_function_by_name("application.fold").unwrap();
        let start = module.bytecode.len();
        let op = Instruction::ArithExtended {
            sub_op: ArithSubOpcode::FxHashBytes as u8,
            operands: operands.to_vec(),
        };
        let ret = Instruction::Ret {
            value: Reg(if operands[0] == 0x81 {
                300
            } else {
                operands[0] as u16
            }),
        };
        for instruction in [op, ret] {
            encode_instruction(&instruction, &mut module.bytecode);
        }
        let f = &mut module.functions[entry.0 as usize];
        f.bytecode_offset = start as u32;
        f.bytecode_length = (module.bytecode.len() - start) as u32;
        f.register_count = 301;
        f.instructions = None;
        let mut vm = Interpreter::new(module.into());
        let obj = vm.state.heap.alloc_byte_literal(b"abc").unwrap();
        let args = [Value::from_i64(-7), Value::from_ptr(obj.as_ptr())];
        let actual = vm.execute_function_with_args(entry, &args);
        if success {
            assert_eq!(actual.unwrap().try_as_i64(), Some(reference(-7, b"abc")));
        } else {
            assert!(actual.is_err(), "{operands:?}");
        }
    }
}

#[test]
fn list_method_slices_preserve_read_rights_and_expire_when_the_backing_changes() {
    use verum_vbc::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, RegRange, TypeId,
        bytecode::encode_instruction,
        interpreter::{CbgrViolationKind, InterpreterError},
        module::ParamDescriptor,
    };

    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    let mut module = VbcCodegen::new().compile_module(&ast).unwrap();
    let fold = module.find_function_by_name("application.fold").unwrap();
    let shared = module.intern_string("as_slice");
    let exclusive = module.intern_string("as_mut_slice");
    let mut function = |name: &str, arity: usize, body: &[I]| {
        let name = module.intern_string(name);
        let start = module.bytecode.len();
        for op in body {
            encode_instruction(op, &mut module.bytecode);
        }
        module.add_function(FunctionDescriptor {
            id: FunctionId(module.functions.len() as u32),
            name,
            params: (0..arity).map(|_| ParamDescriptor::default()).collect(),
            register_count: 3,
            bytecode_offset: start as u32,
            bytecode_length: (module.bytecode.len() - start) as u32,
            ..Default::default()
        })
    };
    // Use an unqualified CallM so that no declared List body supplies the view.
    let borrow = |receiver, method_id| I::CallM {
        dst: Reg(2),
        receiver,
        method_id,
        args: RegRange::new(Reg(0), 0),
    };
    let read_ref = I::Ref {
        dst: Reg(1),
        src: Reg(0),
    };
    let view = function(
        "view",
        1,
        &[borrow(Reg(0), shared.0), I::Ret { value: Reg(2) }],
    );
    let mutable = function(
        "mutable",
        1,
        &[borrow(Reg(0), exclusive.0), I::Ret { value: Reg(2) }],
    );
    let upgrade = function(
        "upgrade",
        1,
        &[
            read_ref,
            borrow(Reg(1), exclusive.0),
            I::Ret { value: Reg(2) },
        ],
    );
    let store = function(
        "store",
        3,
        &[
            I::SetE {
                arr: Reg(0),
                idx: Reg(1),
                value: Reg(2),
            },
            I::Ret { value: Reg(2) },
        ],
    );
    let grow = function(
        "grow",
        2,
        &[
            I::ListPush {
                list: Reg(0),
                val: Reg(1),
            },
            I::Ret { value: Reg(0) },
        ],
    );
    for kind in [TypeId::LIST, TypeId::BYTE_LIST] {
        let mut vm = Interpreter::new(module.clone().into());
        let bytes = [0u8, 255, 7];
        let width = kind.list_storage_stride().unwrap() as usize;
        let backing = vm
            .state
            .heap
            .alloc_with_init(kind, bytes.len() * width, |data| {
                if width == 1 {
                    data.copy_from_slice(&bytes);
                } else {
                    for (slot, n) in data.chunks_exact_mut(width).zip(bytes) {
                        slot.copy_from_slice(
                            &Value::from_i64(i64::from(n)).to_bits().to_ne_bytes(),
                        );
                    }
                }
            })
            .unwrap();
        let len = Value::from_i64(bytes.len() as i64);
        let fields = [len, len, Value::from_ptr(backing.as_ptr())];
        let owner = vm
            .state
            .heap
            .alloc_with_init(kind, std::mem::size_of_val(&fields), |data| {
                for (slot, field) in data.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                    slot.copy_from_slice(&field.to_bits().to_ne_bytes());
                }
            })
            .unwrap();
        let list = Value::from_ptr(owner.as_ptr());
        let seed = Value::from_i64(17);
        let index = Value::from_i64(0);
        let byte = Value::from_i64(42);
        let read = vm.execute_function_with_args(view, &[list]).unwrap();
        let hash = vm.execute_function_with_args(fold, &[seed, read]).unwrap();
        assert_eq!(hash.try_as_i64(), Some(reference(17, &bytes)));
        assert!(matches!(
            vm.execute_function_with_args(store, &[read, index, byte]),
            Err(InterpreterError::CapabilityDenied { .. })
        ));
        assert!(matches!(
            vm.execute_function_with_args(upgrade, &[list]),
            Err(InterpreterError::CapabilityDenied { .. })
        ));
        let write = vm.execute_function_with_args(mutable, &[list]).unwrap();
        vm.execute_function_with_args(store, &[write, index, byte])
            .unwrap();
        let old = vm.execute_function_with_args(view, &[list]).unwrap();
        vm.execute_function_with_args(grow, &[list, byte]).unwrap();
        assert!(matches!(
            vm.execute_function_with_args(fold, &[seed, old]),
            Err(InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ..
            })
        ));
        let fresh = vm.execute_function_with_args(view, &[list]).unwrap();
        let hash = vm.execute_function_with_args(fold, &[seed, fresh]).unwrap();
        assert_eq!(hash.try_as_i64(), Some(reference(17, &[42, 255, 7, 42])));
    }
}
