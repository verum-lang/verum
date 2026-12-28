//! Array-storage diagnostics belong to the caller performing the transfer.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{
    LlvmLoweringError, LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context,
};
use verum_vbc::{Instruction, VbcModule, instruction::MemSubOpcode};

#[test]
fn unknown_array_copy_names_the_failed_transfer() {
    use verum_codegen::llvm::{FunctionContext, instruction::lower_instruction};
    use verum_vbc::{Reg, TypeId, TypeRef};

    let context = Context::create();
    let module = context.create_module("copy_diagnostic");
    let wire = VbcModule::new("copy_diagnostic".into());
    let word = context.i64_type();
    let signature = context.void_type().fn_type(&[word.into()], false);
    let function = module.add_function("copy_field", signature, None);
    let mut ctx =
        FunctionContext::with_vbc_module(&context, &module, &wire, function, "copy_field");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(3, function.get_nth_param(0).unwrap());
    ctx.set_current_vbc_instr_idx(17);
    let copy = Instruction::CloneTyped {
        dst: Reg(9),
        src: Reg(3),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U32)),
            length: 5,
        },
    };
    let error = lower_instruction(&mut ctx, &copy).expect_err("no producer proof");
    let LlvmLoweringError::UnprovenArrayStorage(detail) = error else {
        panic!("{error}");
    };
    assert!(
        detail.starts_with(&format!(
            "copy_field at VBC instruction 17 (CloneTyped, r3 -> r9, element type #{}, length 5)",
            TypeId::U32.0,
        )),
        "{detail}"
    );
    assert!(detail.contains("fixed-array copy needs its selected storage representation"));

    let dynamic = Instruction::CloneTyped {
        dst: Reg(9),
        src: Reg(3),
        type_ref: TypeRef::Instantiated {
            base: TypeId::ARRAY,
            args: vec![TypeRef::Concrete(TypeId::INT)],
        },
    };
    let error = lower_instruction(&mut ctx, &dynamic).expect_err("no selected argument");
    let LlvmLoweringError::UnprovenArrayStorage(detail) = error else {
        panic!("{error}");
    };
    assert!(
        detail.contains(&format!("element type #{}, runtime length", TypeId::INT.0)),
        "{detail}"
    );
    assert!(detail.contains("runtime-sized array copy needs its selected storage representation"));
}

#[test]
fn list_copy_failures_keep_their_reason_and_distinguish_the_vbc_transfers() {
    use verum_codegen::llvm::{FunctionContext, instruction::lower_instruction};
    use verum_vbc::{Reg, TypeId, TypeRef, copy_plan::CopyFailure};

    let wire = image(
        r#"
        module core.collections.list;
        public type List<T> is { public len: Int };
        fn main() -> Int { 0 }
        "#,
    );
    let owner = wire
        .types
        .iter()
        .find(|t| {
            wire.get_string(t.name)
                .is_some_and(|name| name == "List" || name == "core.collections.list.List")
        })
        .expect("declared List")
        .id;
    let ty = TypeRef::Instantiated {
        base: owner,
        args: vec![TypeRef::Concrete(TypeId::U8)],
    };
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("copy_sites").with_debug_info(false),
    );
    lowering.lower_module(&wire).unwrap();
    let module = lowering.module();
    let word = context.i64_type();
    let signature = context
        .void_type()
        .fn_type(&[word.into(), word.into()], false);
    let function = module.add_function("native_pair", signature, None);
    let mut ctx = FunctionContext::with_vbc_module(&context, module, &wire, function, "pair.save");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(3, function.get_nth_param(0).unwrap());
    ctx.set_register(5, function.get_nth_param(1).unwrap());
    // A temporary destination can be reused. The failing source and PC
    // still belong to one specific copy, even with debug metadata disabled.
    let sites = [(17, 3), (23, 5)];
    for (pc, src) in sites {
        ctx.set_current_vbc_instr_idx(pc);
        lower_instruction(
            &mut ctx,
            &Instruction::CloneTyped {
                dst: Reg(9),
                src: Reg(src),
                type_ref: ty.clone(),
            },
        )
        .unwrap();
    }
    ctx.builder().build_return(None).unwrap();
    lowering.verify().unwrap();
    let ir = lowering.get_ir();
    let caller = ir
        .split_once("@native_pair(")
        .unwrap()
        .1
        .split_once("\n}")
        .unwrap()
        .0;
    assert_eq!(
        caller.matches("call i32 @verum_typed_value_copy").count(),
        2
    );
    for (pc, src) in sites {
        for reason in CopyFailure::ALL {
            let expected = format!(
                "{} in pair.save at VBC instruction {pc} (CloneTyped, r{src} -> r9, List)",
                reason.message()
            );
            let constant = ir.as_str()
                .lines()
                .find(|line| line.contains(&expected))
                .unwrap_or_else(|| panic!("missing {expected}"));
            let symbol = constant.split_once(" = ").unwrap().0;
            let call = format!("@verum_panic(ptr {symbol}, i64 {},", expected.len());
            assert_eq!(caller.matches(&call).count(), 1, "{expected}");
        }
    }
    assert!(!ir.contains("pair.save at VBC instruction 23 (CloneTyped, r3 -> r9"));
}

fn image(source: &str) -> VbcModule {
    source_image::specialize(source_image::module(source))
}

fn lower(image: &VbcModule) -> Result<(), LlvmLoweringError> {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("array_storage_diagnostic").with_debug_info(false),
    );
    lowering.lower_module(image)?;
    lowering.verify()
}

#[test]
fn local_list_length_after_a_branch_is_independent_of_a_packed_array() {
    let program = image(
        r#"
        fn count(flag: Bool) -> Int {
            let key: [Int; 2] = [7, 11];
            let items: List<Int> = [13, 17, 19];
            let mut n = 1;
            if flag { n = 0; }
            items.len() + key[n]
        }
        fn main() -> Int { count(true) + count(false) + 49 }
        "#,
    );
    let body = program.functions.iter()
        .find(|f| program.get_string(f.name) == Some("count"))
        .and_then(|f| f.instructions.as_deref())
        .expect("source body");
    assert!(body.iter().any(|op| matches!(op, Instruction::NewList { .. })));
    assert_eq!(body.iter().filter(|op| matches!(op, Instruction::ListPush { .. })).count(), 3);
    assert!(body.iter().any(|op| matches!(op, Instruction::Len { type_hint: 1, .. })));
    assert!(body.iter().any(|op| matches!(op, Instruction::MemExtended { sub_op, .. }
        if *sub_op == MemSubOpcode::NewTypedArray.to_byte())));
    lower(&program).expect("disjoint producers");
    source_image::run_module(program, |_| {});
}

#[test]
fn incompatible_storage_at_a_join_names_the_active_producer_instruction() {
    // The branches yield the same declared type with incompatible physical
    // representations. The packed producer is either local or a selected call.
    for (producer, reason) in [
        ("packed()", "array call result"),
        ("let raw: [Byte; 2] = [7, 9]; raw", "NewByteArray produces r"),
    ] {
        let image = image(&format!(
            "fn packed() -> [Byte; 2] {{ let raw: [Byte; 2] = [7, 9]; raw }}
             fn listed() -> [Byte; 2] {{ [2 as Byte, 5 as Byte] }}
             fn choose(flag: Bool) -> Int {{
                 let bytes = if flag {{ {producer} }} else {{ listed() }};
                 bytes[1] as Int
             }}"
        ));
        let packed = image.find_function_by_name("packed").unwrap();
        let caller = image.find_function_by_name("choose").unwrap();
        let body = image
            .get_function(caller)
            .unwrap()
            .instructions
            .as_ref()
            .unwrap();
        let index = body
            .iter()
            .position(|op| match op {
                Instruction::Call { func_id, .. } => *func_id == packed.0,
                Instruction::MemExtended { sub_op, .. } => {
                    *sub_op == MemSubOpcode::NewByteArray.to_byte()
                }
                _ => false,
            })
            .expect("packed branch");
        let err = lower(&image).expect_err("ambiguous array storage");
        let LlvmLoweringError::UnprovenArrayStorage(detail) = err else {
            panic!("{err}")
        };
        assert!(
            detail.starts_with(&format!("choose at VBC instruction {index}: {reason}")),
            "{detail}"
        );
        if reason.starts_with("NewByteArray") {
            let access = body.iter().position(|op| matches!(op, Instruction::GetE { .. })).unwrap();
            assert!(detail.contains("GetE r"), "{detail}");
            assert!(detail.contains(&format!("at VBC ordinal {access}")), "{detail}");
        }
        assert_eq!(detail.matches("at VBC instruction").count(), 1);
    }
}

#[test]
fn parameter_admission_has_no_instruction_index() {
    let input = image("fn read(bytes: [Byte; 2]) -> Int { bytes[1] as Int }");
    let err = lower(&input).expect_err("no incoming storage contract");
    let LlvmLoweringError::UnprovenArrayStorage(detail) = err else {
        panic!("{err}")
    };
    assert!(
        detail.starts_with("read while checking parameters: fixed-array parameter"),
        "{detail}"
    );
    assert!(!detail.contains("VBC instruction"), "{detail}");
}

#[test]
fn a_selected_packed_result_lowers_without_a_diagnostic() {
    let input = image(
        "fn packed() -> [Byte; 2] { let raw: [Byte; 2] = [7, 9]; raw }
         fn read() -> Int { let bytes = packed(); bytes[1] as Int }",
    );
    lower(&input).unwrap();
}

const PACKED_FOLD: &str = r#"
fn produce(a: Byte, b: Byte) -> [Byte; 4] {
    let bytes: [Byte; 4] = [a, b, a, b];
    bytes
}

fn fold(a: Byte, b: Byte) -> UInt64 {
    let digest = produce(a, b);
    let mut r: UInt64 = 0_u64;
    let mut i: Int = 0;
    while i < 4 {
        r = (r << 8_u64) | (digest[i] as UInt64);
        i = i + 1;
    }
    r
}

fn main() -> Int {
    if fold(7_u8, 9_u8) == 0x07090709_u64 { 73 } else { 1 }
}
"#;

#[test]
fn selected_packed_return_survives_a_scalar_fold() {
    let wire = source_image::module(PACKED_FOLD);
    let entry = wire.find_function_by_name("main").unwrap();
    let mut vm =
        verum_vbc::interpreter::Interpreter::try_new_validated(wire.clone().into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));

    let input = source_image::specialize(wire.clone());
    let id = input.find_function_by_name("fold").unwrap();
    let body = input
        .get_function(id)
        .unwrap()
        .instructions
        .as_ref()
        .unwrap();
    assert!(body.iter().any(|op| matches!(op, Instruction::GetE { .. })));
    assert!(
        body.iter()
            .any(|op| matches!(op, Instruction::Jmp { offset } if *offset < 0))
    );
    lower(&input).unwrap();

    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
}

#[test]
fn text_length_across_a_branch_requires_a_selected_text_producer() {
    use verum_vbc::types::TypeId;
    let input = image(
        r#"fn word() -> Text { "abc" }
           fn read(flag: Bool) -> Int {
               let scratch: [Byte; 2] = [7, 9];
               let label: Text = word();
               if flag { label.len() } else { 0 }
           }"#,
    );
    let caller = input.find_function_by_name("read").unwrap();
    let callee = input.find_function_by_name("word").unwrap();
    let body = input.get_function(caller).unwrap().instructions.as_ref().unwrap();
    assert!(body.iter().any(|op| matches!(op, Instruction::MemExtended { sub_op, .. }
        if *sub_op == MemSubOpcode::NewByteArray.to_byte())));
    let (length, dst, arr) = body.iter().enumerate().find_map(|(pc, op)| {
        let Instruction::TextExtended { sub_op, operands } = op else { return None };
        if *sub_op != verum_vbc::instruction::TextSubOpcode::ByteLen.to_byte() {
            return None;
        }
        let mut cursor = 0;
        let dst = verum_vbc::encoding::decode_reg(operands, &mut cursor).unwrap();
        let arr = verum_vbc::encoding::decode_reg(operands, &mut cursor).unwrap();
        assert_eq!(cursor, operands.len());
        Some((pc, dst, arr))
    }).expect("selected Text byte length");
    assert!(body[..length].iter().any(|op| matches!(op,
        Instruction::JmpIf { .. } | Instruction::JmpNot { .. })));

    // The direct extent and the dynamic length protocol both require
    // the same selected producer in this mixed array and Text body.
    let mut dynamic = input.clone();
    let caller_body = dynamic.functions.iter_mut().find(|f| f.id == caller).unwrap();
    caller_body.instructions.as_mut().unwrap()[length] = Instruction::Len {
        dst, arr, type_hint: 5,
    };
    for (kind, original) in [("dynamic", dynamic), ("direct", input)] {
        lower(&original).unwrap_or_else(|e| panic!("{kind} Text length: {e}"));
        for missing in [true, false] {
            let mut changed = original.clone();
            let producer = changed.functions.iter_mut().find(|f| f.id == callee).unwrap();
            if missing {
                producer.has_source_body = false;
            } else {
                producer.semantic_return = Some(verum_vbc::TypeRef::Concrete(TypeId::INT));
            }
            let outcome = lower(&changed);
            assert!(matches!(outcome, Err(LlvmLoweringError::UnprovenArrayStorage(_))),
                "{kind}, missing={missing}: {outcome:?}");
        }
    }
}

const SHARED_READ: &str = r#"
fn read_octet(bytes: &[Byte; 2]) -> Int { bytes[1] as Int }
fn left() -> Int { let bytes: [Byte; 2] = [0, 9]; read_octet(&bytes) }
fn right() -> Int { let bytes: [Byte; 2] = [4, 64]; read_octet(&bytes) }
fn main() -> Int { left() + right() }
"#;

#[test]
fn every_selected_caller_must_supply_the_whole_shared_byte_view() {
    use verum_vbc::{encoding::SliceProjectionLayout, instruction::CbgrSubOpcode};
    let original = image(SHARED_READ);
    lower(&original).expect("two independent full-width cells");
    for change in ["raw", "offset", "length", "stride", "access", "extent"] {
        // Preserve the declaration, callee and first caller. Change one
        // producer on the other incoming edge only.
        let mut module = original.clone();
        let right = module.find_function_by_name("right").unwrap();
        let body = module.functions[right.0 as usize]
            .instructions
            .as_mut()
            .unwrap();
        let projection = body
            .iter()
            .position(|op| {
                matches!(op, Instruction::CbgrExtended { sub_op, .. }
            if *sub_op == CbgrSubOpcode::RefSlice.to_byte())
            })
            .unwrap();
        let Instruction::CbgrExtended { operands, .. } = &mut body[projection] else {
            unreachable!()
        };
        let ([dst, base, start, len], layout) =
            SliceProjectionLayout::decode(operands, &mut 0).unwrap();
        assert_eq!(layout.stride, 1);
        match change {
            "raw" => body[projection] = Instruction::Mov { dst, src: base },
            "offset" => {
                body[projection - 2] = Instruction::LoadI {
                    dst: start,
                    value: 1,
                }
            }
            "length" => body[projection - 1] = Instruction::LoadI { dst: len, value: 1 },
            "stride" => {
                let stride = operands.len() - 2;
                operands[stride] = 2;
            }
            "access" => {
                assert_eq!(operands.pop(), Some(1));
            }
            "extent" => {
                let Instruction::LoadI { value, .. } = &mut body[0] else {
                    panic!("allocation length")
                };
                assert_eq!(*value, 2);
                *value = 3;
            }
            _ => unreachable!(),
        }
        let err = lower(&module).expect_err(change);
        let LlvmLoweringError::UnprovenArrayStorage(detail) = err else {
            panic!("{change}: {err}")
        };
        assert!(
            detail.starts_with("read_octet while checking parameters: fixed-array parameter"),
            "{change}: {detail}"
        );
    }
}

#[test]
#[cfg(target_os = "macos")]
fn native_shared_byte_parameters_check_the_selected_extent() {
    source_image::run(SHARED_READ);
    let input = r#"
        fn read_octet(bytes: &[Byte; 4], i: Int) -> Int { bytes[i] as Int }
        fn main() -> Int { let bytes: [Byte; 4] = [1, 73, 0, 255]; read_octet(&bytes, 1) }
    "#;
    source_image::run(input);
    for index in ["-1", "4"] {
        let out = source_image::execute_module(
            source_image::module(&input.replace("bytes, 1", &format!("bytes, {index}"))),
            |_| {},
        );
        assert!(!out.status.success());
        assert!(
            verum_common::Text::from_utf8_lossy(&out.stderr).contains("Array index out of bounds"),
            "{index}: {out:?}"
        );
    }
}

const PROTECTED_OCTETS: &str = r#"
fn packed() -> [Byte; 2] { let raw: [Byte; 2] = [7, 9]; raw }
fn main() -> Int { let mut bytes = packed(); bytes[1] = 71; (bytes[1] as Int) + 2 }
"#;

#[test]
fn protected_access_requires_a_linear_body_and_a_live_producer() {
    let original = image(PROTECTED_OCTETS);
    lower(&original).expect("the normal edge keeps selected storage");
    for change in ["recovery", "skip", "released", "escaped"] {
        let mut changed = original.clone();
        let main = changed.find_function_by_name("main").unwrap();
        let body = changed.functions[main.0 as usize]
            .instructions
            .as_mut()
            .unwrap();
        let entry = body
            .iter()
            .position(|op| matches!(op, Instruction::TryBegin { .. }))
            .unwrap();
        let exit = body
            .iter()
            .position(|op| matches!(op, Instruction::TryEnd))
            .unwrap();
        let read = body
            .iter()
            .position(|op| matches!(op, Instruction::GetE { .. }))
            .unwrap();
        assert!(entry < read && read < exit);
        let Instruction::GetE { dst, arr, .. } = body[read] else {
            unreachable!()
        };
        match change {
            "recovery" => {
                let rethrow = body
                    .iter()
                    .position(|op| matches!(op, Instruction::RethrowException))
                    .unwrap();
                body[rethrow] = Instruction::Ret { value: dst };
            }
            "skip" => {
                let Instruction::Jmp { offset } = &mut body[exit + 1] else {
                    unreachable!()
                };
                *offset -= 1;
            }
            "released" | "escaped" => {
                let invalidation = if change == "released" {
                    body.iter()
                        .find(|op| matches!(op, Instruction::DropTyped { src, .. } if *src == arr))
                        .unwrap()
                        .clone()
                } else {
                    Instruction::RefMut { dst, src: arr }
                };
                let Instruction::TryBegin { handler_offset } = &mut body[entry] else {
                    unreachable!()
                };
                *handler_offset += 1;
                body.insert(read, invalidation);
            }
            _ => unreachable!(),
        }
        let error = lower(&changed).expect_err(change);
        assert!(
            matches!(error, LlvmLoweringError::UnprovenArrayStorage(_)),
            "{change}: {error}"
        );
    }
}

#[cfg(target_os = "macos")]
#[test]
fn protected_byte_store_reaches_the_actual_native_program() {
    source_image::run(PROTECTED_OCTETS);
}

#[test]
fn cleanup_prologue_only_preserves_unrelated_integer_operations() {
    let input = image(
        "fn packed() -> [Byte; 2] { let raw: [Byte; 2] = [7, 9]; raw }
         fn listed() -> [Byte; 2] { [2 as Byte, 5 as Byte] }
         fn main() -> Int {
             let a = packed(); let first = a[1] as Int;
             let b = listed(); first * 100 + (b[1] as Int)
         }",
    );
    lower(&input).expect("integer multiplication between selected result and read");
    let main = input.find_function_by_name("main").unwrap();
    for overwrite in [false, true] {
        let mut changed = input.clone();
        let body = changed.functions[main.0 as usize]
            .instructions
            .as_mut()
            .unwrap();
        assert!(
            body.iter()
                .any(|op| matches!(op, Instruction::Jmp { offset } if *offset < 0))
        );
        let reg = body
            .iter()
            .rev()
            .find_map(|op| match op {
                Instruction::GetE { arr, .. } => Some(*arr),
                _ => None,
            })
            .unwrap();
        let op = body
            .iter_mut()
            .find(|op| matches!(op, Instruction::BinaryI { .. }))
            .unwrap();
        let Instruction::BinaryI { dst, a, .. } = op else {
            unreachable!()
        };
        if overwrite {
            *dst = reg;
        } else {
            *a = reg;
        }
        assert!(matches!(
            lower(&changed),
            Err(LlvmLoweringError::UnprovenArrayStorage(_))
        ));
    }
}

#[test]
fn protected_array_analysis_has_a_body_budget() {
    let mut input = image(PROTECTED_OCTETS);
    let main = input.find_function_by_name("main").unwrap();
    let body = input.functions[main.0 as usize]
        .instructions
        .as_mut()
        .unwrap();
    let end = body.pop().unwrap();
    assert!(matches!(end, Instruction::Ret { .. }));
    body.resize(4095, Instruction::Nop);
    body.push(end);
    lower(&input).expect("within budget");
    let body = input.functions[main.0 as usize]
        .instructions
        .as_mut()
        .unwrap();
    body.insert(4095, Instruction::Nop);
    assert!(matches!(
        lower(&input),
        Err(LlvmLoweringError::UnprovenArrayStorage(_))
    ));
}

const REPORT_BYTE: &str = r#"
fn read_bytes(bytes: &[Byte; 4]) -> Byte { bytes[2] }

fn main() {
    let bytes: [Byte; 4] = [1, 2, 4, 8];
    assert_eq(read_bytes(&bytes), 4);
    print("application-ok");
}
"#;

const REPORT_LOOP: &str = r#"
fn read_bytes(bytes: &[Byte; 4]) -> Byte {
    let mut bits: Byte = 0;
    let mut i: Int = 0;
    while i < 4 { bits = bits | bytes[i]; i = i + 1; }
    bits
}

fn main() {
    let bytes: [Byte; 4] = [1, 2, 4, 8];
    assert_eq(read_bytes(&bytes), 15);
    print("application-ok");
}
"#;

#[test]
fn reporting_after_a_byte_borrow_preserves_the_selected_carrier() {
    for source in [REPORT_BYTE, REPORT_LOOP] {
        lower(&image(source)).expect("the report cannot reach the earlier borrow");
    }
}

#[test]
#[cfg(target_os = "macos")]
fn a_native_borrow_can_be_checked_before_printing_the_result() {
    for source in [REPORT_BYTE, REPORT_LOOP] {
        let output = source_image::execute_module(source_image::module(source), |_| {});
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"application-ok\n");
    }
}

#[test]
fn copying_a_byte_must_not_read_or_replace_the_borrowed_cell() {
    use verum_vbc::{Reg, TypeId, TypeRef};
    let original = image(REPORT_BYTE);
    let reader = original.find_function_by_name("read_bytes").unwrap();
    for change in ["source", "destination", "non-scalar"] {
        let mut module = original.clone();
        let body = module.functions[reader.0 as usize]
            .instructions
            .as_mut()
            .unwrap();
        let copy = body
            .iter_mut()
            .find(|op| matches!(op, Instruction::CloneTyped { .. }))
            .unwrap();
        let Instruction::CloneTyped { src, dst, type_ref } = copy else {
            unreachable!()
        };
        assert_eq!(*type_ref, TypeRef::Concrete(TypeId::U8));
        match change {
            "source" => *src = Reg(0),
            "destination" => *dst = Reg(0),
            "non-scalar" => *type_ref = TypeRef::Concrete(TypeId::TEXT),
            _ => unreachable!(),
        }
        let err = lower(&module).expect_err(change);
        let LlvmLoweringError::UnprovenArrayStorage(detail) = err else {
            panic!("{change}: {err}")
        };
        assert!(
            detail.starts_with("read_bytes while checking parameters:"),
            "{change}: {detail}"
        );
    }
}

#[test]
fn returned_tables_keep_their_layout_when_indexed_from_a_slice() {
    let program = image(
        r#"
        module test.calculations;
        fn build() -> [UInt32; 7] {
            let mut table: [UInt32; 7] = [0; 7];
            let mut i = 0;
            while i < 7 {
                table[i] = i as UInt32;
                i = i + 1;
            }
            table
        }
        fn get_table() -> [UInt32; 7] { build() }
        fn sum(keys: &[Byte]) -> Int {
            let table = get_table();
            let mut i = 0;
            let mut total = 0;
            while i < keys.len() {
                let key = keys[i] as Int;
                total = total + (table[key] as Int);
                i = i + 1;
            }
            total
        }
        fn main() -> Int {
            let keys: [Byte; 3] = [2_u8, 6_u8, 4_u8];
            61 + sum(&keys[..])
        }
        "#,
    );
    let body = program
        .functions
        .iter()
        .find(|f| program.get_string(f.name) == Some("test.calculations.sum"))
        .and_then(|f| f.instructions.as_deref())
        .expect("source table consumer");
    assert_eq!(
        body.iter()
            .filter(|op| matches!(op, Instruction::GetE { .. }))
            .count(),
        2
    );
    lower(&program).expect("independent slice and table reads");
    source_image::run_module(program, |_| {});
}

const MIXED: &str = r#"
fn emit_byte(dst: &mut List<Byte>) {
    dst.push(72_u8);
}
fn append(dst: &mut List<Byte>) {
    assert_eq(dst.len(), 1);
    emit_byte(dst);
}
fn main() -> Int {
    let expected: [Byte; 2] = [1, 72];
    let mut output: List<Byte> = List.new();
    output.push(1_u8);
    append(&mut output);
    assert_eq(output.len(), expected.len());
    let mut i = 0;
    while i < expected.len() {
        assert_eq(output[i], expected[i]);
        i = i + 1;
    }
    (output[1] as Int) + 1
}
"#;

#[test]
fn mixed_byte_list_literal_retains_its_selected_forwarding_contract() {
    let program = MIXED.replace("List.new();\n    output.push(1_u8);", "[1_u8];");
    assert_ne!(program, MIXED);
    let loaded = image(&program);
    let main = loaded.get_function(loaded.find_function_by_name("main").unwrap()).unwrap();
    let body = main.instructions.as_ref().unwrap();
    assert!(body.windows(4).any(|ops| matches!(ops, [
        Instruction::MemExtended { sub_op, .. },
        Instruction::LoadI { dst, value: 1 },
        Instruction::ListPush { list, val },
        Instruction::Mov { src, .. },
    ] if *sub_op == MemSubOpcode::NewByteList.to_byte() && val == dst && list == src)));
    lower(&loaded).expect("initialized list is independent of the packed array");
    #[cfg(target_os = "macos")]
    source_image::run(&program);
}

#[test]
fn mixed_new_byte_list() {
    let loaded = image(MIXED);
    lower(&loaded).expect("independent list");
}
#[test]
#[cfg(target_os = "macos")]
fn mixed_native_byte_list() {
    source_image::run(MIXED);
    source_image::run_module(slot_program(), |_| {});
}

// Native source projects with typed mutable bindings use the explicit
// RefLocal variant. Exercise both serialized borrow producers without
// granting the raw slot address the object ABI of List.push.
fn slot_program() -> VbcModule {
    let mut wire = source_image::module(MIXED);
    let main = wire
        .get_function(wire.find_function_by_name("main").unwrap())
        .unwrap();
    let start = main.bytecode_offset as usize;
    let end = start + main.bytecode_length as usize;
    let mut body = verum_vbc::bytecode::decode_instructions(&wire.bytecode[start..end]).unwrap();
    let mut count = 0;
    for op in &mut body {
        if let Instruction::RefMut { dst, src } = *op {
            *op = Instruction::RefLocal { dst, src };
            count += 1;
        }
    }
    assert_eq!(count, 1);
    let mut bytes = vec![];
    verum_vbc::bytecode::encode_instructions(&body, &mut bytes);
    assert_eq!(bytes.len(), end - start);
    wire.bytecode[start..end].copy_from_slice(&bytes);
    verum_vbc::validate::validate_module(&wire).unwrap();
    wire
}

#[test]
fn mixed_slot_program_requires_every_forwarded_use_to_preserve_the_slot() {
    use verum_vbc::Reg;
    let original = source_image::specialize(slot_program());
    lower(&original).expect("read-only access to the local slot");
    for change in ["replace", "alias"] {
        let mut module = original.clone();
        let reader = module.find_function_by_name("emit_byte").unwrap();
        let body = module.functions[reader.0 as usize]
            .instructions
            .as_mut()
            .unwrap();
        let last = body.pop().unwrap();
        match change {
            "replace" => body.push(Instruction::DerefMut {
                ref_reg: Reg(0),
                value: Reg(1),
            }),
            "alias" => {
                body.push(Instruction::Mov {
                    dst: Reg(2),
                    src: Reg(0),
                });
                body.push(Instruction::DerefMut {
                    ref_reg: Reg(2),
                    value: Reg(1),
                });
            }
            _ => unreachable!(),
        }
        body.push(last);
        let failed = lower(&module).expect_err(change);
        assert!(
            matches!(failed, LlvmLoweringError::UnprovenArrayStorage(_)),
            "{change}: {failed}"
        );
    }
}

#[test]
fn another_caller_cannot_mix_raw_slots_with_proved_list_handles() {
    let source = MIXED.replace(
        "fn main() -> Int {",
        r#"
        fn other() {
            let mut outside: List<Byte> = List.new();
            append(&mut outside);
        }
        fn main() -> Int {
            other();
    "#,
    );
    let mut module = image(&source);
    let other = module.find_function_by_name("other").unwrap();
    let body = module.functions[other.0 as usize]
        .instructions
        .as_mut()
        .unwrap();
    let borrow = body
        .iter_mut()
        .find(|op| matches!(op, Instruction::RefMut { .. }))
        .unwrap();
    let Instruction::RefMut { dst, src } = *borrow else {
        unreachable!()
    };
    *borrow = Instruction::RefLocal { dst, src };
    let failed = lower(&module).expect_err("unproved incoming slot");
    let LlvmLoweringError::UnprovenArrayStorage(detail) = failed else {
        panic!("{failed}")
    };
    assert!(detail.contains("mutable List slot"), "{detail}");
}

#[test]
fn selected_list_receiver_checks_the_emitted_method_instead_of_its_selector() {
    use verum_vbc::{Reg, TypeId, TypeRef, instruction::RegRange};
    let mut module = image(
        r#"
        module core.collections.list;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn observed_size(&mut self) -> Int { self.len }
        }
        fn observe(dst: &mut List<Byte>) -> Int { dst.observed_size() }
        fn main() -> Int { 0 }
    "#,
    );
    let entry = module
        .find_function_by_name("core.collections.list.main")
        .expect("qualified main");
    let row = module
        .specializations
        .iter()
        .find(|row| {
            let target = module.get_function(row.generic_fn).unwrap();
            module
                .get_string(target.name)
                .is_some_and(|name| name.ends_with("List.observed_size"))
        })
        .expect("specialized receiver");
    let selector = module.get_function(row.generic_fn).unwrap().name;
    let args = row.type_args.to_vec();
    assert_eq!(args, [TypeRef::Concrete(TypeId::U8)]);
    let selected = module
        .specialized_function_id(row.generic_fn, &args)
        .expect("unique selected method");
    // Restore the imported CallM shape, retaining the source declaration,
    // generic witness and exact specialization receipt.
    let body = vec![
        Instruction::LoadI {
            dst: Reg(0),
            value: 4,
        },
        Instruction::LoadI {
            dst: Reg(1),
            value: 0,
        },
        Instruction::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands: vec![2, 0, 1],
        },
        Instruction::MemExtended {
            sub_op: MemSubOpcode::NewByteList.to_byte(),
            operands: vec![3, 0],
        },
        Instruction::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        Instruction::RefLocal {
            dst: Reg(5),
            src: Reg(4),
        },
        Instruction::SetCallWitness { type_args: args },
        Instruction::CallM {
            receiver: Reg(5),
            args: RegRange::new(Reg(6), 0),
            dst: Reg(7),
            method_id: selector.0,
        },
        Instruction::Jmp { offset: 1 },
        Instruction::Len {
            dst: Reg(8),
            arr: Reg(4),
            type_hint: 1,
        },
        Instruction::Ret { value: Reg(8) },
    ];
    let offset = module.bytecode.len() as u32;
    let length = verum_vbc::bytecode::encode_instructions_with_fixup(&body, &mut module.bytecode);
    let main = &mut module.functions[entry.0 as usize];
    main.register_count = main.register_count.max(9);
    main.bytecode_offset = offset;
    main.bytecode_length = length as u32;
    main.instructions = Some(body);
    lower(&module).expect("verified selected List method");
    let original = module.functions[selected.0 as usize]
        .instructions
        .as_ref()
        .unwrap()
        .clone();
    for replacement in [
        Instruction::LoadUnit { dst: Reg(0) },
        Instruction::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(0),
        },
        Instruction::RefLocal {
            dst: Reg(1),
            src: Reg(0),
        },
    ] {
        let mut changed = original.clone();
        changed.insert(changed.len() - 1, replacement.clone());
        module.functions[selected.0 as usize].instructions = Some(changed);
        let error = lower(&module).expect_err("unsafe selected receiver retained its selector");
        assert!(
            matches!(error, LlvmLoweringError::UnprovenArrayStorage(_)),
            "{replacement:?} {error}"
        );
    }
}

#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

const SHARED_SNAPSHOT: &str = r#"
    mount core.base.result.Result;
    fn snapshot(raw: &[Byte; 4]) -> Result<[Byte; 4], Int> { Result.Ok(*raw) }
    fn main() -> Int {
        let mut original: [Byte; 4] = [1, 2, 4, 8];
        let reply = snapshot(&original);
        original[2] = 7;
        match reply {
            Result.Ok(copy) => {
                assert_eq(copy[0], 1);
                assert_eq(copy[1], 2);
                assert_eq(copy[2], 4);
                assert_eq(copy[3], 8);
            },
            _ => assert(false),
        }
        assert_eq(original[2], 7);
        73
    }
"#;

const WHOLE_SNAPSHOT: &str = r#"
    fn snapshot(raw: &[Byte; 4]) -> [Byte; 4] { *raw }
    fn main() -> Int {
        let mut original: [Byte; 4] = [1, 2, 4, 8];
        let copied = snapshot(&original);
        original[2] = 7;
        assert_eq(copied[2], 4);
        assert_eq(original[2], 7);
        73
    }
"#;

fn local_snapshot(repeat: bool) -> VbcModule {
    let init = if repeat { "[1; 4]" } else { "[1, 2, 4, 8]" };
    let mut source = SHARED_SNAPSHOT
        .replace("snapshot(raw: &[Byte; 4])", "snapshot()")
        .replace("snapshot(&original)", "snapshot()")
        .replace("Result.Ok(*raw)", &format!("let bytes: [Byte; 4] = {init}; Result.Ok(bytes)"));
    if repeat {
        for (index, value) in [(1, 2), (2, 4), (3, 8)] {
            source = source.replace(&format!("copy[{index}], {value}"), &format!("copy[{index}], 1"));
        }
    }
    let module = stdlib_client::module("base/result.vr Result", &source);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

#[test]
fn local_copy_survives_both_the_owner_drop_and_an_independent_write() {
    for repeat in [false, true] {
        source_image::run_module(local_snapshot(repeat), |_| {});
    }
}

#[test]
fn local_copy_needs_private_storage_and_matching_cleanup_on_both_edges() {
    use verum_vbc::{Instruction as I, Reg};
    let image = source_image::specialize(local_snapshot(false));
    lower(&image).expect("local literal");
    for change in ["extent", "index", "alias", "handler", "normal", "exception", "resume", "payload"] {
        let mut mutated = image.clone();
        let producer = mutated.functions.iter()
            .position(|f| mutated.get_string(f.name) == Some("snapshot")).unwrap();
        let body = mutated.functions[producer].instructions.as_mut().unwrap();
        let begin = body.iter().position(|op| matches!(op, I::TryBegin { .. })).unwrap();
        let release = body.iter().position(|op| matches!(op, I::DropTyped { .. })).unwrap();
        match change {
            "extent" => {
                let I::LoadI { value, .. } = &mut body[0] else { panic!("count") };
                *value += 1;
            }
            "index" => {
                let store = body.iter().position(|op| matches!(op,
                    I::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::ByteArrayStore.to_byte()
                )).unwrap();
                let I::LoadI { value, .. } = &mut body[store - 1] else { panic!("index") };
                *value = 4;
            }
            "alias" => {
                let I::Mov { src, .. } = &mut body[begin - 1] else { panic!("owner") };
                *src = Reg(0);
            }
            "handler" => {
                let I::TryBegin { handler_offset } = &mut body[begin] else { unreachable!() };
                *handler_offset += 1;
            }
            "normal" => body[release] = I::Nop,
            "exception" => body[release + 3] = I::Nop,
            "resume" => body[release + 4] = I::Nop,
            "payload" => {
                let I::SetVariantData { value, .. } = &mut body[begin + 3] else { panic!("field") };
                *value = Reg(0);
            }
            _ => unreachable!(),
        }
        let error = lower(&mutated).expect_err(change);
        assert!(matches!(error, LlvmLoweringError::UnprovenArrayStorage(_)), "{change}: {error}");
    }
}

fn snapshot_module() -> VbcModule {
    let module = stdlib_client::module("base/result.vr Result", SHARED_SNAPSHOT);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

#[test]
fn selected_copy_must_match_the_checked_source_destination_and_payload() {
    use verum_vbc::{Instruction as I, Reg, TypeId, TypeRef};
    let image = source_image::specialize(snapshot_module());
    lower(&image).expect("serialized typed byte snapshot");
    for change in [
        "owner", "tag", "source", "length", "expose", "field", "payload", "dropped", "mixed",
    ] {
        let mut mutated = image.clone();
        let producer = mutated
            .functions
            .iter()
            .position(|f| mutated.get_string(f.name) == Some("snapshot"))
            .unwrap();
        let consumer = mutated
            .functions
            .iter()
            .position(|f| mutated.get_string(f.name) == Some("main"))
            .unwrap();
        let body = mutated.functions[producer].instructions.as_mut().unwrap();
        let mut altered = false;
        let mut raw = None;
        for op in body.iter_mut() {
            match op {
                I::Deref { dst, .. } => {
                    raw = Some(*dst);
                    continue;
                }
                I::MakeVariantTyped { type_id, .. } if change == "owner" => {
                    *type_id = TypeId::INT.0
                }
                I::MakeVariantTyped { tag, .. } if change == "tag" => *tag += 1,
                I::CloneTyped { src, .. } if change == "source" => *src = Reg(0),
                I::CloneTyped {
                    type_ref: TypeRef::Array { length, .. },
                    ..
                } if change == "length" => *length += 1,
                I::SetVariantData { value, .. } if change == "expose" => *value = raw.unwrap(),
                I::SetVariantData { field, .. } if change == "field" => *field += 1,
                _ => continue,
            }
            altered = true;
        }
        if matches!(change, "payload" | "dropped" | "mixed") {
            let body = mutated.functions[consumer].instructions.as_mut().unwrap();
            let pc = body
                .iter()
                .position(|op| matches!(op, I::GetVariantData { .. }))
                .unwrap();
            let I::GetVariantData { field, variant, .. } = &mut body[pc] else {
                unreachable!()
            };
            let owner = *variant;
            match change {
                "payload" => *field += 1,
                "mixed" => {
                    *variant = Reg(0);
                    assert_ne!(*variant, owner);
                }
                "dropped" => {
                    let drop = body
                        .iter()
                        .find(|op| matches!(op, I::DropTyped { src, .. } if *src == owner))
                        .unwrap()
                        .clone();
                    let release = body
                        .iter()
                        .position(|op| matches!(op, I::Assert { .. }))
                        .unwrap();
                    assert!(
                        release > pc
                            && body[release + 1..]
                                .iter()
                                .any(|op| matches!(op, I::GetE { .. }))
                    );
                    body[release] = drop;
                }
                _ => unreachable!(),
            }
            altered = true;
        }
        assert!(altered);
        assert!(
            matches!(
                lower(&mutated),
                Err(LlvmLoweringError::UnprovenArrayStorage(_))
            ),
            "{change}"
        );
    }
}

#[test]
#[cfg(target_os = "macos")]
fn native_copy_is_independent_after_mutating_the_borrowed_input() {
    source_image::run(WHOLE_SNAPSHOT);
    source_image::run_module(snapshot_module(), |_| {});
}

fn guarded_snapshot() -> VbcModule {
    let source = SHARED_SNAPSHOT.replace("Result.Ok(*raw)",
        "if raw[0] != 1 { return Result.Err(1); } Result.Ok(*raw)");
    let module = stdlib_client::module("base/result.vr Result", &source);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

#[test]
fn only_the_checked_success_arm_can_read_a_conditional_copy() {
    use verum_vbc::{Instruction as I, Reg};
    let image = source_image::specialize(guarded_snapshot());
    lower(&image).expect("typed byte snapshot with an early scalar rejection");
    for change in ["tag", "owner", "operand", "skip", "inverted", "incoming", "inner", "overwrite"] {
        let mut mutated = image.clone();
        let input = matches!(change, "inner" | "overwrite");
        let name = if input { "snapshot" } else { "main" };
        let index = mutated.functions.iter().position(|f| mutated.get_string(f.name) == Some(name)).unwrap();
        let body = mutated.functions[index].instructions.as_mut().unwrap();
        let pc = body.iter().position(|op| matches!(op, I::JmpNot { .. })).unwrap();
        let I::JmpNot { cond, offset } = body[pc] else { unreachable!() };
        if input {
            match change {
                "inner" => {
                    let deref = body.iter().position(|op| matches!(op, I::Deref { .. })).unwrap();
                    body[pc] = I::JmpNot {cond, offset: (deref - pc) as i32};
                }
                "overwrite" => body[0] = I::LoadI { dst: Reg(0), value: 0 },
                _ => unreachable!(),
            }
        } else {
            let I::IsVar { value, dst, tag } = body[pc - 1] else { unreachable!() };
            match change {
                "tag" => body[pc - 1] = I::IsVar { value, dst, tag: tag+1 },
                "owner" => body[pc - 1] = I::IsVar { value: Reg(4), dst, tag },
                "operand" => body[pc] = I::JmpNot { cond: value, offset },
                "skip" => body[pc] = I::Nop,
                "inverted" => body[pc] = I::JmpIf { cond, offset },
                "incoming" => body[pc] = I::JmpNot { cond, offset: 1 },
                _ => unreachable!(),
            }
        }
        assert!(matches!(lower(&mutated), Err(LlvmLoweringError::UnprovenArrayStorage(_))), "{change}");
    }
}

#[test]
#[cfg(target_os = "macos")]
fn native_guard_preserves_the_copy_and_the_alternate_result() {
    source_image::run_module(guarded_snapshot(), |_| {});
    let rejected = r#"
        mount core.base.result.Result;
        fn snapshot(raw: &[Byte; 4]) -> Result<[Byte; 4], Int> {
            if raw[0] != 1 { return Result.Err(11); }
            Result.Ok(*raw)
        }
        fn main() -> Int {
            let original: [Byte; 4] = [9, 2, 4, 8];
            match snapshot(&original) {
                Result.Err(reason) => assert_eq(reason, 11),
                _ => assert(false),
            }
            73
        }
    "#;
    source_image::run_module(stdlib_client::module("base/result.vr Result",rejected), |_| {});
}

const CHECKED_SNAPSHOT: &str = r#"
mount core.base.result.Result;
type InputError is BadBytes(Text) | Missing;
type Frame is [Byte; 4];
type Reader is ();
const EXPECTED: [Byte; 4] = [1,2,4,8];

fn inspect(scratch: &[Byte; 4], reference: &[Byte; 4]) -> Bool {
    let mut delta = 0;
    for i in 0..4 {
        delta = delta | ((scratch[i] as Int) ^ (reference[i] as Int));
    }
    delta == 0
}

implement Reader {
    fn snapshot(raw: &[Byte; 4]) -> Result<Frame, InputError> {
        let mut scratch: [Byte; 4] = [0; 4];
        for i in 0..4 { scratch[i] = raw[i]; }
        if inspect(&scratch, &EXPECTED) {
            Result.Ok(*raw)
        } else {
            Result.Err(InputError.BadBytes("unexpected byte"))
        }
    }
}

fn main() -> Int {
    let mut input: [Byte; 4] = [1,2,4,8];
    let reply = Reader.snapshot(&input);
    input[2] = 7;
    match reply {
        Result.Ok(copy) => {
            for i in 0..2 { assert_eq(copy[i], input[i]); }
            assert_eq(copy[2], 4);
        },
        _ => assert(false),
    }
    match Reader.snapshot(&input) {
        Result.Err(InputError.BadBytes(_)) => {},
        _ => assert(false),
    }
    73
}
"#;

fn checked_snapshot() -> VbcModule {
    let module = stdlib_client::module("base/result.vr Result", CHECKED_SNAPSHOT);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

#[test]
fn checked_copy_requires_a_whole_argument_and_the_exact_constructor_on_each_edge() {
    use verum_vbc::{Instruction as I, Reg, encoding::SliceProjectionLayout};

    let image = source_image::specialize(checked_snapshot());
    lower(&image).expect("conditional copy using a selected constant and private scratch");
    let method = image
        .functions
        .iter()
        .position(|f| image.get_string(f.name) == Some("Reader.snapshot"))
        .unwrap();
    for fault in [
        "receiver",
        "missing_signature",
        "parameter",
        "escape",
        "interior",
        "skip",
        "tag",
        "shell",
        "short",
        "slot",
        "first",
        "clobber",
        "release",
        "result",
    ] {
        let mut changed = image.clone();
        let f = &mut changed.functions[method];
        let body = f.instructions.as_mut().unwrap();
        let pc = body
            .iter()
            .position(|op| matches!(op, I::ChkRef { .. }))
            .unwrap();
        let I::JmpNot { cond, offset } = body[pc - 2] else {
            panic!("missing guard")
        };
        let rejected = (pc - 2).checked_add_signed(offset as isize).unwrap();
        let I::MakeVariantTyped { tag, .. } = body[pc - 1] else {
            panic!("missing constructor")
        };
        let parts = body
            .iter()
            .enumerate()
            .filter_map(|(index, op)| {
                if let I::CbgrExtended { operands, .. } = op {
                    let (regs, _) = SliceProjectionLayout::decode(operands, &mut 0).unwrap();
                    Some((index, regs))
                } else {
                    None
                }
            })
            .collect::<verum_common::List<_>>();
        let [(_, [first, ..]), (second, [_, base, ..])] = parts.as_slice() else {
            panic!("expected a fresh allocation and a selected constant")
        };
        match fault {
            "receiver" => f.source_receiver = None,
            "missing_signature" => f.source_signature = None,
            "parameter" => {
                body[0] = I::LoadI {
                    dst: Reg(0),
                    value: 0,
                }
            }
            "escape" => {
                let op = body
                    .iter_mut()
                    .find(|op| matches!(op, I::SetF { .. }))
                    .unwrap();
                let I::SetF { value, .. } = op else {
                    unreachable!()
                };
                *value = Reg(0);
            }
            "interior" => body[pc - 2] = I::JmpNot { cond, offset: 3 },
            "skip" => {
                let loop_back = body
                    .iter()
                    .position(|op| matches!(op, I::Jmp { offset } if *offset < 0))
                    .unwrap();
                body[loop_back] = I::Jmp {
                    offset: (pc - loop_back) as i32,
                };
            }
            "tag" => {
                let I::MakeVariantTyped { tag: other, .. } = &mut body[rejected] else {
                    unreachable!()
                };
                assert_ne!(*other, tag);
                *other = tag;
            }
            "shell" => {
                let I::SetVariantData { value, .. } = &mut body[rejected + 4] else {
                    unreachable!()
                };
                *value = Reg(0);
            }
            "short" => {
                let I::LoadI { value, .. } = &mut body[*second - 1] else {
                    unreachable!()
                };
                *value -= 1;
            }
            "slot" | "first" => {
                let I::Mov { src, .. } = &mut body[*second + if fault == "first" { 1 } else { 2 }]
                else {
                    unreachable!()
                };
                *src = *base;
            }
            "clobber" => {
                body[*second - 2] = I::LoadSmallI {
                    dst: *first,
                    value: 0,
                }
            }
            "release" => {
                let I::CloneTyped { dst, .. } = body[pc + 2] else {
                    unreachable!()
                };
                let op = body[rejected..]
                    .iter_mut()
                    .find(|op| matches!(op, I::DropTyped { .. }))
                    .unwrap();
                let I::DropTyped { src, .. } = op else {
                    unreachable!()
                };
                *src = dst;
            }
            "result" => *body.last_mut().unwrap() = I::Ret { value: Reg(0) },
            _ => unreachable!(),
        }
        assert!(
            matches!(
                lower(&changed),
                Err(LlvmLoweringError::UnprovenArrayStorage(_))
            ),
            "{fault}"
        );
    }
}

#[test]
#[cfg(target_os = "macos")]
fn native_conditional_copy_matches_original_bytes_and_rejects_changed_input() {
    source_image::run_module(checked_snapshot(), |_| {});
}

#[test]
#[cfg(target_os = "macos")]
fn p256_private_import_runs_the_stdlib_boundaries_in_the_native_image() {
    let tests = include_str!("../../../core-tests/security/ecc/p256/unit_test.vr");
    let start = tests
        .find("fn test_p256_private_key_import_bounds()")
        .unwrap();
    let (cases, _) = tests[start..].split_once("fn main()").unwrap();
    let cases = cases.replace("@test\n", "");
    let source = format!(
        r#"
        mount core.security.ecc.p256.{{P256, P256Error}};
        mount core.base.result.Result;
        {cases}
        fn main() -> Int {{
            test_p256_private_key_import_bounds();
            test_p256_private_key_import_byte_order();
            73
        }}
    "#
    );
    // The compact image uses IterNext. The ordinary SDK selects the Range
    // implementation and reuses a former receiver slot for a fresh array.
    for iterator in [
        "",
        "base/iterator.vr range Iterator Iterator#next IntoIterator IntoIterator#into_iter Range IntoIterator@Range<Int>.into_iter Iterator@Range<Int>.next\n",
    ] {
        let symbols = format!(
            "base/result.vr Result\nbase/maybe.vr Maybe\n{iterator}security/ecc/mod.vr scalar_below_order_le\nsecurity/ecc/p256.vr P256 P256Error P256PrivateKey P256.private_key_from_bytes *const"
        );
        let module = stdlib_client::module(&symbols, &source);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        source_image::run_module(wire, |_| {});
    }
}

#[test]
fn a_missing_next_method_cannot_turn_a_loop_into_an_empty_sequence() {
    use verum_codegen::llvm::{FunctionContext, instruction::lower_instruction};
    use verum_vbc::Reg;

    let context = Context::create();
    let module = context.create_module("iterator_diagnostic");
    let wire = VbcModule::new("iterator_diagnostic".into());
    let word = context.i64_type();
    let signature = context.void_type().fn_type(&[word.into()], false);
    let function = module.add_function("consume", signature, None);
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &wire, function, "consume");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(0, function.get_nth_param(0).unwrap());
    ctx.mark_custom_iter_register(0, "Cursor".into());
    let next = Instruction::IterNext {
        iter: Reg(0),
        dst: Reg(1),
        has_next: Reg(2),
    };
    let error = lower_instruction(&mut ctx, &next).expect_err("missing Cursor.next");
    assert!(matches!(&error, LlvmLoweringError::UnsupportedInstruction(_)));
    let detail = error.to_string();
    for expected in ["consume", "Cursor.next", "IterNext", "r0"] {
        assert!(detail.contains(expected), "{detail}");
    }
}

/// No packed array or other caller may be needed to establish the object
/// convention. A selected method reads its receiver fields from the object.
fn standalone_byte_loan() -> VbcModule {
    image(
        r#"module core.collections.list;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn append_byte(&mut self, byte: T) { self.len = self.len + 1; }
        }
        fn write_fixed(out: &mut List<Byte>, value: UInt32) {
            print(11);
            out.append_byte((value & 255) as Byte);
        }
        fn write_float(out: &mut List<Byte>, value: Float) {
            print(10);
            write_fixed(out, @intrinsic("f32_to_bits", value as Float32) as UInt32);
        }
        fn main() -> Int {
            let mut b: List<Byte> = List.new();
            print(9);
            write_float(&mut b, 1.0);
            write_float(&mut b, 1.25);
            b.len()
        }"#,
    )
}

/// Follow the selected call operand in the final IR. The one approved load
/// must read the original owner's cell. A raw address passed through
/// temporaries, a different stack slot and a second dereference all fail.
fn assert_list_arguments(image: &VbcModule, selected: &str, index: u32, expected: usize) {
    use verum_codegen::llvm::verum_llvm::values::{
        BasicValue, CallSiteValue, InstructionOpcode as Op,
    };
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("byte_arguments").with_debug_info(false),
    );
    lowering.lower_module(image).unwrap();
    lowering.verify().unwrap();
    let module = lowering.module();
    let main = module.get_function("verum_main").unwrap();
    let target = module.get_function(selected).unwrap();
    let mut calls = 0;
    let mut address = None;
    for block in main.get_basic_blocks() {
        for op in block.get_instructions() {
            if op.get_opcode() == Op::PtrToInt
                && let Some(ptr) = op.get_operand(0).and_then(|operand| operand.value())
            {
                if ptr
                    .as_instruction_value()
                    .is_some_and(|inst| inst.get_opcode() == Op::Alloca)
                {
                    address = Some(ptr);
                }
            }
            if op.get_opcode() != Op::Call
                || CallSiteValue::try_from(op).unwrap().get_called_fn_value() != Some(target)
            {
                continue;
            }
            let load = op
                .get_operand(index)
                .unwrap()
                .value()
                .unwrap()
                .as_instruction_value()
                .unwrap();
            assert_eq!(load.get_opcode(), Op::Load);
            let owner = address.expect("local list slot");
            let input = load.get_operand(0).unwrap().value().unwrap();
            if input != owner {
                let cast = input.as_instruction_value().unwrap();
                assert_eq!(cast.get_opcode(), Op::IntToPtr);
                let mut word = cast.get_operand(0).unwrap().value().unwrap();
                loop {
                    let producer = word.as_instruction_value().unwrap();
                    if producer.get_opcode() == Op::PtrToInt {
                        assert_eq!(producer.get_operand(0).unwrap().value().unwrap(), owner);
                        break;
                    }
                    assert_eq!(producer.get_opcode(), Op::Load);
                    let cell = producer.get_operand(0).unwrap().value().unwrap();
                    assert_eq!(
                        cell.as_instruction_value().unwrap().get_opcode(),
                        Op::Alloca
                    );
                    assert_ne!(cell, owner, "double load through List storage");
                    let store = std::iter::successors(producer.get_previous_instruction(), |i| {
                        i.get_previous_instruction()
                    })
                    .find(|i| {
                        i.get_opcode() == Op::Store
                            && i.get_operand(1).and_then(|o| o.value()) == Some(cell)
                    })
                    .expect("the call temporary must be initialized in its block");
                    word = store.get_operand(0).unwrap().value().unwrap();
                }
            }
            calls += 1;
        }
    }
    assert_eq!(calls, expected);
}

#[test]
fn t5428_standalone_list_passes_the_owner_word_at_both_calls() {
    assert_list_arguments(
        &standalone_byte_loan(),
        "core.collections.list.write_float",
        0,
        2,
    );
}

#[test]
fn t5428_byte_only_forwarding_does_not_add_a_second_load() {
    let simple = image(
        r#"module core.collections.list;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn append_byte(&mut self, byte: T) { self.len = self.len + 1; }
        }
        fn append(out: &mut List<Byte>, value: Byte) {
            out.append_byte(value);
        }
        fn forward_byte(out: &mut List<Byte>, value: Byte) {
            append(out, value);
        }
        fn main() -> Int {
            let mut b: List<Byte> = List.new();
            forward_byte(&mut b, 42 as Byte);
            assert_eq(b.len(), 1);
            assert_eq(b[0], 42);
            73
        }"#,
    );
    assert_list_arguments(&simple, "core.collections.list.forward_byte", 0, 1);
}

#[test]
fn t5428_standalone_list_rejects_slot_replacement_through_a_forwarded_alias() {
    use verum_vbc::Reg;
    let mut image = standalone_byte_loan();
    let id = image
        .find_function_by_name("core.collections.list.write_fixed")
        .unwrap();
    let ops = image.functions[id.0 as usize]
        .instructions
        .as_mut()
        .unwrap();
    ops.insert(
        0,
        Instruction::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
    );
    ops.insert(
        1,
        Instruction::DerefMut {
            ref_reg: Reg(2),
            value: Reg(1),
        },
    );
    let error = lower(&image).expect_err("an alias can replace the caller's list");
    assert!(
        matches!(error, LlvmLoweringError::UnprovenArrayStorage(_)),
        "{error}"
    );
}

#[test]
fn t5428_argument_is_proved_past_the_array_limit_or_rejected_at_the_analysis_limit() {
    for count in [4097, 16_384, 16_385] {
        let mut module = standalone_byte_loan();
        let id = module
            .find_function_by_name("core.collections.list.main")
            .unwrap();
        let body = module.functions[id.0 as usize]
            .instructions
            .as_mut()
            .unwrap();
        body.splice(
            ..0,
            std::iter::repeat_n(Instruction::Nop, count - body.len()),
        );
        if count <= 16_384 {
            assert_list_arguments(&module, "core.collections.list.write_float", 0, 2);
        } else {
            let failure = lower(&module).expect_err("body over the proof limit");
            assert!(
                matches!(&failure,LlvmLoweringError::UnprovenArrayStorage(detail)
                if detail.contains("mutable List slot") && detail.contains("object argument")),
                "{failure}"
            );
        }
    }
}

#[test]
fn t5428_large_unrelated_scalar_loan_keeps_its_slot() {
    let mut module = image(
        "fn read(x: &mut Int) -> Int { *x }
        fn main() -> Int { let mut n = 73; read(&mut n) }",
    );
    let id = module.find_function_by_name("main").unwrap();
    let body = module.functions[id.0 as usize]
        .instructions
        .as_mut()
        .unwrap();
    let mut count = 0;
    for op in &mut *body {
        if let Instruction::RefMut { dst, src } | Instruction::RefLocal { dst, src } = *op {
            *op = Instruction::RefLocal { dst, src };
            count += 1;
        }
    }
    assert_eq!(count, 1);
    body.splice(..0, std::iter::repeat_n(Instruction::Nop, 4097));
    lower(&module).expect("a scalar slot is already the selected parameter ABI");
}

#[test]
fn t5428_second_list_argument_needs_its_own_selected_declaration() {
    let mut sample = image(
        r#"module core.collections.list;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn append_byte(&mut self, byte: T) { self.len = self.len + 1; }
        }
        fn forward(value: Byte, out: &mut List<Byte>) { out.append_byte(value); }
        fn main() -> Int {
            let mut b: List<Byte> = List.new();
            forward(42 as Byte, &mut b);
            b.len()
        }"#,
    );
    let name = "core.collections.list.forward";
    assert_list_arguments(&sample, name, 1, 1);
    let id = sample.find_function_by_name(name).unwrap();
    sample.functions[id.0 as usize].semantic_params = None;
    let failure = lower(&sample).expect_err("erasing the selected mutable parameter");
    assert!(
        matches!(&failure,LlvmLoweringError::UnprovenArrayStorage(detail)
        if detail.contains("exclusive parameter 1")),
        "{failure}"
    );
}

#[test]
fn t5428_list_argument_keeps_its_owner_across_borrowed_variant_projections() {
    let module = image(
        r#"module core.collections.list;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn append_byte(&mut self, byte: T) { self.len = self.len + 1; }
        }
        type Number is Empty | Double(Float64) | Single(Float);
        fn word(dst: &mut List<Byte>, v: Int) {
            let mut i = 0;
            while i < 4 {
                dst.append_byte(((v >> (i * 8)) & 255) as Byte);
                i = i + 1;
            }
        }
        fn emit(dst: &mut List<Byte>, p: &Number) {
            match p {
                Empty => {}
                Double(x) => {
                    let bits: UInt64 = @intrinsic("f64_to_bits", *x);
                    word(dst, (bits & 0xffffffff_u64) as Int);
                    word(dst, (bits >> 32) as Int);
                }
                Single(x) => {
                    let bits: UInt32 = @intrinsic("f32_to_bits", (*x) as Float32);
                    word(dst, bits as Int);
                }
            }
        }
        fn main() -> Int {
            let mut dst: List<Byte> = List.new();
            let a = Number.Double(-2.5);
            let b = Number.Single(1.25);
            emit(&mut dst, &a);
            emit(&mut dst, &b);
            dst.len()
        }"#,
    );
    assert_list_arguments(&module, "core.collections.list.emit", 0, 2);
}

// A destination-only system instruction separates the object observations.
// In one constructor the first local uses another packed byte List, in the
// other a word List. Only the second owner may supply the call argument.
fn t5511_list_writer(word_storage: bool) -> VbcModule {
    // The declared owner gives &mut its local-slot ABI. Literal elements
    // exercise the real ListPush VBC operation, without a source push body.
    // Keep both backedges and an unrelated live List across the call.
    let source = r#"module core.collections.list;
        public type List<T> is { public len: Int };
        fn write_bytes(out: &mut List<Byte>) {
            let count = out.len();
            let mut i = 0;
            while i < count {
                let word: UInt64 = @intrinsic("random_u64");
                out[i] = (word & 255_u64) as Byte;
                out[i] = ((word >> 8) & 255_u64) as Byte;
                i = i + 1;
            }
        }
        fn main() -> Int {
            let mut first: List<UInt8> = [1_u8, 1_u8, 1_u8, 1_u8];
            let mut j = 0;
            while j < 4 { first[j] = 2_u8; j = j + 1; }
            let mut bytes: List<Byte> = [
                0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8,
                0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8,
                0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8,
                0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8
            ];
            let mut k = 0;
            while k < 32 { bytes[k] = 0_u8; k = k + 1; }
            write_bytes(&mut bytes);
            first.len() + bytes.len()
        }"#;
    let program = if word_storage {
        image(
            &source
                .replace("List<UInt8>", "List<UInt32>")
                .replace("1_u8", "1_u32")
                .replace("2_u8", "2_u32"),
        )
    } else {
        image(source)
    };

    // Without a nominal declaration the same source can instead produce
    // RefMut and pass an object directly. Neither success nor failure of
    // that route would exercise the native mutable-slot obligation.
    let main = program
        .find_function_by_name("core.collections.list.main")
        .unwrap();
    let body = program
        .get_function(main)
        .unwrap()
        .instructions
        .as_ref()
        .unwrap();
    let mut writes = body.iter().filter_map(|op| match op {
        Instruction::SetE { arr, .. } => Some(*arr),
        _ => None,
    });
    let first = writes.next().expect("first List loop");
    let bytes = writes.next().expect("byte List loop");
    assert_ne!(first, bytes);
    assert_eq!(writes.next(), None);
    let mut slots = body.iter().filter_map(|op| match op {
        Instruction::RefLocal { src, .. } => Some(*src),
        _ => None,
    });
    assert_eq!(slots.next(), Some(bytes), "{body:?}");
    assert_eq!(slots.next(), None, "exactly one local List address");
    assert_eq!(
        body.iter()
            .filter(|op| matches!(op,
                Instruction::MemExtended { sub_op, .. }
                    if *sub_op == MemSubOpcode::NewByteList.to_byte()
            ))
            .count(),
        if word_storage { 1 } else { 2 },
        "{body:?}"
    );
    program
}

#[test]
fn t5511_scalar_system_result_preserves_the_actual_list_argument() {
    use verum_vbc::{Reg, instruction::SysSubOpcode};
    for word_storage in [false, true] {
        let module = t5511_list_writer(word_storage);
        let target = "core.collections.list.write_bytes";
        let id = module.find_function_by_name(target).unwrap();
        let body = module.functions[id.0 as usize]
            .instructions
            .as_ref()
            .unwrap();
        assert!(
            body.iter()
                .any(|op| matches!(op, Instruction::SysExtended {sub_op, ..}
            if *sub_op == SysSubOpcode::RandomU64.to_byte()))
        );
        assert!(
            body.iter()
                .any(|op| matches!(op, Instruction::SetE { arr: Reg(0), .. }))
        );
        assert_list_arguments(&module, target, 0, 1);
    }
}

#[test]
fn t5511_unknown_system_operands_and_rebinding_cannot_prove_an_object() {
    use verum_vbc::{Reg, instruction::SysSubOpcode};
    for malformed in [true, false] {
        let mut module = t5511_list_writer(false);
        let id = module
            .find_function_by_name("core.collections.list.write_bytes")
            .unwrap();
        let body = module.functions[id.0 as usize]
            .instructions
            .as_mut()
            .unwrap();
        let pc = body
            .iter()
            .position(|op| {
                matches!(op, Instruction::SysExtended {sub_op, ..}
            if *sub_op == SysSubOpcode::RandomU64.to_byte())
            })
            .unwrap();
        if malformed {
            let Instruction::SysExtended { operands, .. } = &mut body[pc] else {
                unreachable!()
            };
            operands.push(0);
        } else {
            // The actual body now writes through the parameter as a cell,
            // in addition to consuming it as a List object.
            let store = body
                .iter_mut()
                .find(|op| matches!(op, Instruction::SetE { arr: Reg(0), .. }))
                .unwrap();
            *store = Instruction::DerefMut {
                ref_reg: Reg(0),
                value: Reg(0),
            };
        }
        let error = lower(&module).expect_err("unproved List argument");
        assert!(
            matches!(&error, LlvmLoweringError::UnprovenArrayStorage(detail)
            if detail.contains("mutable List slot") && detail.contains("object argument")),
            "{error}"
        );
    }
}

#[test]
fn t5515_native_list_argument_survives_scalar_system_queries() {
    use verum_vbc::{Reg, encoding::encode_reg, instruction::SysSubOpcode as Sys};

    let mut module = t5511_list_writer(false);
    let target = "core.collections.list.write_bytes";
    let id = module.find_function_by_name(target).unwrap();
    let fd = &mut module.functions[id.0 as usize];
    // Keep each result in a fresh register. No jump in the original
    // body can reach this prefix and relative branch offsets stay valid.
    let mut prefix = vec![];
    for op in [
        Sys::GetPid,
        Sys::GetTid,
        Sys::RandomFloat,
        Sys::ExecutionTier,
        Sys::IsInterpreted,
        Sys::ArgumentCount,
    ] {
        let mut operands = vec![];
        encode_reg(Reg(fd.register_count), &mut operands);
        fd.register_count += 1;
        prefix.push(Instruction::SysExtended {
            sub_op: op.to_byte(),
            operands,
        });
    }
    prefix.append(fd.instructions.as_mut().unwrap());
    fd.instructions = Some(prefix);
    assert_list_arguments(&module, target, 0, 1);
}

#[test]
fn t5655_local_fixed_byte_array_clone_into_record_lowers_and_runs() {
    let program = image(
        r#"
        type G1Point is { bytes: [Byte; 48] };

        fn identity() -> G1Point {
            let mut b: [Byte; 48] = [0; 48];
            b[0] = 0xC0 as Byte;
            G1Point { bytes: b }
        }

        fn main() -> Int {
            let p = identity();
            if p.bytes[0] == (0xC0 as Byte) && p.bytes[47] == (0 as Byte) {
                73
            } else {
                1
            }
        }
        "#,
    );
    lower(&program).expect("proven local [Byte; 48] CloneTyped into G1Point must lower");
    source_image::run_module(program, |_| {});

    let unproven = image(
        r#"
        type G1Point is { bytes: [Byte; 48] };
        fn wrap(b: [Byte; 48]) -> G1Point { G1Point { bytes: b } }
        "#,
    );
    let err = lower(&unproven).expect_err("unproven [Byte; 48] parameter must still fail");
    assert!(
        matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
        "expected UnprovenArrayStorage, got {err}"
    );
}

#[test]
fn t5655_private_byte_table_with_generic_list_loop_clones_into_record_and_runs() {
    let program = image(
        r#"
        type Inner is { v: Int };
        type Outer is { c0: Inner };
        type GTElement is { bytes: [Byte; 16] };

        fn write_some(buf: &mut List<Byte>, x: &Inner) {
            let mut k = 0;
            while k < 16 {
                buf.push((x.v + k) as Byte);
                k = k + 1;
            }
        }

        fn fp12_to_gt_like(a: &Outer) -> GTElement {
            let mut buf: List<Byte> = List.with_capacity(16);
            write_some(&mut buf, &a.c0);
            let mut out: [Byte; 16] = [0; 16];
            let mut i = 0;
            while i < 16 {
                out[i] = buf[i];
                i = i + 1;
            }
            GTElement { bytes: out }
        }

        fn main() -> Int {
            let o = Outer { c0: Inner { v: 10 } };
            let gt = fp12_to_gt_like(&o);
            if gt.bytes[0] == (10 as Byte) && gt.bytes[15] == (25 as Byte) {
                73
            } else {
                1
            }
        }
        "#,
    );
    if let Err(err) = lower(&program) {
        let fd = program
            .functions
            .iter()
            .find(|f| program.get_string(f.name) == Some("fp12_to_gt_like"))
            .unwrap();
        let mut dump = String::new();
        for (pc, op) in fd.instructions.as_ref().unwrap().iter().enumerate() {
            dump.push_str(&format!("{pc:02}: {op:?}\n"));
        }
        panic!("fp12_to_gt_like failed: {err}\nVBC:\n{dump}");
    }
    source_image::run_module(program, |_| {});
}

#[test]
fn t5673_sealed_record_byte_field_borrows_and_copies_end_to_end_with_negative_controls() {
    // Positive: closed executable mirrors BLS12-381 pairing / multi_pairing:
    // G1Point { bytes: [Byte; 8] } constructed across branches/loops, copied by
    // value via `(*p)` into `List<(G1Point, G2Point)>`, unpacked via `let (a, b) = pairs[i]`,
    // and borrowed as `&a.bytes` / `&b.bytes` into decompression callees that also
    // use GetF, SetE on a local array, Ref, MakeVariantTyped, Not, GetTag, and CloneTyped.
    let positive = image(
        r#"
        type G1Point is { bytes: [Byte; 8] };
        type G2Point is { bytes: [Byte; 16] };
        type Scratch is { words: [Int; 8] };
        type Outcome is Err(Int) | Ok(Int);

        fn make_g1(seed: Int, flag: Bool) -> G1Point {
            let mut out: [Byte; 8] = [0; 8];
            if flag {
                out[0] = (seed + 1) as Byte;
                return G1Point { bytes: out };
            }
            let mut i = 0;
            while i < 8 {
                out[i] = (seed + i) as Byte;
                i = i + 1;
            }
            G1Point { bytes: out }
        }

        fn make_g2(seed: Int) -> G2Point {
            let mut out: [Byte; 16] = [0; 16];
            let mut i = 0;
            while i < 16 {
                out[i] = (seed + i) as Byte;
                i = i + 1;
            }
            G2Point { bytes: out }
        }

        fn sum_scratch(s: &Scratch) -> Int {
            s.words[0] + s.words[7]
        }

        fn decompress_g1(bytes: &[Byte; 8], check: Bool) -> Outcome {
            let mut sc = Scratch { words: [0, 0, 0, 0, 0, 0, 0, 0] };
            let mut i = 0;
            while i < 8 {
                sc.words[i] = bytes[i] as Int;
                i = i + 1;
            }
            if !check && sc.words[0] == 0 {
                return Outcome.Err(1);
            }
            Outcome.Ok(sum_scratch(&sc))
        }

        fn decompress_g2(bytes: &[Byte; 16], check: Bool) -> Outcome {
            if check {
                return Outcome.Err(2);
            }
            Outcome.Ok((bytes[0] as Int) + (bytes[15] as Int))
        }

        fn pair_like(p: &G1Point, q: &G2Point) -> Int {
            let mut pairs: List<(G1Point, G2Point)> = List.with_capacity(1);
            pairs.push((*p, *q));
            let (p_pt, q_pt) = pairs[0];
            let a = match decompress_g1(&p_pt.bytes, false) {
                Outcome.Ok(v) => v,
                Outcome.Err(_) => 0,
            };
            let b = match decompress_g2(&q_pt.bytes, false) {
                Outcome.Ok(v) => v,
                Outcome.Err(_) => 0,
            };
            a + b
        }

        fn main() -> Int {
            let g1 = make_g1(10, false);
            let g2 = make_g2(20);
            // g1: 10 + 17 = 27; g2: 20 + 35 = 55; total = 82; 82 - 9 = 73
            pair_like(&g1, &g2) - 9
        }
        "#,
    );
    lower(&positive).expect("T5673 closed-world sealed record byte field must lower");
    source_image::run_module(positive, |_| {});

    // Negative 1: unsealed library build (no `main`) must NOT seal G1Point.bytes.
    let unsealed = image(
        r#"
        type G1Point is { bytes: [Byte; 8] };
        fn read_g1(bytes: &[Byte; 8]) -> Int { bytes[0] as Int }
        public fn inspect(p: &G1Point) -> Int { read_g1(&p.bytes) }
        "#,
    );
    let err = lower(&unsealed).expect_err("unsealed library build must fail closed");
    assert!(
        matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
        "expected UnprovenArrayStorage for unsealed library, got: {err}"
    );

    // Negative 2: mutable borrow `&mut b.bytes` disqualifies sealing.
    let mutated = image(
        r#"
        type BoxBytes is { bytes: [Byte; 8] };
        fn read_bytes(bytes: &[Byte; 8]) -> Int { bytes[0] as Int }
        fn touch(slot: &mut [Byte; 8]) { let _ = slot; }
        fn main() -> Int {
            let mut b = BoxBytes { bytes: [1 as Byte; 8] };
            touch(&mut b.bytes);
            read_bytes(&b.bytes)
        }
        "#,
    );
    let err = lower(&mutated).expect_err("mutably borrowed record field must disqualify sealing");
    assert!(
        matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
        "expected UnprovenArrayStorage for mutably borrowed field, got: {err}"
    );

    // Negative 3: callee writing into `&[Byte; 8]` parameter must still fail closed.
    let mut_callee = image(
        r#"
        type BoxBytes is { bytes: [Byte; 8] };
        fn bad_write(bytes: &mut [Byte; 8]) -> Int {
            bytes[0] = 9 as Byte;
            bytes[0] as Int
        }
        fn main() -> Int {
            let mut b = BoxBytes { bytes: [1 as Byte; 8] };
            bad_write(&mut b.bytes)
        }
        "#,
    );
    let err = lower(&mut_callee).expect_err("callee mutating &[Byte; 8] param must fail closed");
    assert!(
        matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
        "expected UnprovenArrayStorage for mutating callee, got: {err}"
    );

    // Negative 4: taking a raw StructFieldAddr of the candidate record itself
    // must disqualify sealing and fail closed.
    let sfa_candidate = image(
        r#"
        type RawBox is { bytes: [Byte; 8] };
        fn read_bytes(bytes: &[Byte; 8]) -> Int { bytes[0] as Int }
        fn main() -> Int {
            let b = RawBox { bytes: [3 as Byte; 8] };
            let _raw = &b.bytes as *const Byte;
            read_bytes(&b.bytes)
        }
        "#,
    );
    let err = lower(&sfa_candidate)
        .expect_err("StructFieldAddr on candidate record must disqualify sealing");
    assert!(
        matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
        "expected UnprovenArrayStorage for StructFieldAddr on candidate record, got: {err}"
    );
}
