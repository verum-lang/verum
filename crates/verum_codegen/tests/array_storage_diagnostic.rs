//! Array-storage diagnostics belong to the caller performing the transfer.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{
    LlvmLoweringError, LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context,
};
use verum_vbc::{Instruction, VbcModule, instruction::MemSubOpcode};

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
        ("let raw: [Byte; 2] = [7, 9]; raw", "packed array read"),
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
    let length = body.iter().position(|op| matches!(op, Instruction::Len { type_hint: 5, .. }))
        .expect("Text length");
    assert!(body[..length].iter().any(|op| matches!(op,
        Instruction::JmpIf { .. } | Instruction::JmpNot { .. })));
    lower(&input).expect("length uses Text on every incoming path");

    // Neither a Text hint nor a matching display name attests a producer.
    for missing in [true, false] {
        let mut changed = input.clone();
        let producer = changed.functions.iter_mut().find(|f| f.id == callee).unwrap();
        if missing {
            producer.has_source_body = false;
        } else {
            producer.semantic_return = Some(verum_vbc::TypeRef::Concrete(TypeId::INT));
        }
        assert!(matches!(lower(&changed), Err(LlvmLoweringError::UnprovenArrayStorage(_))));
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
