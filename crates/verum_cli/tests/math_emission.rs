//! Compare an external consumer of the embedded SDK with the compiler's decoder.
use std::{
    fs,
    process::{Command, Output, Stdio},
};
use verum_common::{List, Text};
use verum_vbc::{
    Instruction,
    bytecode::decode_instructions,
    instruction::{ArithSubOpcode, BinaryIntOp, Reg, TensorGeometryField, TensorSubOpcode},
};

fn run_sdk(name: &str, source: &str) -> (u32, Output) {
    invoke_sdk(name, source, &["run", "--interp"])
}

fn invoke_sdk(name: &str, source: &str, command: &[&str]) -> (u32, Output) {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join(name), source).unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env("HOME", dir.path())
        .env("USERPROFILE", dir.path())
        .env_remove("VERUM_STDLIB_PATH")
        .env_remove("VERUM_CORE_DIR")
        .args(command)
        .args(["--color", "never", name])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    (child.id(), child.wait_with_output().unwrap())
}

fn interpret(name: &str, source: &str) -> (u32, Text) {
    let (id, output) = run_sdk(name, source);
    assert!(
        output.status.success(),
        "{name} failed with {}\n{}\n{}",
        output.status,
        std::str::from_utf8(&output.stdout).unwrap(),
        std::str::from_utf8(&output.stderr).unwrap()
    );
    (id, Text::from(std::str::from_utf8(&output.stdout).unwrap()))
}

#[test]
fn rounding_constructors_are_checked_against_the_mounted_sum_before_emission() {
    // Both declarations are public, monomorphic and named RoundingMode.
    // A valid decimal case must never be admitted through the matrix owner.
    let aliased = r#"
module rounding;
mount core.math.advanced.{RoundingMode as MatrixRounding};
mount core.text.numeric.decimal.{RoundingMode as DecimalRounding};
fn main() {
    let d: DecimalRounding = DecimalRounding.HalfEven;
    assert(d is DecimalRounding.HalfEven);
    let q: MatrixRounding = core.math.advanced.RoundingMode.RoundDown;
    assert(q is MatrixRounding.RoundDown);
    let r: MatrixRounding = MatrixRounding.RoundNearest;
    match r {
        MatrixRounding.RoundNearest => println("nearest"),
        MatrixRounding.RoundToZero => println("zero"),
        MatrixRounding.RoundUp => println("up"),
        MatrixRounding.RoundDown => println("down"),
    }
}
"#;
    let direct = aliased
        .replace("RoundingMode as MatrixRounding", "RoundingMode")
        .replace("MatrixRounding", "RoundingMode");
    let name = "rounding.vr";
    for source in [aliased, direct.as_str()] {
        let (_, checked) = invoke_sdk(name, source, &["check"]);
        assert!(
            checked.status.success(),
            "{}",
            Text::from_utf8_lossy(&checked.stderr)
        );
        let (_, output) = interpret(name, source);
        assert_eq!(output.as_str().trim(), "nearest");
    }

    for (owner, case) in [
        ("MatrixRounding", "HalfEven"),
        ("core.math.advanced.RoundingMode", "HalfEven"),
        ("core.math.advanced.RoundingMode", "MissingMode"),
    ] {
        let source = aliased.replace(
            "= MatrixRounding.RoundNearest;",
            &format!("= {owner}.{case};"),
        );
        let (_, checked) = invoke_sdk(name, &source, &["check"]);
        let diagnostic = Text::from_utf8_lossy(&checked.stderr);
        assert_eq!(
            checked.status.code(),
            Some(101),
            "{owner}.{case}: {diagnostic}"
        );
        // A source excerpt can also mention the foreign case. Require the
        // actual diagnostic and distinguish it from a later VBC refusal.
        let message = format!("Unknown variant constructor '{case}'");
        assert!(
            diagnostic
                .as_str()
                .lines()
                .any(|line| line.contains("error<E400>") && line.contains(&message)),
            "{owner}.{case}: {diagnostic}"
        );
    }
}

#[test]
fn sdk_cannot_forge_an_operand_by_guessing_a_slot() {
    for (source, field) in [
        (
            r#"
module forge;
mount core.math.bytecode.{SlotType, VbcOperand};
mount core.base.memory.Shared;
fn main() -> Int {
    let bogus = VbcOperand { index: 0, definition: Shared.new(SlotType.Integer) };
    0
}
"#,
            "index",
        ),
        (
            r#"
module forge;
mount core.math.mlir.{MLIRValue, ElementType};
mount core.base.memory.Shared;
fn main() -> Int {
    let bogus = MLIRValue { slot: 0, definition: Shared.new(ElementType.I64) };
    0
}
"#,
            "slot",
        ),
    ] {
        let (_, output) = run_sdk("forge.vr", source);
        let diagnostic = std::str::from_utf8(&output.stderr).unwrap();
        assert!(!output.status.success());
        assert!(
            diagnostic.contains("E202") && diagnostic.contains(field),
            "{diagnostic}"
        );
    }
}

#[test]
fn sdk_builders_validate_operands_and_emit_complete_snapshots() {
    interpret(
        "body_test.vr",
        include_str!("../../../core-tests/math/bytecode/body_test.vr"),
    );
    interpret(
        "builder_test.vr",
        include_str!("../../../core-tests/math/mlir/builder_test.vr"),
    );
}

#[test]
fn word_exports_are_qualified_and_check_the_entire_signature_before_dispatch() {
    interpret(
        "exports_test.vr",
        include_str!("../../../core-tests/math/ffi/exports_test.vr"),
    );
}

#[test]
fn registered_vbc_adapter_reports_the_interpreter_process() {
    // The parent observes the child's PID independently of Verum. Checking
    // against another guest call could accept a constant on both sides.
    let (id, text) = interpret(
        "provider_word.vr",
        r#"
mount core.math.internal.{ffi_symbol, ffi_call_raw, FFIExport, FFIEntry};

@intrinsic("sys_getpid")
fn guest_pid() -> Int;

fn pid_word() -> USize { guest_pid() as USize }
fn main() {
    let table = [
        FFIExport { library: "VBC", symbol: "sys_getpid", entry: FFIEntry.Nullary(pid_word) },
    ];
    let entry = ffi_symbol(&table, &"VBC", &"sys_getpid").ok().expect("pid");
    println(ffi_call_raw(entry, &[]).ok().expect("call"));
}
"#,
    );
    assert_eq!(text.as_str().trim().parse::<u32>().unwrap(), id);
}

#[cfg(target_os = "macos")]
#[test]
fn foreign_adapters_call_declared_libsystem_symbols() {
    // Distinct local names force the extern declarations to identify the
    // actual symbols. Neither adapter calls the SDK's sys_getpid intrinsic.
    let (id, text) = interpret(
        "platform_word.vr",
        r#"
mount core.math.internal.{ffi_symbol, ffi_call_raw, FFIExport, FFIEntry};

@ffi("libSystem.B.dylib")
extern {
    @ffi_name("getpid") public fn process_number() -> Int32;
    @ffi_name("htonl") public fn network_order(n: UInt32) -> UInt32;
}

// SAFETY: Both functions use the declared Darwin scalar ABI, with no pointers.
fn pid_word() -> USize { unsafe { process_number() as USize } }
fn network_word(n: USize) -> USize { unsafe { network_order(n as UInt32) as USize } }

fn main() {
    let table = [
        FFIExport { library: "System", symbol: "getpid", entry: FFIEntry.Nullary(pid_word) },
        FFIExport { library: "System", symbol: "htonl", entry: FFIEntry.Unary(network_word) },
    ];
    let pid = ffi_symbol(&table, &"System", &"getpid").ok().expect("pid");
    let net = ffi_symbol(&table, &"System", &"htonl").ok().expect("net");
    println(ffi_call_raw(pid, &[]).ok().expect("getpid"));
    println(ffi_call_raw(net, &[0x12345678]).ok().expect("htonl"));
}
"#,
    );
    let actual: List<u32> = text
        .as_str()
        .split_whitespace()
        .map(|n| n.parse().unwrap())
        .collect();
    assert_eq!(actual.as_slice(), &[id, 0x1234_5678_u32.to_be()]);
}

#[test]
fn exported_math_body_decodes_to_the_declared_operations() {
    let source = r#"
module emit_math;
mount core.math.internal.{FunctionBody, SlotType};

fn main() -> Int {
    let mut body = FunctionBody.new(&[SlotType.Integer, SlotType.Integer, SlotType.Storage]).ok().expect("signature");
    let x = body.parameter(0).ok().expect("x");
    let y = body.parameter(1).ok().expect("y");
    let storage = body.parameter(2).ok().expect("storage");
    let sum = body.emit_raw_opcode(0x10, &[x, y]).ok().expect("add");
    let bits = body.emit_arith_extended(0x52, &sum).ok().expect("popcount");
    let rank = body.emit_tensor_extended(0x25, 0, &storage).ok().expect("rank");
    let result = body.emit_raw_opcode(0x12, &[rank, bits]).ok().expect("mul");
    let code = body.finish(&result, SlotType.Integer).ok().expect("return");
    for byte in code.iter() { println(*byte as Int); }
    0
}
"#;
    let (_, output) = interpret("emit_math.vr", source);
    let code: List<u8> = output
        .as_str()
        .split_whitespace()
        .map(|number| number.parse().unwrap())
        .collect();
    let instructions = decode_instructions(&code).unwrap();
    assert_eq!(
        instructions.as_slice(),
        &[
            Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(3),
                a: Reg(0),
                b: Reg(1)
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Popcnt as u8,
                operands: [4, 3].as_slice().into(),
            },
            Instruction::TensorExtended {
                sub_op: TensorSubOpcode::StorageGeometry as u8,
                operands: [5, TensorGeometryField::Rank as u8, 2].as_slice().into(),
            },
            Instruction::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(6),
                a: Reg(5),
                b: Reg(4)
            },
            Instruction::Ret { value: Reg(6) },
        ]
    );
}
