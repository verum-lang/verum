//! Tier-1 AOT regression tests for T5575 (transparent `[Byte; N]` aliases in
//! VBC descriptors & AOT `array_storage`) and T5574 (`GetF -> RefSlice` on
//! record fields holding packed fixed byte arrays — both proven execution and
//! fail-closed rejection).

use verum_codegen::llvm::{LlvmLoweringError, LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_vbc::{
    codegen::VbcCodegen,
    deserialize::deserialize_module,
    module::VbcModule,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    validate::validate_module,
};

#[cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;

fn compile_wire(src: &str) -> VbcModule {
    let ast = Parser::new(src).parse_module().expect("parse source");
    let compiled = VbcCodegen::new().compile_module(&ast).expect("compile VBC");
    let wire = deserialize_module(&serialize_module(&compiled).expect("serialize"))
        .expect("deserialize");
    validate_module(&wire).expect("validate");
    wire
}

const T5575_SOURCE: &str = r#"
type AliasSeed is [Byte; 32];
type AliasKey is [Byte; 32];

fn sum_seed(seed: &AliasSeed) -> Int {
    let mut total = 0;
    let mut i = 0;
    while i < 32 {
        total = total + (seed[i] as Int);
        i = i + 1;
    }
    total
}

fn derive_key(seed: &AliasSeed) -> AliasKey {
    let mut out: [Byte; 32] = [0_u8; 32];
    out[0] = ((seed[0] as Int) + 1) as Byte;
    out[1] = ((seed[1] as Int) + 2) as Byte;
    out[2] = ((seed[31] as Int) + 3) as Byte;
    out[31] = 1_u8;
    out
}

fn main() -> Int {
    let seed: AliasSeed = [
        10_u8, 20_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8,
        0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8,
        0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8,
        0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 5_u8,
    ];
    let s1 = sum_seed(&seed);
    let key = derive_key(&seed);
    let s2 = sum_seed(&key);
    // s1 = 10 + 20 + 5 = 35; s2 = 11 + 22 + 8 + 1 = 42; total = 77
    s1 + s2
}
"#;

#[test]
fn t5575_resolves_transparent_byte_array_aliases_in_descriptors_and_lowers() {
    let wire = compile_wire(T5575_SOURCE);

    let sum_fn = wire
        .functions
        .iter()
        .find(|f| wire.get_string(f.name).as_deref() == Some("sum_seed"))
        .expect("sum_seed descriptor");
    assert_eq!(
        sum_fn.params[0].type_ref,
        TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length: 32,
        },
        "T5575: ParamDescriptor.type_ref must expand transparent [Byte; 32] alias"
    );

    let derive_fn = wire
        .functions
        .iter()
        .find(|f| wire.get_string(f.name).as_deref() == Some("derive_key"))
        .expect("derive_key descriptor");
    assert_eq!(
        derive_fn.return_type,
        TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length: 32,
        },
        "T5575: FunctionDescriptor.return_type must expand transparent [Byte; 32] alias"
    );

    for triple in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
        let context = Context::create();
        let config = LoweringConfig::debug("t5575_test")
            .with_debug_info(false)
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&wire)
            .unwrap_or_else(|e| panic!("target {triple}: T5575 lowering failed: {e}"));
        lowering.module().verify().expect("verify LLVM IR");
    }
}

#[test]
fn t5575_unsealed_alias_byte_array_param_fails_closed() {
    let src = r#"
type AliasSeed is [Byte; 32];

public fn unsealed_sum_seed(seed: &AliasSeed) -> Int {
    seed[0] as Int
}
"#;
    let wire = compile_wire(src);
    let context = Context::create();
    let config = LoweringConfig::debug("t5575_unsealed").with_debug_info(false);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    let err = lowering
        .lower_module(&wire)
        .expect_err("T5575 negative control: unsealed &AliasSeed parameter MUST fail closed");
    assert!(
        matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
        "expected LlvmLoweringError::UnprovenArrayStorage, got: {err:?}"
    );
}

#[cfg(target_os = "macos")]
#[test]
fn t5575_transparent_byte_array_alias_executes_natively() {
    let output = source_image::execute_module(source_image::module(T5575_SOURCE), |_| {});
    assert_eq!(
        output.status.code(),
        Some(77),
        "stderr={:?}",
        String::from_utf8_lossy(&output.stderr)
    );
}

const T5574_PROVEN_SOURCE: &str = r#"
type ProofBytes is [Byte; 8];

type ProveResult is {
    proof: ProofBytes,
    tag: Int,
};

fn slice_sum(s: &[Byte]) -> Int {
    let mut sum = 0;
    let mut i = 0;
    while i < s.len() {
        sum = sum + (s[i] as Int);
        i = i + 1;
    }
    sum + s.len() * 10
}

fn build_proof(base: Int) -> ProofBytes {
    let mut out: [Byte; 8] = [0_u8; 8];
    out[0] = (base + 1) as Byte;
    out[1] = (base + 2) as Byte;
    out[2] = (base + 3) as Byte;
    out[3] = (base + 4) as Byte;
    out
}

fn make_result(base: Int) -> ProveResult {
    ProveResult {
        proof: build_proof(base),
        tag: 7,
    }
}

fn read_param_proof(r: ProveResult) -> Int {
    let s = &r.proof[..];
    slice_sum(s)
}

fn main() -> Int {
    // 1. Direct local New + SetF -> GetF -> RefSlice
    let local = ProveResult {
        proof: [1_u8, 2_u8, 3_u8, 4_u8, 0_u8, 0_u8, 0_u8, 0_u8],
        tag: 1,
    };
    let a = slice_sum(&local.proof[..]);
    // a = (1+2+3+4) + 8*10 = 90

    // 2. Constructor Call (with args!) -> GetF -> RefSlice
    let made = make_result(0);
    let b = slice_sum(&made.proof[..]);
    // b = 90

    // 3. Sealed parameter record -> GetF -> RefSlice
    let c = read_param_proof(make_result(0));
    // c = 90

    if a == 90 && b == 90 && c == 90 { 42 } else { 1 }
}
"#;

#[test]
fn t5574_proven_record_byte_array_field_refslice_lowers_and_verifies() {
    let wire = compile_wire(T5574_PROVEN_SOURCE);
    for triple in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
        let context = Context::create();
        let config = LoweringConfig::debug("t5574_proven")
            .with_debug_info(false)
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&wire)
            .unwrap_or_else(|e| panic!("target {triple}: T5574 proven lowering failed: {e}"));
        lowering.module().verify().expect("verify LLVM IR");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn t5574_proven_record_byte_array_field_refslice_executes_natively() {
    let output = source_image::execute_module(source_image::module(T5574_PROVEN_SOURCE), |_| {});
    assert_eq!(
        output.status.code(),
        Some(42),
        "stderr={:?}",
        String::from_utf8_lossy(&output.stderr)
    );
}

const T5574_UNPROVED_SOURCE: &str = r#"
type ProofBytes is [Byte; 8];

type UnprovedBox is {
    proof: ProofBytes,
    tag: Int,
};

// Library-style unsealed public entry (no `main`, so reachability lowers it):
// `r` has no sealed producer, so `GetF -> RefSlice` on `r.proof` MUST fail closed
// with `UnprovenArrayStorage` rather than silently reading bytes 8..16 as a List header.
public fn unproved_field_slice(r: UnprovedBox) -> Int {
    let s = &r.proof[..];
    s.len()
}
"#;

#[test]
fn t5574_unproved_record_byte_array_field_refslice_fails_closed() {
    let wire = compile_wire(T5574_UNPROVED_SOURCE);
    let context = Context::create();
    let config = LoweringConfig::debug("t5574_unproved").with_debug_info(false);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    let err = lowering
        .lower_module(&wire)
        .expect_err("T5574 negative control: unproved GetF -> RefSlice MUST fail closed");
    assert!(
        matches!(err, LlvmLoweringError::UnprovenArrayStorage(_)),
        "expected LlvmLoweringError::UnprovenArrayStorage, got: {err:?}"
    );
}

#[test]
fn borrowed_byte_field_slice_after_loop_uses_the_proved_extent() {
    use verum_llvm::values::AnyValue;
    let source = r#"
type Packet is { tag: Int, bytes: [Byte; 8] };
fn window(p: &mut Packet, start: Int, end: Int) -> Int {
    let mut i = 0;
    while i < start { i = i + 1; }
    let segment = &p.bytes[i..end];
    segment.len()
}
fn main() -> Int {
    let mut packet = Packet { tag: 1, bytes: [7_u8; 8] };
    let width = window(&mut packet, 2, 7);
    if width == 5 { 73 } else { 1 }
}
"#;
    let wire = compile_wire(source);
    let context = Context::create();
    let config = LoweringConfig::debug("borrowed_field").with_debug_info(false);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering
        .lower_module(&wire)
        .expect("packed byte field with dynamic bounds");
    lowering.module().verify().expect("complete LLVM image");
    let text = lowering
        .module()
        .get_function("window")
        .unwrap()
        .print_to_string();
    let ir = text.to_str().unwrap();
    for check in [
        "slice_start_valid",
        "slice_remaining",
        "slice_len_valid",
        "slice_range_valid",
        "array_storage_invalid",
        "rs_sbase",
    ] {
        assert!(ir.contains(check), "missing {check}: {ir}");
    }
    assert!(!ir.contains("rs_classify"), "{ir}");
    #[cfg(target_os = "macos")]
    source_image::run(source);
}
