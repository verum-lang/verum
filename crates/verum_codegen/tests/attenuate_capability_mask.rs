#![cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;

use source_image::{execute_module, module, run as native};
use verum_codegen::llvm::{LlvmLoweringError, LoweringConfig, VbcToLlvmLowering, verum_llvm};
use verum_vbc::{
    FunctionId, Instruction, Reg, VbcModule, bytecode::encode_instruction,
    module::FunctionDescriptor, types::{TypeId, TypeRef},
};

fn assert_native_readonly_abort(source: &str, label: &str) {
    let out = execute_module(module(source), |_| {});
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && stderr.contains("CBGR: write through a read-only reference"),
        "{label}: expected native readonly abort, status={:?}, stderr={stderr}",
        out.status
    );
}

#[test]
fn native_attenuate_preserves_writes_and_reads_independent_of_string_table() {
    for padding in [
        "",
        r#"fn pad_1() -> Text { "offset_odd" }"#,
        r#"fn pad_1() -> Text { "a" } fn pad_2() -> Text { "b" }"#,
    ] {
        native(&format!(
            r#"
            {padding}
            fn main() -> Int {{
                let mut x = 10;
                let r = &mut x;
                let rw = r.attenuate(Capability.ReadWrite);
                *rw = 73;
                let ro = r.attenuate(Capability.ReadOnly);
                *ro
            }}
            "#
        ));
    }
}

#[test]
fn native_attenuate_rejects_write_through_readonly_reference() {
    assert_native_readonly_abort(
        r#"
        fn main() -> Int {
            let mut x = 10;
            let r = &mut x;
            let ro = r.attenuate(Capability.ReadOnly);
            *ro = 99;
            x
        }
        "#,
        "ReadOnly direct write",
    );
}

#[test]
fn native_attenuate_rejects_write_widening_from_immutable_ref_and_param_and_chain() {
    assert_native_readonly_abort(
        r#"
        fn main() -> Int {
            let x = 10;
            let r = &x;
            let w = r.attenuate(Capability.ReadWrite);
            *w = 99;
            x
        }
        "#,
        "widen local &x",
    );

    assert_native_readonly_abort(
        r#"
        fn try_widen(r: &Int) -> Int {
            let w = r.attenuate(Capability.ReadWrite);
            *w = 99;
            *r
        }
        fn main() -> Int {
            let x = 10;
            try_widen(&x)
        }
        "#,
        "widen immutable &Int parameter",
    );

    assert_native_readonly_abort(
        r#"
        fn main() -> Int {
            let mut x = 10;
            let r = &mut x;
            let ro = r.attenuate(Capability.ReadOnly);
            let w = ro.attenuate(Capability.ReadWrite);
            *w = 99;
            x
        }
        "#,
        "widen chained ReadOnly -> ReadWrite",
    );
}

#[test]
fn native_attenuate_preserves_field_reference_readonly_enforcement() {
    native(
        r#"
        type Boxed is { value: Int };
        fn main() -> Int {
            let mut b = Boxed { value: 10 };
            let r = &mut b.value;
            let ro = r.attenuate(Capability.ReadOnly);
            *r = 73;
            *ro
        }
        "#,
    );

    assert_native_readonly_abort(
        r#"
        type Boxed is { value: Int };
        fn main() -> Int {
            let mut b = Boxed { value: 10 };
            let r = &mut b.value;
            let ro = r.attenuate(Capability.ReadOnly);
            *ro = 99;
            b.value
        }
        "#,
        "ReadOnly field reference write",
    );
}

#[test]
fn native_lowering_rejects_unsupported_attenuate_wire_masks() {
    for bad_mask in [0x00u32, 0x02, 0x04, 0xFF] {
        let mut wire = VbcModule::new("bad_attenuate_native".to_string());
        let name = wire.intern_string("main");
        let instructions = vec![
            Instruction::LoadI { dst: Reg(0), value: 1 },
            Instruction::Attenuate {
                dst: Reg(1),
                context: Reg(0),
                capabilities: bad_mask,
            },
            Instruction::Ret { value: Reg(1) },
        ];
        let mut bc = Vec::new();
        for ins in &instructions {
            encode_instruction(ins, &mut bc);
        }
        let mut desc = FunctionDescriptor::new(name);
        desc.id = FunctionId(0);
        desc.bytecode_offset = 0;
        desc.bytecode_length = bc.len() as u32;
        desc.register_count = 2;
        desc.return_type = TypeRef::Concrete(TypeId::INT);
        desc.instructions = Some(instructions);
        wire.bytecode = bc;
        wire.add_function(desc);

        let context = verum_llvm::context::Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("bad_attenuate").with_debug_info(false),
        );
        let err = lowering
            .lower_module(&wire)
            .expect_err(&format!("native lowering must reject mask 0x{bad_mask:x}"));
        assert!(
            matches!(err, LlvmLoweringError::UnsupportedInstruction(ref msg) if msg.contains("unsupported VBC Attenuate capability mask")),
            "unexpected lowering error for 0x{bad_mask:x}: {err:?}"
        );
    }
}
