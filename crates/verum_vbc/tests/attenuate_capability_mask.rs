#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    ATTENUATE_READ_ONLY, ATTENUATE_READ_WRITE, FunctionId, Instruction, Reg, VbcModule,
    bytecode::{decode_instruction, decode_instructions, encode_instruction},
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, InterpreterError},
    module::FunctionDescriptor,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    value::{Capabilities, FatRef, Value},
};

fn compile_source(source: &str) -> Result<VbcModule, verum_vbc::codegen::CodegenError> {
    let ast = Parser::new(source).parse_module().expect("parse source");
    VbcCodegen::new().compile_module(&ast)
}

fn roundtrip_wire(module: &VbcModule) -> VbcModule {
    let bytes = serialize_module(module).expect("serialize");
    deserialize_module_validated(&bytes).expect("deserialize validated")
}

fn collect_attenuate_masks(module: &VbcModule, fn_name: &str) -> Vec<u32> {
    let func_id = module.find_function_by_name(fn_name).expect("find fn");
    let func = module.get_function(func_id).expect("fn descriptor");
    let start = func.bytecode_offset as usize;
    let end = start + func.bytecode_length as usize;
    let instrs = decode_instructions(&module.bytecode[start..end]).expect("decode fn");
    instrs
        .into_iter()
        .filter_map(|ins| match ins {
            Instruction::Attenuate { capabilities, .. } => Some(capabilities),
            _ => None,
        })
        .collect()
}

fn execute_main(module: VbcModule) -> Result<Value, InterpreterError> {
    let entry = module.find_function_by_name("main").expect("main");
    let mut vm = Interpreter::try_new_validated(module.into()).expect("validated vm");
    vm.execute_function(entry)
}

#[test]
fn string_table_offsets_never_change_attenuate_mask_or_write_permission() {
    let padding_variants = [
        "",
        r#"fn pad_a() -> Text { "alpha" }"#,
        r#"fn pad_a() -> Text { "alpha" } fn pad_b() -> Text { "beta" }"#,
        r#"fn pad_a() -> Text { "alpha" } fn pad_b() -> Text { "beta" } fn pad_c() -> Text { "gamma" }"#,
    ];

    for (idx, padding) in padding_variants.iter().enumerate() {
        let rw_src = format!(
            r#"
            {padding}
            fn main() -> Int {{
                let mut x = 10;
                let r = &mut x;
                let rw = r.attenuate(Capability.ReadWrite);
                *rw = 73;
                x
            }}
            "#
        );
        let rw_mod = compile_source(&rw_src).expect("compile ReadWrite");
        assert_eq!(
            collect_attenuate_masks(&rw_mod, "main"),
            vec![ATTENUATE_READ_WRITE],
            "padding variant {idx} shifted ReadWrite mask"
        );
        for (layer, img) in [("source", rw_mod.clone()), ("wire", roundtrip_wire(&rw_mod))] {
            assert_eq!(
                execute_main(img).expect(layer).try_as_i64(),
                Some(73),
                "padding {idx} {layer} ReadWrite"
            );
        }

        let ro_read_src = format!(
            r#"
            {padding}
            fn main() -> Int {{
                let mut x = 73;
                let r = &mut x;
                let ro = r.attenuate(Capability.ReadOnly);
                *ro
            }}
            "#
        );
        let ro_read_mod = compile_source(&ro_read_src).expect("compile ReadOnly read");
        assert_eq!(
            collect_attenuate_masks(&ro_read_mod, "main"),
            vec![ATTENUATE_READ_ONLY],
            "padding variant {idx} shifted ReadOnly mask"
        );
        for (layer, img) in [
            ("source", ro_read_mod.clone()),
            ("wire", roundtrip_wire(&ro_read_mod)),
        ] {
            assert_eq!(
                execute_main(img).expect(layer).try_as_i64(),
                Some(73),
                "padding {idx} {layer} ReadOnly read"
            );
        }

        let ro_write_src = format!(
            r#"
            {padding}
            fn main() -> Int {{
                let mut x = 10;
                let r = &mut x;
                let ro = r.attenuate(Capability.ReadOnly);
                *ro = 99;
                x
            }}
            "#
        );
        let ro_write_mod = compile_source(&ro_write_src).expect("compile ReadOnly write");
        assert_eq!(
            collect_attenuate_masks(&ro_write_mod, "main"),
            vec![ATTENUATE_READ_ONLY],
            "padding variant {idx} shifted ReadOnly write mask"
        );
        for (layer, img) in [
            ("source", ro_write_mod.clone()),
            ("wire", roundtrip_wire(&ro_write_mod)),
        ] {
            let err = execute_main(img).expect_err("ReadOnly write must be rejected");
            assert!(
                matches!(err, InterpreterError::CapabilityDenied { .. }),
                "padding {idx} {layer}: expected CapabilityDenied, got {err:?}"
            );
        }
    }
}

#[test]
fn lattice_join_and_admin_preserve_writes_without_widening_readonly() {
    for expr in [
        "r.attenuate(Capability.ReadOnly | Capability.WriteOnly)",
        "r.attenuate(Capability.Admin)",
        "r.attenuate(Capability.ReadWrite)",
    ] {
        let src = format!(
            r#"
            fn main() -> Int {{
                let mut x = 1;
                let r = &mut x;
                let w = {expr};
                *w = 73;
                x
            }}
            "#
        );
        let m = compile_source(&src).expect("compile join");
        assert_eq!(collect_attenuate_masks(&m, "main"), vec![ATTENUATE_READ_WRITE]);
        assert_eq!(execute_main(roundtrip_wire(&m)).unwrap().try_as_i64(), Some(73));
    }

    // No write widening from an immutable `&x` reference.
    let widen_ref_src = r#"
        fn main() -> Int {
            let x = 10;
            let r = &x;
            let w = r.attenuate(Capability.ReadWrite);
            *w = 99;
            x
        }
    "#;
    let widen_ref_mod = compile_source(widen_ref_src).expect("compile widen ref");
    let err = execute_main(roundtrip_wire(&widen_ref_mod)).expect_err("must reject write widening");
    assert!(
        matches!(err, InterpreterError::CapabilityDenied { .. }),
        "expected CapabilityDenied, got {err:?}"
    );

    // No write widening from chained ReadOnly -> ReadWrite attenuation.
    let chained_src = r#"
        fn main() -> Int {
            let mut x = 10;
            let r = &mut x;
            let ro = r.attenuate(Capability.ReadOnly);
            let w = ro.attenuate(Capability.ReadWrite);
            *w = 99;
            x
        }
    "#;
    let chained_mod = compile_source(chained_src).expect("compile chained");
    assert_eq!(
        collect_attenuate_masks(&chained_mod, "main"),
        vec![ATTENUATE_READ_ONLY, ATTENUATE_READ_WRITE]
    );
    let err = execute_main(roundtrip_wire(&chained_mod)).expect_err("must reject chained widening");
    assert!(
        matches!(err, InterpreterError::CapabilityDenied { .. }),
        "expected CapabilityDenied, got {err:?}"
    );
}

#[test]
fn attenuate_enforces_readonly_on_projected_field_and_fat_slice_carriers() {
    // Field borrow (ProjectedSlot / ThinRef) attenuated to ReadOnly cannot write,
    // while sibling mutable borrow of the same record stays writable.
    let field_read_src = r#"
        type Boxed is { value: Int };
        fn main() -> Int {
            let mut b = Boxed { value: 10 };
            let r = &mut b.value;
            let ro = r.attenuate(Capability.ReadOnly);
            *r = 73;
            *ro
        }
    "#;
    let field_read = compile_source(field_read_src).expect("compile field read");
    assert_eq!(
        execute_main(roundtrip_wire(&field_read)).unwrap().try_as_i64(),
        Some(73)
    );

    let field_write_src = r#"
        type Boxed is { value: Int };
        fn main() -> Int {
            let mut b = Boxed { value: 10 };
            let r = &mut b.value;
            let ro = r.attenuate(Capability.ReadOnly);
            *ro = 99;
            b.value
        }
    "#;
    let field_write = compile_source(field_write_src).expect("compile field write");
    let err = execute_main(roundtrip_wire(&field_write)).expect_err("ReadOnly field write must fail");
    assert!(
        matches!(err, InterpreterError::CapabilityDenied { .. }),
        "expected CapabilityDenied on field ref, got {err:?}"
    );

    // Direct FatRef carrier test via bytecode: Attenuate(ReadOnly) strips WRITE from FatRef,
    // and Attenuate(ReadWrite) does not restore it.
    let mut module = VbcModule::new("fat_ref_attenuate".to_string());
    let name = module.intern_string("main");
    let mut bc = Vec::new();
    encode_instruction(
        &Instruction::Attenuate {
            dst: Reg(1),
            context: Reg(0),
            capabilities: ATTENUATE_READ_ONLY,
        },
        &mut bc,
    );
    encode_instruction(
        &Instruction::Attenuate {
            dst: Reg(2),
            context: Reg(1),
            capabilities: ATTENUATE_READ_WRITE,
        },
        &mut bc,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut bc);
    let mut desc = FunctionDescriptor::new(name);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = bc.len() as u32;
    desc.register_count = 4;
    desc.return_type = TypeRef::Concrete(TypeId::UNIT);
    module.bytecode = bc;
    module.add_function(desc);

    let wire = roundtrip_wire(&module);
    let mut vm = Interpreter::try_new_validated(wire.into()).expect("vm");
    let mut backing: [i64; 2] = [11, 22];
    let fat = FatRef::slice(backing.as_mut_ptr() as *mut u8, 1, 0, Capabilities::MUT_EXCLUSIVE, 2);
    assert_ne!(fat.thin.capabilities().0 & Capabilities::WRITE, 0);
    let out = vm
        .execute_function_with_args(FunctionId(0), &[Value::from_fat_ref(fat)])
        .expect("execute fat attenuate");
    assert!(out.is_fat_ref());
    assert_eq!(
        out.as_fat_ref().thin.capabilities().0 & Capabilities::WRITE,
        0,
        "FatRef WRITE must stay stripped"
    );
    assert_ne!(
        out.as_fat_ref().thin.capabilities().0 & Capabilities::READ,
        0,
        "FatRef READ must stay intact"
    );
}

#[test]
fn unsupported_capabilities_and_forged_wire_masks_are_rejected_explicitly() {
    for cap in [
        "Capability.WriteOnly",
        "Capability.Network",
        "Capability.Query",
        "Capability.Execute",
        "Capability.FileSystem",
        "Capability.CustomCap",
        "Capability.ReadOnly | Capability.Query",
    ] {
        let src = format!(
            r#"
            fn main() -> Int {{
                let mut x = 1;
                let r = &mut x;
                let bad = r.attenuate({cap});
                *bad
            }}
            "#
        );
        let err = compile_source(&src)
            .expect_err(&format!("codegen must reject unsupported capability {cap}"));
        assert!(
            err.to_string().contains("unsupported capability"),
            "unexpected error for {cap}: {err}"
        );
    }

    // Forged wire masks must be rejected by both bytecode decode and interpreter.
    for bad_mask in [0x00u32, 0x02, 0x04, 0x07, 0x10, 0xFF] {
        let mut bytes = Vec::new();
        encode_instruction(
            &Instruction::Attenuate {
                dst: Reg(1),
                context: Reg(0),
                capabilities: bad_mask,
            },
            &mut bytes,
        );
        let mut offset = 0;
        let dec_err = decode_instruction(&bytes, &mut offset)
            .expect_err(&format!("decode must reject mask 0x{bad_mask:x}"));
        assert!(
            dec_err.to_string().contains("unsupported VBC Attenuate capability mask"),
            "unexpected decode error for 0x{bad_mask:x}: {dec_err}"
        );

        let mut module = VbcModule::new("forged_attenuate".to_string());
        let name = module.intern_string("main");
        encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut bytes);
        let mut desc = FunctionDescriptor::new(name);
        desc.id = FunctionId(0);
        desc.bytecode_offset = 0;
        desc.bytecode_length = bytes.len() as u32;
        desc.register_count = 2;
        module.bytecode = bytes;
        module.add_function(desc);

        // Even bypassing module validation via Interpreter::new, dispatch rejects the mask.
        let mut vm = Interpreter::new(module.into());
        let rt_err = vm
            .execute_function(FunctionId(0))
            .expect_err(&format!("interpreter must reject mask 0x{bad_mask:x}"));
        assert!(
            matches!(rt_err, InterpreterError::InvalidOperand { ref message } if message.contains("unsupported VBC Attenuate capability mask")),
            "unexpected interpreter error for 0x{bad_mask:x}: {rt_err:?}"
        );
    }
}
