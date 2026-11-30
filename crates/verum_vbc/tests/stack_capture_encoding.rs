use verum_vbc::{
    VbcModule,
    bytecode::encode_instructions,
    format::BACKTRACE_FRAMES_VERSION,
    instruction::{Instruction, Reg, SysSubOpcode},
    interpreter::Interpreter,
    module::{FunctionDescriptor, FunctionId},
    types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind},
    validate::validate_module,
};

fn image(minor: u16, operands: &[u8]) -> VbcModule {
    let mut module = VbcModule::new("capture_encoding".into());
    module.header.version_minor = minor;
    let name = module.intern_string("capture_encoding.run");
    let body = [
        Instruction::SysExtended {
            sub_op: SysSubOpcode::BacktraceFrames.to_byte(),
            operands: operands.to_vec(),
        },
        Instruction::Ret { value: Reg(0) },
    ];
    encode_instructions(&body, &mut module.bytecode);
    module.add_function(FunctionDescriptor {
        name,
        register_count: 1,
        bytecode_length: module.bytecode.len() as u32,
        ..Default::default()
    });
    module.header.function_table_count = module.functions.len() as u32;
    module
}

#[test]
fn stack_capture_is_versioned_and_has_one_writable_destination() {
    let minor = BACKTRACE_FRAMES_VERSION;
    validate_module(&image(minor, &[0])).unwrap();
    for (version, operands, expected) in [
        (minor - 1, &[0][..], "stack capture requires"),
        (minor, &[1], "register"),
        (minor, &[], "end of"),
        (minor, &[0, 0], "unexpected operands"),
    ] {
        let error = validate_module(&image(version, operands)).unwrap_err();
        assert!(
            error.to_string().to_lowercase().contains(expected),
            "{error}"
        );
    }
}

#[test]
fn capture_checks_the_record_owner_and_layout_after_archive_promotion() {
    for (owner, name, fields, accepted) in [
        (
            "core.base.error",
            "StackFrame",
            &["function", "file", "line", "column"][..],
            true,
        ),
        (
            "core.base.error",
            "core.base.error.StackFrame",
            &["function", "file", "line", "column"],
            true,
        ),
        (
            "foreign",
            "core.base.error.StackFrame",
            &["function", "file", "line", "column"],
            false,
        ),
        (
            "core.base.error",
            "foreign.StackFrame",
            &["function", "file", "line", "column"],
            false,
        ),
        (
            "core.base.error",
            "StackFrame",
            &["line", "file", "function", "column"],
            false,
        ),
    ] {
        let mut module = image(BACKTRACE_FRAMES_VERSION, &[0]);
        let owner = module.intern_string(owner);
        let declaration = module.intern_string(name);
        let fields = fields
            .iter()
            .map(|field| FieldDescriptor {
                name: module.intern_string(field),
                ..Default::default()
            })
            .collect();
        module.add_type(TypeDescriptor {
            id: TypeId(TypeId::FIRST_USER),
            name: declaration,
            origin_module: Some(owner),
            kind: TypeKind::Record,
            fields,
            ..Default::default()
        });
        module.header.type_table_count = module.types.len() as u32;
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let result = vm.execute_function(FunctionId(0));
        if accepted {
            assert!(result.is_ok(), "{name}: {result:?}");
        } else {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("core.base.error.StackFrame")
            );
        }
    }
}
