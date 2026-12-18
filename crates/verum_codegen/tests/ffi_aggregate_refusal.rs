//! Native aggregate adaptation must be explicit, never a pointer to the header.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_vbc::codegen::VbcCodegen;

#[test]
fn native_layouts_requiring_field_adaptation_are_refused() {
    for (fields, values) in [
        ("a: Int32, b: Int64", "a: 1 as Int32, b: 2 as Int64"),
        ("a: [Int64; 2]", "a: [1 as Int64, 2 as Int64]"),
    ] {
        let source = format!(
            r#"
            type Packet is {{ {fields} }};
            extern "C" {{ fn inspect_packet(packet: &unsafe Packet) -> Int32; }}
            fn main() -> Int32 {{
                let packet = Packet {{ {values} }};
                unsafe {{ inspect_packet(&packet) }}
            }}
        "#
        );
        let module = VbcCodegen::new()
            .compile_module(&Parser::new(&source).parse_module().unwrap())
            .unwrap();
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("aggregate-refusal").with_debug_info(false),
        );
        let error = lower
            .lower_module(&module)
            .expect_err("unsupported layout must refuse AOT");
        assert!(
            error
                .to_string()
                .contains("native FFI aggregate requires field adaptation"),
            "{error}"
        );
    }
}

#[test]
fn only_a_proven_null_can_skip_an_unsupported_borrowed_record_layout() {
    use verum_vbc::{
        VbcModule,
        deserialize::deserialize_module_validated,
        module::{CType, FfiOwnership},
        serialize::serialize_module,
    };

    fn build(body: &str) -> [VbcModule; 2] {
        // Like SECURITY_ATTRIBUTES, the middle pointer makes this an
        // unsupported non-null layout for the integer-only adapter.
        let source = format!(
            r#"@repr(C) type Packet is {{ length: UInt32, owner: *mut Byte, shared: Int32 }};
               extern "system" {{ fn inspect_optional(packet: &unsafe Packet) -> Int32; }}
               {body}"#
        );
        let module = VbcCodegen::new()
            .compile_module(&Parser::new(&source).parse_module().unwrap())
            .unwrap();
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        [module, wire]
    }

    fn lower(module: &VbcModule) -> Result<verum_common::Text, verum_common::Text> {
        let context = Context::create();
        let mut native = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("optional-record")
                .with_target("x86_64-pc-windows-msvc")
                .with_debug_info(false),
        );
        native
            .lower_module(module)
            .map_err(|e| verum_common::Text::from(e.to_string()))?;
        native.module().verify().unwrap();
        Ok(verum_common::Text::from(
            native.module().print_to_string().to_str().unwrap(),
        ))
    }

    fn refused(module: &VbcModule) {
        let error = lower(module).expect_err("no admissible record adaptation");
        assert!(
            error
                .as_str()
                .contains("native FFI aggregate requires field adaptation"),
            "{error}"
        );
    }

    for module in build("fn main() -> Int32 { unsafe { inspect_optional(0 as &unsafe Packet) } }") {
        let id = module.find_ffi_symbol("inspect_optional").unwrap().0 as usize;
        let signature = &module.ffi_symbols[id].signature;
        assert_eq!(signature.param_types.as_slice(), &[CType::StructPtr]);
        let layout = &module.ffi_layouts[usize::from(signature.param_layout_indices[0].unwrap())];
        assert_eq!(layout.fields[1].c_type, CType::Ptr);
        let ir = lower(&module).unwrap();
        assert!(
            ir.as_str().lines().any(|line| line.contains("call ")
                && line.contains("@inspect_optional(")
                && line.contains(" null")),
            "{ir}"
        );

        let mut shared = module.clone();
        shared.ffi_symbols[id].ownership = FfiOwnership::Shared;
        refused(&shared);
        let mut variadic = module;
        variadic.ffi_symbols[id].signature.is_variadic = true;
        refused(&variadic);
    }
    for body in [
        "fn main() -> Int32 {
            let packet = Packet { length: 24_u32, owner: 0 as *mut Byte, shared: 0_i32 };
            unsafe { inspect_optional(&packet) }
        }",
        "public fn inspect_external(input: &unsafe Packet) -> Int32 {
            unsafe { inspect_optional(input) }
        }",
    ] {
        for module in build(body) {
            refused(&module);
        }
    }
}
