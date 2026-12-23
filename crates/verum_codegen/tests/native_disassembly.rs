//! VM and native listings must describe the same wire bytes. An uncalled
//! target contains a jump whose wire displacement differs from its IR index.
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::context::Context;
use verum_vbc::{
    Instruction as I, VbcModule, bytecode,
    deserialize::deserialize_module_validated,
    disassemble::runtime_listing,
    instruction::{Reg, SysSubOpcode},
    module::{FunctionDescriptor, FunctionId},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn append(m: &mut VbcModule, name: &str, body: &[I]) {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.instructions = Some(body.to_vec());
    f.register_count = 3;
    f.bytecode_offset = m.bytecode.len() as u32;
    let mut encoded = body.to_vec();
    bytecode::fixup_jump_offsets(&mut encoded);
    for op in &encoded {
        bytecode::encode_instruction(op, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.header.function_table_count = f.id.0 + 1;
    m.add_function(f);
}

fn program(id: i64, inspect: bool) -> VbcModule {
    let mut m = VbcModule::new("native-listing".into());
    let load = I::LoadI {
        dst: Reg(0),
        value: id,
    };
    let ret = I::Ret { value: Reg(0) };
    if inspect {
        let op = I::SysExtended {
            sub_op: SysSubOpcode::DebugDisassemble.to_byte(),
            operands: vec![1, 0],
        };
        append(
            &mut m,
            "main",
            &[
                load,
                op.clone(),
                I::DebugPrint { value: Reg(1) },
                op,
                I::LoadI {
                    dst: Reg(0),
                    value: 73,
                },
                ret,
            ],
        );
    } else {
        append(&mut m, "main", &[load, ret]);
    }
    append(
        &mut m,
        "selected",
        &[
            I::Jmp { offset: 2 },
            I::LoadI {
                dst: Reg(1),
                value: 913,
            },
            I::LoadI {
                dst: Reg(1),
                value: 37,
            },
            I::Ret { value: Reg(1) },
        ],
    );
    append(
        &mut m,
        "neighbor",
        &[
            I::LoadI {
                dst: Reg(0),
                value: 55,
            },
            I::Ret { value: Reg(0) },
        ],
    );
    m
}

fn wire(m: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(m).unwrap()).unwrap()
}

#[test]
fn listing_is_lazy_read_only_and_byte_exact_on_both_targets() {
    for inspect in [true, false] {
        let direct = program(1, inspect);
        let archived = wire(&direct);
        let expected = runtime_listing(&archived, FunctionId(1)).unwrap().unwrap();
        assert!(expected.contains("LOAD_I    r1, 37") && expected.contains("JMP"));
        for m in [&direct, &archived] {
            for target in ["x86_64-unknown-linux-gnu", "aarch64-apple-darwin"] {
                let context = Context::create();
                let mut backend = VbcToLlvmLowering::new(
                    &context,
                    LoweringConfig::debug("listing")
                        .with_debug_info(false)
                        .with_target(target),
                );
                backend.lower_module(m).unwrap();
                let llvm = backend.module();
                llvm.verify().unwrap();
                let offsets = llvm.get_global("verum.vbc.listing.offsets");
                let blob = llvm.get_global("verum.vbc.listing.bytes");
                if !inspect {
                    assert!(offsets.is_none() && blob.is_none());
                    continue;
                }
                let blob = blob.unwrap();
                assert!(blob.is_constant() && offsets.unwrap().is_constant());
                assert!(llvm.get_global("verum.vbc.listing.bytes.1").is_none());
                let bytes = blob.get_initializer().unwrap().into_array_value();
                let data = bytes.as_const_string().unwrap();
                let mut entries = data.split(|b| *b == 0);
                assert_eq!(entries.nth(1), Some(expected.as_bytes()), "{target}");
                assert!(entries.next().unwrap().starts_with(b"; fn neighbor("));
                assert_eq!(entries.next(), Some(&[][..]));
                assert_eq!(entries.next(), None);
            }
        }
    }
}

#[test]
fn lowering_rejects_old_version_bad_registers_and_trailing_operands() {
    for bytes in [
        &[][..],
        &[1],
        &[1, 0, 2],
        &[1, 0x80, 0],
        &[1, 3],
        &[3, 0],
        &[1, 0],
    ] {
        let mut m = program(1, true);
        if bytes == [1, 0] {
            m.header.version_minor = verum_vbc::format::DISASSEMBLY_VERSION - 1;
        } else {
            let I::SysExtended { operands, .. } =
                &mut m.functions[0].instructions.as_mut().unwrap()[1]
            else {
                unreachable!()
            };
            *operands = bytes.into();
        }
        let context = Context::create();
        let mut backend = VbcToLlvmLowering::new(&context, LoweringConfig::new("invalid"));
        assert!(backend.lower_module(&m).is_err(), "{bytes:?}");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_guest_prints_only_the_selected_text_and_refuses_invalid_ids() {
    for id in [1, 2, 3, -1, 1_i64 << 32] {
        let image = wire(&program(id, true));
        let expected = u32::try_from(id)
            .ok()
            .and_then(|n| runtime_listing(&image, FunctionId(n)).unwrap());
        let result = source_image::execute_module(image, |_| {});
        if let Some(listing) = expected {
            assert_eq!(result.status.code(), Some(73), "{result:?}");
            assert_eq!(result.stdout, format!("{listing}\n").as_bytes());
        } else {
            assert!(
                !result.status.success() && result.stdout.is_empty(),
                "{id}: {result:?}"
            );
            assert!(
                verum_common::Text::from_utf8_lossy(&result.stderr)
                    .contains(verum_vbc::disassemble::INVALID_FUNCTION),
                "{id}: {result:?}"
            );
        }
    }
}
