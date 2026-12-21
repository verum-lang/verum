//! Source layouts, archived carriers and live VM allocations must agree at FFI.
#![cfg(all(feature = "codegen", feature = "ffi"))]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen,
    ffi::runtime::{marshal_c_to_verum_struct_at, marshal_verum_struct_to_c},
    interpreter::Interpreter,
    module::VbcModule,
    types::TypeId,
};

const SOURCE: &str = r#"
    type Pair is { key: Int16, value: UInt64 };
    type Packet is {
        lead: UInt8, words: [Int32; 3], pairs: [Pair; 2],
        grid: [[UInt16; 2]; 2], tail: UInt64,
    };
    extern "C" { fn inspect_packet(packet: &unsafe Packet) -> Int32; }
    fn make_packet() -> Packet {
        Packet {
            lead: 7 as UInt8,
            words: [-7 as Int32, 23 as Int32, 99 as Int32],
            pairs: [Pair { key: -2 as Int16, value: 41 as UInt64 },
                    Pair { key: 5 as Int16, value: 73 as UInt64 }],
            grid: [[1 as UInt16, 2 as UInt16], [3 as UInt16, 4 as UInt16]],
            tail: 9007199254740993 as UInt64,
        }
    }
"#;

fn compile(source: &str) -> VbcModule {
    VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap()
}

#[repr(C)]
struct NativePair {
    key: i16,
    value: u64,
}
#[repr(C)]
struct NativePacket {
    lead: u8,
    words: [i32; 3],
    pairs: [NativePair; 2],
    grid: [[u16; 2]; 2],
    tail: u64,
}

#[test]
fn archived_inline_arrays_use_live_element_storage_in_both_directions() {
    let source = compile(SOURCE);
    let wire = verum_vbc::serialize::serialize_module(&source).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    for module in [source, decoded] {
        let layout = module
            .ffi_layouts
            .iter()
            .find(|layout| module.strings.get(layout.name) == Some("Packet"))
            .unwrap()
            .clone();
        assert_eq!(layout.size as usize, size_of::<NativePacket>());
        assert_eq!(layout.align as usize, align_of::<NativePacket>());
        for (field, offset) in layout.fields.iter().zip([
            std::mem::offset_of!(NativePacket, lead),
            std::mem::offset_of!(NativePacket, words),
            std::mem::offset_of!(NativePacket, pairs),
            std::mem::offset_of!(NativePacket, grid),
            std::mem::offset_of!(NativePacket, tail),
        ]) {
            assert_eq!(field.offset as usize, offset);
        }
        for index in [1, 2, 3] {
            let array = &module.ffi_layouts[layout.fields[index].nested_layout.unwrap() as usize];
            assert_eq!(array.verum_type, Some(TypeId::ARRAY));
        }
        let function = module.find_function_by_name("make_packet").unwrap();
        let module = Arc::new(module);
        let mut vm = Interpreter::new(module.clone());
        let object = vm.execute_function(function).unwrap();
        let mut bytes = [0u8; size_of::<NativePacket>()];
        // SAFETY: vm owns the complete aggregate until both transfers finish.
        unsafe {
            marshal_verum_struct_to_c(&layout, &module.ffi_layouts, object.as_ptr(), &mut bytes)
        }
        .unwrap();
        assert_eq!(bytes[0], 7);
        assert_eq!(i32::from_ne_bytes(bytes[4..8].try_into().unwrap()), -7);
        assert_eq!(i32::from_ne_bytes(bytes[8..12].try_into().unwrap()), 23);
        assert_eq!(i32::from_ne_bytes(bytes[12..16].try_into().unwrap()), 99);
        assert_eq!(i16::from_ne_bytes(bytes[16..18].try_into().unwrap()), -2);
        assert_eq!(u64::from_ne_bytes(bytes[24..32].try_into().unwrap()), 41);
        assert_eq!(i16::from_ne_bytes(bytes[32..34].try_into().unwrap()), 5);
        assert_eq!(u64::from_ne_bytes(bytes[40..48].try_into().unwrap()), 73);
        for (i, expected) in [1u16, 2, 3, 4].iter().enumerate() {
            assert_eq!(
                u16::from_ne_bytes(bytes[48 + i * 2..50 + i * 2].try_into().unwrap()),
                *expected
            );
        }
        assert_eq!(
            u64::from_ne_bytes(bytes[56..64].try_into().unwrap()),
            9007199254740993
        );
        bytes[8..12].copy_from_slice(&(-600i32).to_ne_bytes());
        bytes[40..48].copy_from_slice(&(u64::MAX - 7).to_ne_bytes());
        bytes[54..56].copy_from_slice(&65000u16.to_ne_bytes());
        // SAFETY: same live VM allocations and exact native buffer extent.
        unsafe {
            marshal_c_to_verum_struct_at(
                &layout,
                &module.ffi_layouts,
                bytes.as_ptr(),
                bytes.len(),
                object.as_ptr(),
                0,
                0,
            );
        }
        let mut roundtrip = [0u8; size_of::<NativePacket>()];
        // SAFETY: same live aggregate, untouched allocation ownership.
        unsafe {
            marshal_verum_struct_to_c(
                &layout,
                &module.ffi_layouts,
                object.as_ptr(),
                &mut roundtrip,
            )
        }
        .unwrap();
        assert_eq!(roundtrip, bytes);

        let mut invalid_layout = layout.clone();
        let mut invalid_children = module.ffi_layouts.clone();
        let words = &mut invalid_children[layout.fields[1].nested_layout.unwrap() as usize];
        words.fields.pop();
        words.size = 8;
        invalid_layout.fields[1].size = 8;
        let mut untouched = [0xa5u8; size_of::<NativePacket>()];
        // SAFETY: the allocation is live; only declared array extent is forged.
        assert!(
            unsafe {
                marshal_verum_struct_to_c(
                    &invalid_layout,
                    &invalid_children,
                    object.as_ptr(),
                    &mut untouched,
                )
            }
            .is_err()
        );
        assert!(untouched.iter().all(|byte| *byte == 0xa5));
    }
}

#[test]
fn aggregate_nesting_has_a_checked_bound_on_an_ordinary_stack() {
    for (depth, accepted) in [(6, true), (9, false)] {
        let mut ty = "UInt8".to_owned();
        for _ in 0..depth {
            ty = format!("[{ty}; 2]");
        }
        let source = format!(
            "type Packet is {{ data: {ty} }}; extern \"C\" {{ fn inspect_packet(p: &unsafe Packet); }}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let result = VbcCodegen::new().compile_module(&ast);
        assert_eq!(result.is_ok(), accepted, "depth {depth}: {result:?}");
    }
}

#[test]
fn invalid_array_extents_are_compile_errors() {
    for extent in ["0", "-1", "8192", "unresolved"] {
        let source = format!(
            "type Packet is {{ data: [Int64; {extent}] }}; extern \"C\" {{ fn inspect_packet(p: &unsafe Packet); }}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        assert!(
            VbcCodegen::new().compile_module(&ast).is_err(),
            "accepted {extent}"
        );
    }
}
#[test]
fn windows_pipe_attributes_marshal_the_declared_length_and_inheritance() {
    use verum_ast::{ItemKind, cfg::TargetConfig, decl::ImplKind, pretty::format_type};
    use verum_vbc::{
        codegen::CodegenConfig, deserialize::deserialize_module_validated, value::Value,
    };

    let mut source = Parser::new(include_str!("../../../core/sys/windows/kernel32.vr"))
        .parse_module()
        .unwrap();
    source.items.retain(|item| match &item.kind {
        ItemKind::Module(module) => module.items.is_none(),
        ItemKind::Type(declaration) => declaration.name.as_str() == "SecurityAttributes",
        ItemKind::Impl(block) => matches!(&block.kind, ImplKind::Inherent(ty)
            if format_type(ty).as_str() == "SecurityAttributes"),
        _ => false,
    });
    let config =
        CodegenConfig::new("").with_target(TargetConfig::for_target("x86_64-pc-windows-msvc"));
    let image = VbcCodegen::with_config(config)
        .compile_module(&source)
        .unwrap();
    let wire =
        deserialize_module_validated(&verum_vbc::serialize::serialize_module(&image).unwrap())
            .unwrap();
    for image in [image, wire] {
        let image = Arc::new(image);
        let layout = image
            .ffi_layouts
            .iter()
            .find(|layout| {
                image
                    .strings
                    .get(layout.name)
                    .is_some_and(|s| s.rsplit('.').next() == Some("SecurityAttributes"))
            })
            .expect("SECURITY_ATTRIBUTES has a declared C layout");
        assert_eq!((layout.size, layout.align), (24, 8));
        let offsets: verum_common::List<_> =
            layout.fields.iter().map(|field| field.offset).collect();
        assert_eq!(offsets.as_slice(), &[0, 8, 16]);
        for (method, arguments, inherited) in [
            ("default", &[][..], 0),
            ("with_inheritance", &[Value::from_bool(false)][..], 0),
            ("with_inheritance", &[Value::from_bool(true)][..], 1),
        ] {
            let suffix = format!("SecurityAttributes.{method}");
            let entry = image
                .functions
                .iter()
                .find(|function| {
                    image
                        .get_string(function.name)
                        .is_some_and(|name| name.ends_with(&suffix))
                })
                .expect("declared attributes constructor")
                .id;
            let mut interpreter = Interpreter::try_new_validated(image.clone()).unwrap();
            let record = interpreter
                .execute_function_with_args(entry, arguments)
                .unwrap();
            assert!(
                record.is_ptr()
                    && !record.is_nil()
                    && interpreter.state.heap.contains(record.as_ptr())
            );
            let mut bytes = [0u8; 24];
            // SAFETY: the live interpreter owns this record and the buffer spans its verified layout.
            unsafe {
                marshal_verum_struct_to_c(layout, &image.ffi_layouts, record.as_ptr(), &mut bytes)
            }
            .unwrap();
            assert_eq!(u32::from_ne_bytes(bytes[..4].try_into().unwrap()), 24);
            assert_eq!(u64::from_ne_bytes(bytes[8..16].try_into().unwrap()), 0);
            assert_eq!(
                i32::from_ne_bytes(bytes[16..20].try_into().unwrap()),
                inherited
            );
        }
    }
}

#[test]
fn explicit_record_alignment_controls_offsets_tail_padding_and_array_stride() {
    #[repr(C, align(32))]
    struct Cell {
        tag: u8,
        payload: i64,
    }
    #[repr(C)]
    struct Batch {
        lead: u8,
        cells: [Cell; 2],
        tail: u16,
    }

    let batch = "@repr(C) type Batch is { lead: Byte, cells: [Cell; 2], tail: UInt16 };";
    for attrs in [
        "@repr(C, align(32))",
        "@align(32) @repr(C)",
        "@repr(C, align = 32)",
        "@repr(align(32), C)",
    ] {
        let cell = format!("{attrs} type Cell is {{ tag: Byte, payload: Int64 }};");
        for source in [format!("{batch}\n{cell}"), format!("{cell}\n{batch}")] {
            let module = compile(&source);
            let restored = verum_vbc::deserialize::deserialize_module_validated(
                &verum_vbc::serialize::serialize_module(&module).unwrap(),
            )
            .unwrap();
            for image in [&module, &restored] {
                let layout = |name| {
                    image
                        .ffi_layouts
                        .iter()
                        .find(|layout| image.get_string(layout.name) == Some(name))
                        .unwrap()
                };
                let declared = image
                    .types
                    .iter()
                    .find(|ty| image.get_string(ty.name) == Some("Cell"))
                    .unwrap()
                    .declared_layout
                    .unwrap();
                assert_eq!((declared.size, declared.alignment), (32, 32));
                let cell = layout("Cell");
                assert_eq!(usize::from(cell.align), std::mem::align_of::<Cell>());
                assert_eq!(cell.size as usize, std::mem::size_of::<Cell>());
                assert_eq!(
                    cell.fields[1].offset as usize,
                    std::mem::offset_of!(Cell, payload)
                );
                let batch = layout("Batch");
                assert_eq!(usize::from(batch.align), std::mem::align_of::<Batch>());
                assert_eq!(batch.size as usize, std::mem::size_of::<Batch>());
                assert_eq!(
                    batch.fields[1].offset as usize,
                    std::mem::offset_of!(Batch, cells)
                );
                assert_eq!(
                    batch.fields[2].offset as usize,
                    std::mem::offset_of!(Batch, tail)
                );
                let array = &image.ffi_layouts[batch.fields[1].nested_layout.unwrap() as usize];
                assert_eq!(array.fields[1].offset as usize, std::mem::size_of::<Cell>());
            }
        }
    }

    let declaration =
        "const WIDTH: Int = 2; @repr(C, align(32)) type Counted is { items: [UInt16; WIDTH] };";
    for source in [declaration.to_owned(), format!("module nested {{ {declaration} }}")] {
        let counted = compile(&source);
        let layout = counted
            .ffi_layouts
            .iter()
            .find(|l| counted.get_string(l.name) == Some("Counted"))
            .unwrap();
        assert_eq!((layout.size, layout.align), (32, 32));
        assert_eq!(layout.fields[0].size, 4);
    }

    for value in ["0", "3", "65536", "4, 8"] {
        let source = format!("@repr(C, align({value})) type Invalid is {{ item: Byte }};");
        let ast = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
        assert!(error.to_string().contains("alignment"), "{value}: {error}");
    }
}

#[test]
fn mapped_segment_header_has_its_declared_alignment() {
    use verum_ast::ItemKind;
    let mut ast = Parser::new(include_str!("../../../core/mem/segment.vr"))
        .parse_module()
        .unwrap();
    ast.items.retain(|item| {
        matches!(&item.kind, ItemKind::Type(decl)
        if matches!(decl.name.as_str(), "MemSegment" | "SliceInfo"))
    });
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    for image in [&module, &restored] {
        let header = image
            .ffi_layouts
            .iter()
            .find(|layout| image.get_string(layout.name) == Some("MemSegment"))
            .unwrap();
        assert_eq!((header.size, header.align), (4352, 64));
        assert_eq!(
            (header.fields[12].offset, header.fields[13].offset),
            (56, 120)
        );
        assert_eq!((header.fields[16].offset, header.fields[17].offset), (200, 208));
        assert_eq!(header.fields[19].offset, 4312);
        let slices = &header.fields[18];
        assert_eq!((slices.offset, slices.size), (216, 4096));
    }
}

#[test]
fn windows_file_information_uses_dword_fields_and_signed_handles() {
    use verum_ast::{ItemKind, cfg::TargetConfig};
    use verum_vbc::{
        codegen::CodegenConfig,
        ffi::{CTypeRuntime, Marshaller},
        module::{CType::*, FfiPlatform},
    };

    let mut kernel = Parser::new(include_str!("../../../core/sys/windows/kernel32.vr"))
        .parse_module()
        .unwrap();
    kernel.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Module(module) => module.items.is_none(),
        ItemKind::Type(decl) => matches!(
            decl.name.as_str(),
            "SecurityAttributes" | "WindowsFileInformation" | "FileAttributeTagInfo"
        ),
        ItemKind::ExternBlock(block) => {
            block.functions.retain(|decl| {
                matches!(
                    decl.name.as_str(),
                    "create_file_w_native"
                        | "close_handle_native"
                        | "GetLastError"
                        | "CreateDirectoryW"
                        | "FindFirstFileW"
                        | "FindNextFileW"
                        | "GetCurrentDirectoryW"
                        | "SetCurrentDirectoryW"
                        | "GetFinalPathNameByHandleW"
                        | "DeviceIoControl"
                        | "FindClose"
                        | "RemoveDirectoryW"
                        | "DeleteFileW"
                        | "MoveFileExW"
                        | "CreateHardLinkW"
                        | "GetFileInformationByHandle"
                        | "GetFileInformationByHandleEx"
                )
            });
            !block.functions.is_empty()
        }
        _ => false,
    });
    let target = TargetConfig::for_target("x86_64-pc-windows-msvc");
    let source = VbcCodegen::with_config(CodegenConfig::new("").with_target(target))
        .compile_module(&kernel)
        .unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).unwrap(),
    )
    .unwrap();
    let fields = [
        "attributes",
        "creation_low",
        "creation_high",
        "access_low",
        "access_high",
        "write_low",
        "write_high",
        "volume_serial",
        "size_high",
        "size_low",
        "links",
        "index_high",
        "index_low",
    ];
    for image in [source, wire] {
        for (name, result, params) in [
            (
                "CreateFileW",
                Ssize,
                &[Ptr, U32, U32, StructPtr, U32, U32, Ssize][..],
            ),
            ("CloseHandle", I32, &[Ssize][..]),
            ("GetLastError", U32, &[][..]),
            ("CreateDirectoryW", I32, &[Ptr, StructPtr][..]),
            ("FindFirstFileW", Ssize, &[Ptr, Ptr][..]),
            ("FindNextFileW", I32, &[Ssize, Ptr][..]),
            ("GetCurrentDirectoryW", U32, &[U32, Ptr][..]),
            ("SetCurrentDirectoryW", I32, &[Ptr][..]),
            ("GetFinalPathNameByHandleW", U32, &[Ssize, Ptr, U32, U32][..]),
            ("DeviceIoControl", I32, &[Ssize, U32, Ptr, U32, Ptr, U32, Ptr, Ptr][..]),
            ("FindClose", I32, &[Ssize][..]),
            ("RemoveDirectoryW", I32, &[Ptr][..]),
            ("DeleteFileW", I32, &[Ptr][..]),
            ("MoveFileExW", I32, &[Ptr, Ptr, U32][..]),
            ("CreateHardLinkW", I32, &[Ptr, Ptr, StructPtr][..]),
            ("GetFileInformationByHandle", I32, &[Ssize, StructPtr][..]),
            (
                "GetFileInformationByHandleEx",
                I32,
                &[Ssize, I32, StructPtr, U32][..],
            ),
        ] {
            let symbol = image
                .get_ffi_symbol(image.find_ffi_symbol(name).expect(name))
                .unwrap();
            let lib = &image.ffi_libraries[usize::try_from(symbol.library_idx).unwrap()];
            assert_eq!(image.get_string(lib.name), Some("kernel32.dll"));
            assert_eq!(lib.platform, FfiPlatform::Windows);
            let sig = &symbol.signature;
            assert_eq!(sig.return_type, result, "{name}");
            assert_eq!(sig.param_types.as_slice(), params, "{name}");
            if name == "CreateFileW" {
                // INVALID_HANDLE_VALUE must reach the caller even though a VM
                // pointer cannot represent every machine word.
                let ffi = Marshaller::new();
                let ty =
                    CTypeRuntime::from_ctype_with_layout(sig.return_type, sig.return_layout_idx);
                assert_eq!(ffi.c_to_value(u64::MAX, ty).unwrap().try_as_i64(), Some(-1));
                assert!(ffi.c_to_value(u64::MAX, CTypeRuntime::Ptr).is_err());
            }
            let (idx, names) = match name {
                "GetFileInformationByHandle" => (1, &fields[..]),
                "GetFileInformationByHandleEx" => (2, &["attributes", "tag"][..]),
                _ => continue,
            };
            let layout = &image.ffi_layouts[usize::from(sig.param_layout_indices[idx].unwrap())];
            assert_eq!(layout.size as usize, 4 * names.len());
            assert_eq!(layout.align, 4);
            assert_eq!(layout.fields.len(), names.len());
            for (slot, (field, expected)) in layout.fields.iter().zip(names).enumerate() {
                assert_eq!(image.field_id_to_name.get(field.name.0 as usize).map(|name| name.as_str()), Some(*expected));
                assert_eq!(field.c_type, U32);
                assert_eq!(field.offset as usize, 4 * slot);
            }
        }
    }
}

#[test]
fn darwin_and_linux_termios_layouts_match_sdk_and_uapi_through_aliases_and_externs() {
    use verum_vbc::module::CType;

    let source = r#"
        type DarwinCc is [Byte; 20];
        type DarwinTermios is {
            c_iflag: UInt64,
            c_oflag: UInt64,
            c_cflag: UInt64,
            c_lflag: UInt64,
            c_cc: DarwinCc,
            c_ispeed: UInt64,
            c_ospeed: UInt64,
        };
        type DarwinTermiosAlias is DarwinTermios;

        @ffi("libSystem.B.dylib")
        extern fn tcgetattr_darwin(fd: Int32, out: &mut DarwinTermiosAlias) -> Int32;

        module linux_uapi {
            type FlagWord is UInt32;
            type LinuxCc is [Byte; 19];
            type LinuxTermios is {
                c_iflag: FlagWord,
                c_oflag: FlagWord,
                c_cflag: FlagWord,
                c_lflag: FlagWord,
                c_line: Byte,
                c_cc: LinuxCc,
            };
            extern "C" {
                fn tcgetattr_linux(fd: Int32, out: &mut LinuxTermios) -> Int32;
                fn ioctl_buf_ref(fd: Int32, req: UInt64, buf: &mut [Byte; 36]) -> Int32;
                fn ioctl_buf_ptr(fd: Int32, req: UInt64, buf: *mut LinuxCc) -> Int32;
            }
        }

        fn make_darwin_termios() -> DarwinTermios {
            DarwinTermios {
                c_iflag: 0x1122334455667788 as UInt64,
                c_oflag: 2 as UInt64,
                c_cflag: 3 as UInt64,
                c_lflag: 4 as UInt64,
                c_cc: [
                    1 as Byte, 2 as Byte, 3 as Byte, 4 as Byte, 5 as Byte,
                    6 as Byte, 7 as Byte, 8 as Byte, 9 as Byte, 10 as Byte,
                    11 as Byte, 12 as Byte, 13 as Byte, 14 as Byte, 15 as Byte,
                    16 as Byte, 17 as Byte, 18 as Byte, 19 as Byte, 20 as Byte,
                ],
                c_ispeed: 38400 as UInt64,
                c_ospeed: 115200 as UInt64,
            }
        }
    "#;

    let compiled = compile(source);
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&compiled).unwrap(),
    )
    .unwrap();

    for module in [compiled, wire] {
        // Darwin termios: 72 bytes, align 8, offsets [0, 8, 16, 24, 32, 56, 64]
        let darwin_sym = module
            .get_ffi_symbol(module.find_ffi_symbol("tcgetattr_darwin").unwrap())
            .unwrap();
        assert_eq!(
            darwin_sym.signature.param_types.as_slice(),
            &[CType::I32, CType::StructPtr]
        );
        let darwin_layout =
            &module.ffi_layouts[usize::from(darwin_sym.signature.param_layout_indices[1].unwrap())];
        assert_eq!((darwin_layout.size, darwin_layout.align), (72, 8));
        let darwin_offsets: Vec<u32> = darwin_layout.fields.iter().map(|f| f.offset).collect();
        assert_eq!(darwin_offsets, vec![0, 8, 16, 24, 32, 56, 64]);
        assert_eq!(darwin_layout.fields[4].c_type, CType::StructValue);
        assert_eq!(darwin_layout.fields[4].size, 20);
        let darwin_cc = &module.ffi_layouts[usize::from(darwin_layout.fields[4].nested_layout.unwrap())];
        assert_eq!(darwin_cc.verum_type, Some(TypeId::ARRAY));
        assert_eq!(darwin_cc.fields.len(), 20);

        // Linux TCGETS termios: 36 bytes, align 4, offsets [0, 4, 8, 12, 16, 17]
        let linux_sym = module
            .get_ffi_symbol(module.find_ffi_symbol("tcgetattr_linux").unwrap())
            .unwrap();
        assert_eq!(
            linux_sym.signature.param_types.as_slice(),
            &[CType::I32, CType::StructPtr]
        );
        let linux_layout =
            &module.ffi_layouts[usize::from(linux_sym.signature.param_layout_indices[1].unwrap())];
        assert_eq!((linux_layout.size, linux_layout.align), (36, 4));
        let linux_offsets: Vec<u32> = linux_layout.fields.iter().map(|f| f.offset).collect();
        assert_eq!(linux_offsets, vec![0, 4, 8, 12, 16, 17]);
        assert_eq!(linux_layout.fields[5].c_type, CType::StructValue);
        assert_eq!(linux_layout.fields[5].size, 19);
        let linux_cc = &module.ffi_layouts[usize::from(linux_layout.fields[5].nested_layout.unwrap())];
        assert_eq!(linux_cc.verum_type, Some(TypeId::ARRAY));
        assert_eq!(linux_cc.fields.len(), 19);

        // Pointer-to-array parameters remain valid CType::Ptr.
        for sym_name in ["ioctl_buf_ref", "ioctl_buf_ptr"] {
            let sym = module
                .get_ffi_symbol(module.find_ffi_symbol(sym_name).unwrap())
                .unwrap();
            assert_eq!(
                sym.signature.param_types.as_slice(),
                &[CType::I32, CType::U64, CType::Ptr],
                "{sym_name}"
            );
        }

        // Round-trip marshalling on live VM DarwinTermios object (iterative worklist).
        let darwin_layout = darwin_layout.clone();
        let entry = module.find_function_by_name("make_darwin_termios").unwrap();
        let arc = Arc::new(module);
        let mut vm = Interpreter::new(arc.clone());
        let obj = vm.execute_function(entry).unwrap();
        let mut bytes = [0u8; 72];
        // SAFETY: vm owns obj for the full roundtrip and bytes matches layout.size (72).
        unsafe {
            marshal_verum_struct_to_c(&darwin_layout, &arc.ffi_layouts, obj.as_ptr(), &mut bytes)
        }
        .unwrap();
        assert_eq!(u64::from_ne_bytes(bytes[0..8].try_into().unwrap()), 0x1122334455667788);
        assert_eq!(&bytes[32..52], &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]);
        assert_eq!(u64::from_ne_bytes(bytes[56..64].try_into().unwrap()), 38400);
        assert_eq!(u64::from_ne_bytes(bytes[64..72].try_into().unwrap()), 115200);

        bytes[32] = 99;
        bytes[51] = 200;
        bytes[64..72].copy_from_slice(&230400_u64.to_ne_bytes());
        // SAFETY: same live VM allocation and 72-byte native buffer.
        unsafe {
            marshal_c_to_verum_struct_at(
                &darwin_layout,
                &arc.ffi_layouts,
                bytes.as_ptr(),
                bytes.len(),
                obj.as_ptr(),
                0,
                0,
            );
        }
        let mut roundtrip = [0u8; 72];
        // SAFETY: same live VM allocation and 72-byte native buffer.
        unsafe {
            marshal_verum_struct_to_c(
                &darwin_layout,
                &arc.ffi_layouts,
                obj.as_ptr(),
                &mut roundtrip,
            )
        }
        .unwrap();
        assert_eq!(roundtrip, bytes);
    }
}

#[test]
fn unsupported_ffi_record_fields_and_by_value_array_signatures_fail_closed() {
    let cases = [
        (
            "tuple field",
            "@repr(C) type Bad is { a: (Int32, Int32) };",
        ),
        (
            "slice field",
            "@repr(C) type Bad is { a: [Byte] };",
        ),
        (
            "text field",
            "@repr(C) type Bad is { a: Text };",
        ),
        (
            "generic field",
            "type Boxed<T> is { v: T }; @repr(C) type Bad is { a: Boxed<Int32> };",
        ),
        (
            "unresolved field",
            "@repr(C) type Bad is { a: NonExistentType };",
        ),
        (
            "non-repr sum field",
            "type Flag is On | Off; @repr(C) type Bad is { a: Flag };",
        ),
        (
            "cyclic alias field",
            "type LoopA is LoopB; type LoopB is LoopA; @repr(C) type Bad is { a: LoopA };",
        ),
        (
            "recursive record through alias",
            "type SelfRef is Node; @repr(C) type Node is { next: SelfRef };",
        ),
        (
            "extern-discovered unannotated unsupported field",
            "type Bad is { a: (Int32, Int32) }; extern \"C\" { fn f(b: &mut Bad) -> Int32; }",
        ),
        (
            "by-value fixed array extern param",
            "extern \"C\" { fn f(buf: [Byte; 20]) -> Int32; }",
        ),
        (
            "by-value aliased fixed array extern param",
            "type Cc is [Byte; 20]; extern \"C\" { fn f(buf: Cc) -> Int32; }",
        ),
        (
            "by-value fixed array extern return",
            "type Cc is [Byte; 20]; @ffi(\"libSystem.B.dylib\") extern fn f() -> Cc;",
        ),
    ];

    for (label, source) in cases {
        let ast = Parser::new(source).parse_module().expect(label);
        let result = VbcCodegen::new().compile_module(&ast);
        assert!(
            result.is_err(),
            "expected fail-closed compile error for `{label}`, but succeeded"
        );
    }
}
