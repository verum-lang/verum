//! Exercise the selected Windows directory and path decoders with inert
//! buffers. This test does not call any host filesystem or Windows API.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "support/checked_stdlib.rs"]
mod checked_stdlib;
#[allow(dead_code)]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use verum_ast::{FileId, cfg::TargetConfig};
use verum_common::List;
use verum_fast_parser::FastParser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn check_decoder(symbols: &str, client: &str) {
    let selected = [
        ("base/mod.vr", "Maybe Result Text"),
        ("base/maybe.vr", "Maybe mount:Result"),
        ("base/result.vr", "Result mount:Maybe"),
        (
            "base/iterator.vr",
            "range Range Iterator Iterator#next IntoIterator IntoIterator#into_iter \
             Iterator@Range<Int>.next",
        ),
        (
            "base/memory.vr",
            "alloc try_alloc is_null mount:AllocError mount:cbgr_alloc mount:null_ptr \
             mount:ptr_is_null mount:ptr_offset",
        ),
        (
            "base/primitives.vr",
            "Char.encode_utf8 Int.checked_add Int.checked_mul Int.MAX mount:checked_add \
             mount:checked_mul mount:char_encode_utf8",
        ),
        (
            "mem/allocator.vr",
            "AllocError AllocError.message cbgr_alloc mount:ptr_offset mount:ptr_is_null \
             mount:null_ptr",
        ),
        ("intrinsics/arithmetic.vr", "checked_add checked_mul"),
        (
            "intrinsics/memory.vr",
            "null_ptr ptr_offset ptr_is_null list_storage_stride null_ptr_mut \
             list_storage_write list_storage_resize slice_from_raw_parts",
        ),
        (
            "intrinsics/runtime/mem_raw.vr",
            "memcpy_addr memset_addr __load_byte __store_byte",
        ),
        (
            "intrinsics/runtime/text.vr",
            "text_adopt_owned text_byte_len char_encode_utf8",
        ),
        (
            "text/text.vr",
            "Text Text.len Text.push Text.push_byte Text.grow Utf16Error Text.from_utf16 \
             mount:memcpy_addr mount:memset_addr mount:ptr_offset mount:text_adopt_owned \
             mount:text_byte_len",
        ),
        ("sys/windows/kernel32.vr", symbols),
        ("sys/windows/winerror.vr", "*const"),
        (
            "sys/common.vr",
            "OSError OSError.from_code mount:native_error_message",
        ),
        (
            "sys/error.vr",
            "native_error_kind native_error_message OSErrorKind",
        ),
        (
            "collections/list.vr",
            "List<T>.grow List<T>.next_cap List<T>.resize_buffer list_max_len List List<T>.new \
             List<T>.push List<T>.len List<T>.as_slice List<T>.is_empty \
             mount:list_storage_write mount:list_storage_stride mount:null_ptr_mut \
             mount:list_storage_resize mount:slice_from_raw_parts",
        ),
    ];
    let target = TargetConfig::for_target("x86_64-pc-windows-msvc");
    let mut units: List<_> = selected
        .iter()
        .enumerate()
        .map(|(i, (path, names))| {
            let mut unit = selected_stdlib::source_unit(path, names, i);
            if *path == "sys/windows/kernel32.vr" {
                let probe = FastParser::new()
                    .parse_module_str(client, FileId::new(200))
                    .unwrap();
                unit.items.extend(probe.items);
            }
            unit
        })
        .collect();
    checked_stdlib::check_pure_declarations_for_target(&mut units, target.clone());
    let inputs: List<_> = units.iter().collect();
    let config = CodegenConfig::new("").with_target(target).with_validation();
    let mut generator = VbcCodegen::with_config(config);
    generator.initialize();
    generator.collect_unit_declarations(&inputs).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_unit_items(&inputs, ItemFailurePolicy::Strict)
        .unwrap();
    let mut image = generator.finalize_module().unwrap();
    image.resolve_protocol_dispatch();
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    for (stage, module) in [("direct", image), ("wire", wire)] {
        let entry = module
            .find_function_by_name("core.sys.windows.kernel32.probe")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let value = vm
            .execute_function(entry)
            .unwrap_or_else(|e| panic!("{stage}: {e:?}"));
        assert_eq!(value.try_as_i64(), Some(0), "{stage}");
    }
}

#[test]
fn windows_find_entry_direct_and_wire() {
    check_decoder(
        "windows_find_entry FIND_NAME_OFFSET FIND_NAME_END FIND_DATA_SIZE \
         mount:ERROR_INVALID_DATA mount:ERROR_INSUFFICIENT_BUFFER mount:OSError",
        r#"
    fn rejects_entry(bytes: &[Byte], expected: Int) -> Bool {
        match windows_find_entry(bytes) {
            Result.Err(error) => error.code == expected,
            Result.Ok(_) => false,
        }
    }

    fn probe() -> Int {
        let mut data: [Byte; 592] = [0_u8; 592];
        // Hidden directory plus unrelated attributes, including the high bit.
        data[0] = 18_u8;
        data[1] = 35_u8;
        data[2] = 69_u8;
        data[3] = 129_u8;
        data[44] = 65_u8;
        // Invalid UTF-16 *after* the first NUL must not be consumed.
        data[49] = 216_u8;
        match windows_find_entry(&data[..]) {
            Result.Ok((name, attr)) => assert(name == "A" && (attr as Int) == 0x81452312),
            Result.Err(_) => panic("ASCII entry"),
        };
        data[49] = 0_u8;

        // Little endian U+1F431, surrogate pair D83D DC31.
        data[44] = 61_u8;
        data[45] = 216_u8;
        data[46] = 49_u8;
        data[47] = 220_u8;
        match windows_find_entry(&data[..]) {
            Result.Ok((name, attr)) => assert(name == "🐱" && (attr as Int) == 0x81452312),
            Result.Err(_) => panic("supplementary character"),
        };

        // ERROR_INSUFFICIENT_BUFFER even when the name itself fits.
        assert(rejects_entry(&data[..591], 122));
        assert(rejects_entry(&data[..0], 122));

        // ERROR_INVALID_DATA for an unpaired high, high followed by ASCII,
        // isolated low, and an empty name.
        data[46] = 0_u8;
        data[47] = 0_u8;
        assert(rejects_entry(&data[..], 13));
        data[46] = 65_u8;
        assert(rejects_entry(&data[..], 13));
        data[46] = 0_u8;
        data[45] = 220_u8;
        assert(rejects_entry(&data[..], 13));
        data[44] = 0_u8;
        data[45] = 0_u8;
        assert(rejects_entry(&data[..], 13));

        // The final legal NUL occupies bytes 562..564. The next WCHAR
        // belongs to cAlternateFileName and cannot terminate cFileName.
        let mut i = 44;
        while i < 562 {
            data[i] = 90_u8;
            i = i + 2;
        }
        match windows_find_entry(&data[..]) {
            Result.Ok((name, _)) => assert(name.len() == 259),
            Result.Err(_) => panic("last legal terminator"),
        };
        data[562] = 90_u8;
        assert(rejects_entry(&data[..], 13));
        0
    }
    "#,
    );
}

#[test]
fn windows_reparse_paths_direct_and_wire() {
    check_decoder(
        "path_word path_dword decode_path_bytes decode_reparse_target \
         mount:ERROR_INVALID_DATA mount:ERROR_NOT_SUPPORTED mount:OSError",
        r#"
    fn rejects_target(data: &[Byte], used: Int, expected: Int) -> Bool {
        match decode_reparse_target(data, used) {
            Result.Err(error) => error.code == expected,
            Result.Ok(_) => false,
        }
    }

    fn rejects_bytes(data: &[Byte], start: Int, size: Int) -> Bool {
        match decode_path_bytes(data, start, size, false) {
            Result.Err(error) => error.code == 13,
            Result.Ok(_) => false,
        }
    }

    fn probe() -> Int {
        // SYMLINK tag, 20 payload bytes. PrintName is X, the substitute
        // name starts two bytes later and is relative. No trailing NUL.
        let mut data: [Byte; 48] = [0_u8; 48];
        data[0] = 12_u8;
        data[3] = 160_u8;
        data[4] = 20_u8;
        data[8] = 2_u8;
        data[10] = 6_u8;
        data[14] = 2_u8;
        data[16] = 1_u8;
        data[20] = 88_u8;
        data[22] = 46_u8;
        data[24] = 92_u8;
        data[26] = 121_u8;
        data[28] = 90_u8;
        assert(path_word(&data[..], 2) == 0xA000);
        assert(path_dword(&data[..], 0) == 0xA000000C);
        match decode_reparse_target(&data[..], 28) {
            Result.Ok(name) => assert(name == ".\\y"),
            Result.Err(_) => panic("relative link"),
        };

        // Truncated header, inconsistent byte count and fields extending
        // beyond the reply even though the backing buffer is larger.
        assert(rejects_target(&data[..7], 7, 13));
        assert(rejects_target(&data[..27], 28, 13));
        assert(rejects_target(&data[..], 27, 13));
        data[4] = 8_u8;
        assert(rejects_target(&data[..], 16, 13));
        data[4] = 20_u8;
        data[10] = 8_u8;
        assert(rejects_target(&data[..], 28, 13));
        data[10] = 5_u8;
        assert(rejects_target(&data[..], 28, 13));
        data[10] = 0_u8;
        assert(rejects_target(&data[..], 28, 13));
        data[10] = 6_u8;
        data[8] = 1_u8;
        assert(rejects_target(&data[..], 28, 13));
        data[8] = 2_u8;
        data[12] = 8_u8;
        assert(rejects_target(&data[..], 28, 13));
        data[12] = 0_u8;
        data[14] = 1_u8;
        assert(rejects_target(&data[..], 28, 13));
        data[14] = 2_u8;

        // The same NT prefix is preserved on a relative link but converted
        // to a Win32 verbatim path for an absolute substitute.
        data[4] = 30_u8;
        data[10] = 16_u8;
        data[22] = 92_u8;
        data[24] = 63_u8;
        data[26] = 63_u8;
        data[28] = 92_u8;
        data[30] = 67_u8;
        data[32] = 58_u8;
        data[34] = 92_u8;
        data[36] = 120_u8;
        match decode_reparse_target(&data[..], 38) {
            Result.Ok(name) => assert(name == "\\??\\C:\\x"),
            Result.Err(_) => panic("preserve relative prefix"),
        };
        data[16] = 0_u8;
        match decode_reparse_target(&data[..], 38) {
            Result.Ok(name) => assert(name == "\\\\?\\C:\\x"),
            Result.Err(_) => panic("absolute link"),
        };

        // A junction uses a 16-byte header, with no flags field.
        data[0] = 3_u8;
        data[8] = 6_u8;
        data[12] = 4_u8;
        match decode_reparse_target(&data[..], 38) {
            Result.Ok(name) => assert(name == "\\\\?\\C:\\x"),
            Result.Err(_) => panic("mount point"),
        };
        data[0] = 42_u8;
        assert(rejects_target(&data[..], 38, 50));

        // Packed path data must be nonempty, even, in bounds and valid UTF-16.
        assert(rejects_bytes(&data[..], -2, 2));
        assert(rejects_bytes(&data[..], 22, 0));
        assert(rejects_bytes(&data[..], 21, 4));
        assert(rejects_bytes(&data[..], 22, 3));
        assert(rejects_bytes(&data[..23], 22, 2));
        assert(rejects_bytes(&data[..], 48, 2));
        data[24] = 0_u8;
        assert(rejects_bytes(&data[..], 22, 6));
        data[25] = 216_u8;
        assert(rejects_bytes(&data[..], 22, 4));
        0
    }
    "#,
    );
}
