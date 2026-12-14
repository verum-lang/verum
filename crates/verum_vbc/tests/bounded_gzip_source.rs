//! Exercise the compression codecs with their production checksum implementations.
#![cfg(feature = "codegen")]
use verum_ast::FileId;
use verum_common::List;
use verum_fast_parser::FastParser;
use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

#[allow(dead_code)]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

#[path = "support/checked_stdlib.rs"]
mod checked_stdlib;

fn assert_gzip_input_size(module: &verum_vbc::VbcModule) {
    use verum_vbc::{
        Instruction as I,
        types::{StringId, TypeId, TypeRef},
    };
    let method = module
        .functions
        .iter()
        .find(|body| module.get_string(body.name) == Some("core.compress.mod_gzip.decode_gzip"))
        .expect("production gzip decoder");
    let start = method.bytecode_offset as usize;
    let end = start + method.bytecode_length as usize;
    let body = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
    let expected = "core.collections.slice.Slice.is_empty";
    let target = module
        .find_function_by_name(expected)
        .expect("standard slice declaration");
    let mut selected = false;
    for window in body.windows(2) {
        let [
            I::SetCallWitness { type_args },
            I::CallM {
                receiver,
                method_id,
                args,
                ..
            },
        ] = window
        else {
            continue;
        };
        let selector = StringId(*method_id);
        if receiver.0 != 0
            || module
                .get_string(selector)
                .and_then(|s| s.rsplit('.').next())
                != Some("is_empty")
        {
            continue;
        }
        assert_eq!(module.get_string(selector), Some(expected));
        assert_eq!(type_args.as_slice(), &[TypeRef::Concrete(TypeId::U8)]);
        let (actual, _) = module
            .witnessed_source_method(selector, args.count, type_args)
            .unwrap()
            .expect("exact selected source method");
        assert_eq!(actual, target);
        let mut altered = module.clone();
        let short = altered.intern_string("Slice.is_empty");
        assert!(
            altered
                .witnessed_source_method(short, args.count, type_args)
                .unwrap()
                .is_none()
        );
        selected = true;
    }
    assert!(
        selected,
        "gzip must call the declared slice method with the byte witness"
    );
}

fn run(caller: &str) {
    run_with_dispatch(caller, false);
}

fn run_with_dispatch(caller: &str, dispatch: bool) {
    run_inspected(caller, dispatch, |_| {});
}

fn run_inspected(caller: &str, dispatch: bool, inspect: impl Fn(&verum_vbc::VbcModule)) {
    // Link the production codec and the stdlib bodies it calls. Register and
    // lower the same source units so no private dependency can be satisfied
    // by a declaration from a second parse of the file.
    let dependencies = [
        ("mod.vr", ""),
        ("base/mod.vr", "Maybe Result Byte Text"),
        ("base/maybe.vr", "Maybe Maybe<T>.unwrap"),
        ("base/result.vr", "Result Result<T,E>.unwrap"),
        ("base/protocols.vr", "Drop Clone"),
        ("base/primitives.vr", "Int.MAX Int.checked_mul Int.checked_add Clone@Byte.clone"),
        ("mem/allocator.vr", "AllocError"),
        ("collections/mod.vr", "List"),
        (
            "collections/list.vr",
            concat!(
                "List list_max_len List<T>.new List<T>.len List<T>.push List<T>.as_slice ",
                "List<T>.is_empty List<T>.reserve List<T>.extend_from_slice List<T>.grow ",
                "List<T>.next_cap List<T>.resize_buffer List<T>.try_resize_buffer ",
                "List<T>.clear List<T>.truncate List<T>.free_buffer Drop@List<T>.drop"
            ),
        ),
        ("collections/slice.vr", "[T].len [T].is_empty"),
        (
            "intrinsics/memory.vr",
            concat!(
                "list_storage_stride list_storage_read list_storage_write list_storage_move ",
                "list_storage_resize slice_len null_ptr_mut slice_from_raw_parts"
            ),
        ),
        ("intrinsics/arithmetic.vr", "checked_mul checked_add"),
        ("hash/checksum/crc32.vr", "*"),
        ("compress/mod_gzip.vr", "*"),
        (
            "compress/mod.vr",
            if dispatch {
                "Algorithm CompressError encode decode"
            } else {
                "Algorithm CompressError"
            },
        ),
    ];
    let companions = [
        ("compress/mod_brotli.vr", "*"),
        ("compress/mod_zstd.vr", "*"),
        (
            "hash/fast/xxhash.vr",
            concat!(
                "PRIME64_1 PRIME64_2 PRIME64_3 PRIME64_4 PRIME64_5 round merge_round ",
                "avalanche rotl64 read_u64_le read_u32_le finalize_tail xxh64"
            ),
        ),
        ("compress/mod_lz4.vr", "*"),
    ];
    let mut units: List<_> = dependencies
        .iter()
        .chain(companions.iter().filter(|_| dispatch))
        .enumerate()
        .map(|(index, (path, symbols))| selected_stdlib::source_unit(path, symbols, index))
        .collect();
    units.push(
        FastParser::new()
            .parse_module_str(caller, FileId::new(0))
            .unwrap(),
    );
    for unit in &mut units {
        verum_ast::prelude::inject_implicit_prelude_mount(unit);
    }
    checked_stdlib::check_pure_declarations(&mut units);
    let modules: List<_> = units.iter().collect();
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen
        .collect_unit_declarations(&modules)
        .expect("source declarations");
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&modules, ItemFailurePolicy::Strict)
        .expect("source bodies");
    let mut module = codegen.finalize_module().expect("source VBC");
    module.resolve_protocol_dispatch();
    let image = verum_vbc::serialize::serialize_module(&module).expect("serialize source VBC");
    let wire = verum_vbc::deserialize::deserialize_module_validated(&image)
        .expect("validate serialized VBC");
    for (route, module) in [("source", module), ("wire", wire)] {
        inspect(&module);
        let entry = module.find_function_by_name("main").expect("fixture main");
        let mut interpreter =
            Interpreter::try_new_validated(module.into()).expect("validated source VBC");
        interpreter
            .run_global_ctors()
            .expect("production checksum table");
        interpreter
            .execute_function(entry)
            .unwrap_or_else(|error| panic!("{route}: {error:?}"));
    }
}

#[test]
fn brotli_streams_transforms_and_output_limits() {
    let client = concat!(
        include_str!("../../../core-tests/compress/mod_brotli/unit_test.vr"),
        r#"
        fn main() {
            test_brotli_compressed_and_limits();
            test_brotli_context_switches();
            test_brotli_dictionary_words();
            test_brotli_malformed_streams();
            test_brotli_encoder_windows_and_history();
            test_brotli_dictionary_transforms_and_rollback();
        }"#
    );
    run_with_dispatch(client, true);
}

#[test]
fn zstd_frames_history_and_output_limits() {
    let client = concat!(
        include_str!("../../../core-tests/compress/mod_zstd/unit_test.vr"),
        r#"
        fn main() {
            test_zstd_checksum_and_rollback();
            test_zstd_dictionary_history();
            test_zstd_concatenation_and_budget();
            test_zstd_encoder();
            test_zstd_huffman();
        }"#
    );
    run_with_dispatch(client, true);
}

#[test]
fn raw_deflate_valid_malformed_and_output_bounds() {
    run(include_str!(
        "../../../vcs/specs/L2-standard/compress/raw_decode.vr"
    ));
}
#[test]
fn gzip_framing_crc_and_member_bounds() {
    run(include_str!(
        "../../../vcs/specs/L2-standard/compress/gzip_decode.vr"
    ));
}
#[test]
fn single_gzip_requires_complete_input() {
    run(include_str!(
        "../../../vcs/specs/L2-standard/compress/single_decode.vr"
    ));
}

#[test]
fn public_algorithm_dispatch_uses_bounded_decoder() {
    run_with_dispatch(
        include_str!("../../../vcs/specs/L2-standard/compress/dispatch_decode.vr"),
        true,
    );
}

#[test]
fn identity_appends_bytes_and_preserves_the_destination_on_limit_failure() {
    run_with_dispatch(
        r#"
        mount core.compress.{Algorithm, CompressError, encode, decode};
        fn main() {
            let bytes: [Byte; 2] = [0_u8, 255_u8];
            let mut out: List<Byte> = [17_u8];
            assert(encode(Algorithm.Identity, &bytes, 0, &mut out).unwrap() == 2);
            match decode(Algorithm.Identity, &bytes, 1, &mut out) {
                Result.Err(CompressError.OutputTooLarge { limit }) => assert(limit == 1),
                _ => panic("an oversized identity payload was accepted"),
            };
            assert(out.len() == 3 && out[1] == 0_u8 && out[2] == 255_u8);
            assert(decode(Algorithm.Identity, &bytes, 2, &mut out).unwrap() == 2);
            assert(out.len() == 5 && out[0] == 17_u8 && out[3] == 0_u8 && out[4] == 255_u8);
        }
    "#,
        true,
    );
}

#[test]
fn real_cli_source_cog_decodes_to_exact_tar_bytes() {
    // Captured from the actual source-cog publisher. The independently decoded
    // expected tar includes its GNU long-name extension and binary files.
    let compressed =
        include_bytes!("../../../core-tests/archive/tar/fixtures/cli-source-cog/archive.tar.gz");
    let expected =
        include_bytes!("../../../core-tests/archive/tar/fixtures/cli-source-cog/archive.tar");
    let bytes = |data: &[u8]| {
        data.iter()
            .map(|byte| format!("{byte}_u8"))
            .collect::<Vec<_>>()
            .join(",")
    };
    run(&format!(
        r#"
mount core.compress.mod_gzip.Gzip;
fn main() {{
    let compressed: List<Byte> = [{}];
    let expected: List<Byte> = [{}];
    let mut decoded: List<Byte> = List.new();
    let count = Gzip.decode_single(&compressed, expected.len(), &mut decoded).unwrap();
    assert(count == expected.len());
    assert(decoded.len() == expected.len());
    let mut i = 0;
    while i < expected.len() {{ assert(decoded[i] == expected[i]); i = i + 1; }}
}}
"#,
        bytes(compressed),
        bytes(expected),
    ));
}


#[test]
fn gzip_rejects_an_empty_input_slice_without_touching_the_output() {
    run_inspected(r#"
        mount core.compress.mod_gzip.Gzip;
        mount core.compress.CompressError;
        fn main() {
            let bytes: [Byte; 1] = [31_u8];
            let mut output: List<Byte> = [17_u8];
            match Gzip.decode(&bytes[1..1], 32, &mut output) {
                Result.Err(CompressError.CorruptInput(_)) => assert(output.len() == 1 && output[0] == 17_u8),
                _ => panic("expected a missing gzip member"),
            };
        }
    "#, false, assert_gzip_input_size);
}
