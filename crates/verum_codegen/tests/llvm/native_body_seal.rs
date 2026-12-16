//! Module-local assembly slot numbers are not instruction identities.
use super::{NativeCallAuthority, hash_body_text};
use verum_common::List;
use verum_llvm::{context::Context, memory_buffer::MemoryBuffer, values::AnyValue};

#[test]
fn earlier_debug_attachment_preserves_a_later_body_but_local_edits_invalidate_it() {
    let ir = br#"source_filename = "test.vr"
define i64 @early(i64 %a) !dbg !4 {
entry:
  ret i64 %a, !dbg !7
}
define internal i64 @selected(i64 %a) !dbg !5 {
entry:
  %next = add i64 %a, 7, !dbg !8
  ret i64 %next, !dbg !9
}
!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!3}
!0 = distinct !DICompileUnit(language: DW_LANG_C, file: !1, producer: "check", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug)
!1 = !DIFile(filename: "test.vr", directory: ".")
!2 = !DISubroutineType(types: !6)
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = distinct !DISubprogram(name: "early", scope: !1, file: !1, line: 1, type: !2, scopeLine: 1, spFlags: DISPFlagDefinition, unit: !0)
!5 = distinct !DISubprogram(name: "selected", scope: !1, file: !1, line: 2, type: !2, scopeLine: 2, spFlags: DISPFlagDefinition, unit: !0)
!6 = !{}
!7 = !DILocation(line: 1, column: 1, scope: !4)
!8 = !DILocation(line: 2, column: 1, scope: !5)
!9 = !DILocation(line: 3, column: 1, scope: !5)
"#;
    let context = Context::create();
    let module = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir,
            "debug-slots",
        ))
        .unwrap();
    module.verify().unwrap();
    let early = module
        .get_function("early")
        .unwrap()
        .get_first_basic_block()
        .unwrap()
        .get_first_instruction()
        .unwrap();
    let selected = module.get_function("selected").unwrap();
    let block = selected.get_first_basic_block().unwrap();
    let add = block.get_first_instruction().unwrap();
    let ret = block.get_last_instruction().unwrap();
    let original = early.get_debug_location().unwrap();
    let left = add.get_debug_location().unwrap();
    let right = ret.get_debug_location().unwrap();
    early.set_debug_location(None);
    let mut authority = NativeCallAuthority::default();
    authority.capture(7, selected, List::new(), List::new());
    let live = || authority.resolve(&module).len() == 1;
    assert!(live());
    let before = selected.print_to_string();
    early.set_debug_location(Some(original));
    let after = selected.print_to_string();
    assert_ne!(
        before.to_str().unwrap().split_once("{\n").unwrap().1,
        after.to_str().unwrap().split_once("{\n").unwrap().1,
        "the earlier attachment must actually renumber the later body"
    );
    assert!(live(), "only another function changed");
    add.set_debug_location(Some(right));
    ret.set_debug_location(Some(left));
    assert!(
        !live(),
        "swapping the actual locations must invalidate the body"
    );
    add.set_debug_location(Some(left));
    ret.set_debug_location(Some(right));
    assert!(live());
    assert!(add.set_operand(1, context.i64_type().const_int(9, false)));
    assert!(!live(), "an edited operand cannot reuse a receipt");
}

#[test]
fn debug_slot_text_never_masks_other_ir_changes() {
    fn hash(text: &str, locations: usize) -> blake3::Hash {
        let mut digest = blake3::Hasher::new();
        hash_body_text(&mut digest, text, locations);
        digest.finalize()
    }
    let one = "  ret i64 3, !dbg !9\n";
    let two = "  ret i64 3, !dbg !103\n";
    assert_eq!(hash(one, 1), hash(two, 1));
    for wrong_count in [0, 2] {
        assert_ne!(hash(one, wrong_count), hash(two, wrong_count));
    }
    for body in [
        "  ret i64 9, !dbg !7\n",
        "  ret i64 %\"value, !dbg !9\", !dbg !7\n",
        "  call void @\"name, !dbg !9\"(), !dbg !7\n",
        "  call void @log([10 x i8] c\"a, !dbg !9\"), !dbg !7\n",
        "  ret i64 3 ; comment, !dbg !9\n",
        "  ret i64 3, !range !9, !dbg !7\n",
        "  ret i64 3, !dbg !9, !other !1\n",
    ] {
        assert_ne!(hash(body, 1), hash(&body.replace('9', "8"), 1), "{body}");
    }
}
