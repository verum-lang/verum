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

#[test]
fn selected_array_read_requires_the_same_guarded_native_edge_after_emission() {
    use super::{
        ArgumentView, NativeArgument, NativeCallReceipt, ResultView,
        private_reads::{ReadCall, Source},
    };
    use crate::llvm::array_storage::ArrayReturns;
    use verum_common::Map;
    use verum_llvm::values::CallSiteValue;
    use verum_vbc::{FunctionId, Reg, instruction::RegRange};
    let context = Context::create();
    let ir = br#"
define i64 @source(i64 %x) {
entry:
  ret i64 %x
}
define i64 @reader(i64 %x) {
entry:
  %word = call i64 @source(i64 %x)
  ret i64 %word
}
"#;
    let module = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir, "read-seal"))
        .unwrap();
    module.verify().unwrap();
    let target = module.get_function("source").unwrap();
    let caller = module.get_function("reader").unwrap();
    let site = caller
        .get_first_basic_block()
        .unwrap()
        .get_first_instruction()
        .unwrap();
    let call = CallSiteValue::try_from(site).unwrap();
    let receipt = NativeCallReceipt {
        instruction: 6,
        destination: 3,
        call,
        arguments: List::from_iter([NativeArgument {
            view: ArgumentView::Register(2),
            value: caller.get_first_param().unwrap().into(),
        }]),
        result: call.try_as_basic_value().basic(),
        result_view: ResultView::Word,
    };
    let mut returns = ArrayReturns::default();
    returns.identities.insert(target, FunctionId(7));
    let mut authority = NativeCallAuthority::default();
    authority.capture(7, target, List::new(), List::new());
    let id = authority.next_instance;
    authority.require_read_calls(
        caller,
        Map::from_iter([(
            6,
            ReadCall {
                source: Source::Identity,
                declaration: FunctionId(7),
                dst: Reg(3),
                args: RegRange::new(Reg(2), 1),
            },
        )]),
    );
    authority.capture(8, caller, List::from_iter([receipt]), List::new());
    let calls = authority.resolve(&module);
    authority.verify_read_calls(&calls, &returns).unwrap();
    for i in 0..5 {
        let mut changed = calls.clone();
        let edges = changed.get_mut(&id).unwrap();
        match i {
            0 => edges[0].1.result_view = ResultView::LoadedSlot,
            1 => edges[0].1.arguments[0].view = ArgumentView::Register(1),
            2 => edges[0].1.destination = 4,
            3 => {
                let duplicate = edges[0].clone();
                edges.push(duplicate);
            }
            _ => edges.clear(),
        }
        assert!(authority.verify_read_calls(&changed, &returns).is_err());
    }
    // The function object, signature and originating declaration survive;
    // the body no longer forwards its input. The old edge must be revoked.
    let ret = target
        .get_first_basic_block()
        .unwrap()
        .get_last_instruction()
        .unwrap();
    assert!(ret.set_operand(0, context.i64_type().const_int(9, false)));
    let remaining = authority.discard_stale(&module);
    assert!(authority.verify_read_calls(&remaining, &returns).is_err());
}
