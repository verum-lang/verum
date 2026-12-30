//! A free temporary used by an earlier method can still be an implicit
//! receiver. Check the linked bytecode, including the empty iteration edge.
use super::compile_source;
use crate::{
    bytecode::decode_relocatable,
    instruction::{Instruction as I, Reg},
    module::VbcModule,
};

// Keep both steps on the declared Iterator path, including the control.
// Use a real method receiver before the first loop. Text.trim lowers to
// TextExtended and no longer leaves a CallM receiver in the window.
const SOURCE: &str = r#"module caller;
    mount core.base.iterator.Range;
    fn observe(left: Int, right: Int) -> Int { left + right }
    fn nested() -> Int {
        let word = "abc".reverse();
        for i in (Range { current: 0, end: 3, inclusive: false }) {
            for j in (Range { current: i, end: 4, inclusive: false }) { observe(i, j); }
        }
        0
    }
    fn plain() -> Int {
        for i in (Range { current: 0, end: 3, inclusive: false }) {
            for j in (Range { current: i, end: 4, inclusive: false }) { observe(i, j); }
        }
        0
    }
    fn sequential() -> Int {
        let word = "abc".reverse();
        for i in (Range { current: 0, end: 3, inclusive: false }) { observe(i, i); }
        for j in (Range { current: 0, end: 4, inclusive: false }) { observe(j, j); }
        0
    }
"#;

fn body(m: &VbcModule, name: &str) -> verum_common::List<I> {
    let f = m
        .get_function(m.find_function_by_name(name).unwrap())
        .unwrap();
    let start = f.bytecode_offset as usize;
    decode_relocatable(&m.bytecode[start..start + f.bytecode_length as usize])
        .unwrap()
        .into()
}

fn steps(code: &[I]) -> [usize; 2] {
    let mut calls = code
        .windows(2)
        .enumerate()
        .filter_map(|(i, pair)| matches!(pair, [I::CallM { .. }, I::IsVar { .. }]).then_some(i));
    let sites = [calls.next().unwrap(), calls.next().unwrap()];
    assert_eq!(calls.next(), None);
    sites
}

fn check_window(code: &[I], call: usize, next: usize) -> [Reg; 3] {
    let [
        I::CallM {
            dst: result,
            receiver,
            ..
        },
        I::IsVar {
            dst: tag, value, ..
        },
        I::JmpIf { cond, offset },
        I::GetVariantData {
            dst: item,
            variant,
            field: 0,
        },
        I::LoadUnit { dst: cleared },
    ] = &code[call..call + 5]
    else {
        panic!("step shell still live at first observer: {code:?}");
    };
    assert_eq!(result, value);
    assert_eq!(result, variant);
    assert_eq!(result, cleared);
    assert_eq!(tag, cond);
    assert!(call + 4 < next);
    // Exhaustion must run the normal owning cleanup before killing the
    // shell. Follow the actual jump over the exceptional cleanup.
    let none = (call + 2).checked_add_signed(*offset as isize).unwrap();
    assert!(
        matches!(code[none], I::DropTyped { src, .. } if src == *receiver),
        "{code:?}"
    );
    assert!(matches!(code[none + 1], I::TryEnd));
    let I::Jmp { offset } = code[none + 2] else {
        panic!("{code:?}")
    };
    let done = (none + 2).checked_add_signed(offset as isize).unwrap();
    assert!(
        matches!(code[done], I::LoadUnit { dst } if dst == *result),
        "{code:?}"
    );
    [*result, *tag, *item]
}

#[test]
fn receiver_history_isolates_both_nested_step_windows_before_the_observer() {
    let (_, m) = compile_source(SOURCE, false);
    let code = body(&m, "caller.nested");
    let [outer, inner] = steps(&code);
    let receiver = code.as_slice()[..outer]
        .iter()
        .find_map(|op| {
            if let I::CallM { receiver, .. } = op {
                Some(*receiver)
            } else {
                None
            }
        })
        .unwrap_or_else(|| panic!("missing preceding receiver: {code:?}"));
    let observer = m.find_function_by_name("caller.observe").unwrap();
    let observed = code.iter().position(|op| {
        matches!(op, I::Call { func_id, args, .. } if *func_id == observer.0 && args.count == 2)
    }).unwrap_or_else(|| panic!("missing nested observer: {code:?}"));
    let outer = check_window(&code, outer, inner);
    let inner = check_window(&code, inner, observed);
    let mut used = verum_common::Set::new();
    used.insert(receiver);
    for slot in outer.into_iter().chain(inner) {
        assert!(used.insert(slot), "reused {slot:?}: {code:?}");
    }

    // Without a prior temporary receiver there is no reason to reserve
    // a private window. The ordinary scalar loop keeps its old lowering.
    let control = body(&m, "caller.plain");
    let [first, _] = steps(&control);
    assert!(
        !matches!(control[first + 4], I::LoadUnit { .. }),
        "{control:?}"
    );
}

#[test]
fn completed_loop_does_not_displace_the_next_loops_temporaries() {
    let (_, m) = compile_source(SOURCE, false);
    let code = body(&m, "caller.sequential");
    let [first, next] = steps(&code);
    assert!(matches!(code[first + 4], I::LoadUnit { .. }));
    assert!(!matches!(code[next + 4], I::LoadUnit { .. }), "{code:?}");
}
