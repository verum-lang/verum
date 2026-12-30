//! A zero-trip copy and a live alias both require an unchanged physical slot.
use super::{Allocation, Issue, Value, Window, heap::Heap};
use crate::interpreter::registers::{GEN_INITIAL, GEN_MAX};

#[test]
fn optional_copy_requires_the_issued_origin_and_unchanged_generation() {
    let mut heap = Heap::new();
    let mut window = Window::default();
    let stamp = (8, 2);
    let mut issue = |pc| {
        let object = heap.alloc_byte_literal(b"ok").unwrap();
        window.issued.push(Issue {
            pc,
            descriptor: Allocation::issued(&object),
            bytes: object.size() as usize,
            ptr: object.data_ptr().wrapping_add(16).addr(),
            len: 2,
        });
        Value::from_ptr(object.as_ptr())
    };
    let first = issue(13);
    let second = issue(27);
    assert!(window.accepts_optional(13, first, stamp, stamp));
    assert!(window.accepts_optional(27, second, stamp, stamp));
    assert!(window.accepts_optional(31, Value::unit(), stamp, stamp));
    assert!(!window.accepts_optional(31, first, stamp, stamp));
    assert!(!window.accepts_optional(13, second, stamp, stamp));
    assert!(!window.accepts_optional(13, Value::from_i64(0), stamp, stamp));
    for value in [first, Value::unit()] {
        assert!(!window.accepts_optional(13, value, stamp, (9, 2)));
        assert!(!window.accepts_optional(13, value, stamp, (8, 3)));
        assert!(!window.accepts_optional(13, value, (GEN_MAX, 2), (GEN_INITIAL, 3)));
    }
    // Same PC on the next invocation, a different physical allocation.
    let mut replacement = window.issued.pop().unwrap();
    window.clear();
    assert!(!window.accepts_optional(13, first, stamp, stamp));
    replacement.pc = 13;
    window.issued.push(replacement);
    assert!(!window.accepts_optional(13, first, stamp, stamp));
    assert!(window.accepts_optional(13, second, stamp, stamp));
}

#[test]
fn byte_view_exit_uses_the_exact_end_pc_and_path_specific_drop() {
    use super::ViewPlan;
    use crate::{
        FunctionDescriptor, FunctionId, VbcModule,
        bytecode::{decode_instruction, encode_instructions_with_fixup},
        instruction::{Instruction as I, Reg, TextSubOpcode},
        module::ParamDescriptor,
        types::{CbgrTier, Mutability, TypeId, TypeRef},
    };

    let mut m = VbcModule::new("views".into());
    let mut f = FunctionDescriptor::new(m.intern_string("reader"));
    f.id = FunctionId(0);
    f.has_source_body = true;
    f.register_count = 4;
    f.return_type = TypeRef::Concrete(TypeId::UNIT);
    f.params.push(ParamDescriptor {
        name: m.intern_string("text"),
        type_ref: TypeRef::Concrete(TypeId::TEXT),
        ..Default::default()
    });
    let code = [
        I::TextExtended {
            sub_op: TextSubOpcode::AsBytes as u8,
            operands: [1, 0].into(),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::LoadTrue { dst: Reg(3) },
        I::JmpIf {
            cond: Reg(3),
            offset: 2,
        },
        I::RetV,
        I::DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Reference {
                tier: CbgrTier::Tier0,
                mutability: Mutability::Immutable,
                inner: Box::new(TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)))),
            },
        },
        I::RetV,
    ];
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    let plan = ViewPlan::prove(&m, id).expect("two distinct return paths");
    let mut pc = 0;
    let ends = code.map(|_| {
        decode_instruction(&m.bytecode, &mut pc).unwrap();
        pc as u32
    });
    let site = u16::try_from(ends[0]).unwrap();
    for (end, dropped) in [(ends[4], false), (ends[6], true)] {
        let row = plan.exit(end).unwrap();
        assert_eq!(row.primary(Reg(1)), Some((site, false)));
        assert_eq!(row.primary(Reg(2)), Some((site, dropped)));
        assert!(row.needs_clear(Reg(1)));
        assert_eq!(row.needs_clear(Reg(2)), !dropped);
        assert!(!row.needs_clear(Reg(3)));
        assert!(plan.exit(end - 1).is_none());
        assert!(plan.exit(end + (1 << 16)).is_none());
    }
}
