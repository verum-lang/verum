//! Live allocation identity alone does not grant direct array access.
use super::*;
use crate::VbcModule;
use verum_common::layout::ALLOCATION_HEADER_SIZE;

#[test]
fn revalidated_arrays_keep_both_direct_record_guards() {
    let mut state = InterpreterState::new(VbcModule::new("record_access".into()).into());
    // A private constructor starts with UNIT backing. Reissue retags it LIST.
    for kind in [TypeId::UNIT, TypeId::LIST] {
        let backing = state.heap.alloc_array(kind, 1).unwrap();
        let one = Value::from_i64(1);
        let data = Value::from_ptr(backing.as_ptr());
        let owner = state
            .heap
            .alloc_with_init(TypeId::LIST, 3 * size_of::<Value>(), |bytes| {
                for (slot, value) in bytes.chunks_exact_mut(8).zip([one, one, data]) {
                    slot.copy_from_slice(&value.to_bits().to_ne_bytes());
                }
            })
            .unwrap();
        let list = Value::from_ptr(owner.as_ptr());
        let ticket = Field::issued(&owner, &backing, 1);
        let check = |state: &InterpreterState, allowed: bool| {
            let pair = live_array(
                state,
                &ticket.owner,
                &ticket.backing,
                ticket.capacity,
                ticket.length,
                list,
                Value::unit(),
            )
            .expect("both allocation identities must still match");
            let ordinary = [list, data]
                .into_iter()
                .all(|p| direct_record(state, p).is_some());
            assert_eq!(ordinary, allowed);
            assert_eq!(check_direct_array(state, &pair).is_some(), ordinary);
        };
        check(&state, true);
        for addr in [owner.as_ptr().addr(), backing.as_ptr().addr()] {
            state.cbgr_mutable_ptrs.insert(addr);
            check(&state, false);
            state.cbgr_mutable_ptrs.remove(&addr);

            for base in [addr, addr - ALLOCATION_HEADER_SIZE as usize] {
                state.cbgr_allocations.insert(base);
                check(&state, false);
                state.cbgr_allocations.remove(&base);
            }

            // A one-past-end address is accessible, an interior byte is not.
            state.cbgr_bridge_extents.insert(addr - 1, 1);
            check(&state, true);
            state.cbgr_bridge_extents.insert(addr - 1, 2);
            check(&state, false);
            state.cbgr_bridge_extents.remove(&(addr - 1));
            check(&state, true);
        }
    }
}
