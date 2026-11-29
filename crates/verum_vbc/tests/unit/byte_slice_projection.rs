use super::{alloc_byte_list, alloc_byte_list_packed, extract_byte_slice};
use crate::instruction::Reg;
use crate::interpreter::{
    dispatch_table::handlers::{cbgr_helpers, list_storage},
    state::InterpreterState,
};
use crate::module::VbcModule;
use crate::value::Capabilities;

#[test]
fn byte_readers_copy_only_the_live_window_in_each_list_layout() {
    for allocate in [alloc_byte_list, alloc_byte_list_packed] {
        let mut state = InterpreterState::new(VbcModule::new("byte_window".into()).into());
        let base = state.registers.push_frame(1);
        let list = allocate(&mut state, &[1, 0, 0x80, 0xff, 2]).unwrap();
        let owner = cbgr_helpers::resolve_receiver_place(&state, list).unwrap();
        let full = list_storage::project_view(&mut state, &owner, 0, None)
            .unwrap()
            .unwrap();
        let subrange = state
            .heap
            .project_subsequence(full, 1, 3, Capabilities::READ_ONLY)
            .unwrap();
        state.registers.set(base, Reg(0), subrange);
        assert_eq!(
            extract_byte_slice(&state, 0, base).unwrap(),
            [0, 0x80, 0xff]
        );
        let empty = state
            .heap
            .project_subsequence(subrange, 3, 0, Capabilities::READ_ONLY)
            .unwrap();
        state.registers.set(base, Reg(0), empty);
        assert!(extract_byte_slice(&state, 0, base).unwrap().is_empty());
        state.heap.revoke_projections(list.as_ptr::<u8>() as usize);
        for revoked in [subrange, empty] {
            state.registers.set(base, Reg(0), revoked);
            assert!(extract_byte_slice(&state, 0, base).is_err());
        }
    }
}
