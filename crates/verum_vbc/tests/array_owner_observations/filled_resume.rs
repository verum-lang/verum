//! Host access terminates the proof of a private, preserved fill, including
//! when the host changes only the payload and restores the exact wire cost.
use super::*;

fn replace_slot(vm: &mut Interpreter, data: *mut u8, index: usize, word: Value) {
    let backing = vm
        .state
        .heap
        .get_object(data)
        .expect("live observed backing");
    assert_eq!(backing.size() as usize, 64 * size_of::<Value>());
    assert!(index < 49);
    // SAFETY: dispatch is stopped. The caller established a live initialized
    // slot in this 64-Value buffer. The exclusive VM borrow spans the write,
    // with no borrowed payload slice or header mutation.
    unsafe {
        backing
            .data_ptr()
            .cast::<Value>()
            .add(index)
            .write_unaligned(word);
    }
}

fn check_slots(vm: &Interpreter, data: *mut u8, changed: usize, replacement: Value, last: Value) {
    let backing = vm
        .state
        .heap
        .get_object(data)
        .expect("retained array storage");
    let slots = &backing.data_slice()[..49 * size_of::<Value>()];
    for (i, slot) in slots.chunks_exact(size_of::<Value>()).enumerate() {
        let expected = if i == changed {
            replacement
        } else if i == 48 {
            last
        } else {
            Value::from_i64(73)
        };
        assert_eq!(slot, expected.to_bits().to_ne_bytes(), "slot {i}");
    }
}

#[test]
fn a_host_edit_before_record_creation_revokes_even_a_completed_fill_on_resume() {
    // The deadline keeps the initial backing until the first paid push.
    // Without a deadline NewList itself can publish the counted fill.
    for (timeout, skipped) in [(30_000, 1), (0, 2)] {
        interrupted_fill(timeout, skipped);
    }
}

fn interrupted_fill(timeout: u64, skipped: u64) {
    // Push 33 installs the final backing but still owes 16 writes. Step
    // 296 has cloned the final seed, step 297 has pushed it, step 301 has
    // left the loop and step 302 has also installed the local binding.
    for (stop, len) in [(201, 33), (296, 48), (297, 49), (301, 49), (302, 49)] {
        // A valid scalar would pass a repeated scan. It still cannot
        // restore the right to transfer a buffer observed by the host.
        for replacement in [Value::unit(), Value::from_i64(97)] {
            for (image, mut vm) in packet_machines(ReturnArray::LastUse)
                .into_iter()
                .enumerate()
            {
                vm.state.config.timeout_ms = timeout;
                vm.state.config.jit_policy = verum_vbc::jit::JitPolicy::Disabled;
                let grant = if image == 0 { 0 } else { skipped + 2 };
                let before_warm = vm.state.heap.stats().elided_allocs;
                let old = vm.execute_function(ID).unwrap();
                assert_eq!(vm.state.heap.stats().elided_allocs - before_warm, grant);
                let prior = check_packet(&vm, old);
                let start = vm.state.global_instruction_count;
                let limit = start + stop;
                let elided = vm.state.heap.stats().elided_allocs;
                vm.state.config.max_instructions = limit;
                assert!(matches!(
                    vm.execute_function(ID),
                    Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
                ));
                let owner = vm.state.get_reg(ARRAY);
                let observed = backing_of(&vm, owner, len);
                let changed = len as usize - 1;
                assert_ne!(observed, prior);
                assert_contents(&vm, observed, 64, len as usize);
                if stop == 302 {
                    assert_eq!(owner.to_bits(), vm.state.get_reg(Reg(5)).to_bits());
                }
                let epoch = vm.state.heap.current_epoch();
                let generation = vm.state.heap.get_object(observed).unwrap().generation();
                replace_slot(&mut vm, observed, changed, replacement);
                let last = if stop == 296 {
                    let captured = Value::from_i64(99);
                    assert_eq!(vm.state.get_reg(Reg(4)).try_as_i64(), Some(73));
                    vm.state.set_reg(Reg(4), captured);
                    captured
                } else {
                    Value::from_i64(73)
                };
                let stopped = vm.state.heap.stats().clone();
                assert_eq!(
                    stopped.elided_allocs - elided,
                    skipped * u64::from(image != 0 && stop >= 297)
                );
                vm.state.config.max_instructions = 0;
                vm.state.global_instruction_count = limit;
                let result = dispatch_loop_table(&mut vm.state).unwrap();
                assert_eq!(vm.state.global_instruction_count - start, 308);
                let after = vm.state.heap.stats();
                assert_eq!(after.elided_allocs, stopped.elided_allocs);
                assert_eq!(after.total_frees, stopped.total_frees);
                let field = packet_field(&vm, result, 0);
                let copied = backing_of(&vm, field, 49);
                assert_ne!(field.to_bits(), owner.to_bits());
                assert_ne!(copied, observed);
                assert_eq!(vm.state.heap.current_epoch(), epoch);
                assert_eq!(
                    vm.state.heap.get_object(observed).unwrap().generation(),
                    generation
                );
                assert_eq!(backing_of(&vm, owner, 49), observed);
                check_slots(&vm, observed, changed, replacement, last);
                check_slots(&vm, copied, changed, replacement, last);

                // Changing the old source again cannot affect the copy.
                // A fresh call on this same interpreter can regain the grant.
                let second = Value::from_i64(101);
                replace_slot(&mut vm, observed, changed, second);
                let before = vm.state.heap.stats().elided_allocs;
                let fresh = vm.execute_function(ID).unwrap();
                assert_eq!(vm.state.heap.stats().elided_allocs - before, grant);
                let fresh_data = check_packet(&vm, fresh);
                assert_ne!(fresh_data, observed);
                assert_ne!(fresh_data, copied);
                assert_eq!(check_packet(&vm, old), prior);
                assert_eq!(backing_of(&vm, packet_field(&vm, result, 0), 49), copied);
                check_slots(&vm, observed, changed, second, last);
                check_slots(&vm, copied, changed, replacement, last);
            }
        }
    }
}
