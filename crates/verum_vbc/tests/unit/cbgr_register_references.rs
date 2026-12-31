//! Register reference authority is independent of retired environment settings.
use super::*;

/// The soundness property at the authority boundary: no user `Int` — of any
/// value or sign — is classified as a register-ref. This is the exact
/// function (and the exact seed value) from the T0367 acceptance.
#[test]
fn is_cbgr_ref_rejects_user_ints() {
    assert!(!is_cbgr_ref(&Value::from_i64(-131008744790)));
    // The full collision family -(k·2^32 + m) - 1 the legacy encoding
    // decoded to a small abs-index, plus assorted user ints and both
    // inline boundaries.
    for k in 0..64i64 {
        for m in [0i64, 1, 2, 1647571, 12242261, (1 << 24) - 1] {
            let bad = -(k * (1i64 << 32) + m) - 1;
            assert!(
                !is_cbgr_ref(&Value::from_i64(bad)),
                "user Int {} (k={}, m={}) misclassified as a register-ref",
                bad,
                k,
                m
            );
        }
    }
    for &i in &[0i64, 1, -1, i64::MIN, i64::MAX, -4296614867] {
        assert!(!is_cbgr_ref(&Value::from_i64(i)), "user Int {} misread", i);
    }
    // Other Value kinds are not register-refs either.
    assert!(!is_cbgr_ref(&Value::unit()));
    assert!(!is_cbgr_ref(&Value::from_bool(true)));
    assert!(!is_cbgr_ref(&Value::from_f64(1.5)));
}

/// A genuinely-encoded register-ref round-trips through the authority:
/// encode → is_cbgr_ref true → decode → same (abs, gen); mutability
/// preserved and strippable.
#[test]
fn encoded_regref_roundtrips() {
    let cases = [
        (0u32, 1u32, false),
        (7, 3, true),
        (1023, CBGR_NO_CHECK_GENERATION, false),
        (12242261, 42, true), // the T0367 abs — a *legitimate* ref here
        ((1 << 24) - 1, (1 << 22) - 1, true),
    ];
    for (abs, generation, mutable) in cases {
        let enc = if mutable {
            encode_cbgr_ref_mut(abs, generation)
        } else {
            encode_cbgr_ref(abs, generation)
        };
        assert!(is_cbgr_ref(&enc), "encoded regref not classified (abs={})", abs);
        assert!(!enc.is_int(), "a tagged regref must not be an Int");
        let (dabs, dgen) = decode_cbgr_ref(enc);
        assert_eq!(dabs, abs, "abs round-trip");
        assert_eq!(dgen, generation & ((1 << 22) - 1), "gen round-trip mod 2^22");
        assert_eq!(is_cbgr_ref_mutable(enc), mutable, "mutability round-trip");

        let shared = strip_cbgr_ref_mutability(enc);
        assert!(is_cbgr_ref(&shared));
        assert!(!is_cbgr_ref_mutable(shared), "strip must clear mutability");
        let (sabs, sgen) = decode_cbgr_ref(shared);
        assert_eq!((sabs, sgen), (abs, generation & ((1 << 22) - 1)));
    }
}

#[test]
fn obsolete_environment_setting_cannot_restore_integer_references() {
    // Use fresh processes: environment caches must not make the result depend
    // on test order, and no process-global environment mutation is needed.
    for setting in ["1", "true", "0", ""] {
        for test in ["is_cbgr_ref_rejects_user_ints", "encoded_regref_roundtrips"] {
            let name = format!("interpreter::dispatch_table::handlers::cbgr_helpers::tests::{test}");
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", &name, "--nocapture"])
                .env("VERUM_CBGR_LEGACY_INT_REFS", setting)
                .output()
                .expect("execute isolated reference authority control");
            let stdout = verum_common::Text::from_utf8_lossy(&output.stdout);
            let stderr = verum_common::Text::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "setting={setting:?}, test={test}\n{stdout}\n{stderr}");
            assert!(stdout.contains("1 passed; 0 failed"), "control did not run: {stdout}");
        }
    }
}

#[test]
fn checked_operands_follow_the_register_window_and_refuse_unchecked_sentinels() {
    let window = 1 << CBGR_REGREF_GEN_BITS;
    for start in [window - 1, window, window + 1, 2 * window + 7] {
        for mutable in [false, true] {
            let encoded = Value::cbgr_regref(5, start, mutable).cbgr_regref_generation();
            assert!(checked_operand_generation(encoded, start));
            assert!(!checked_operand_generation(encoded, start + 1));
            assert!(!checked_operand_generation(encoded, start - 1));
        }
    }
    for high in [0, window, 2 * window] {
        let current = high | crate::interpreter::registers::GEN_NO_CHECK;
        let encoded = Value::cbgr_regref(7, current, false).cbgr_regref_generation();
        assert!(!checked_operand_generation(encoded, current));
    }
}

#[test]
fn ref_and_ref_mut_never_issue_unchecked_carriers_on_real_reuse() {
    use crate::{
        bytecode::encode_instruction,
        instruction::{Instruction, Reg},
        interpreter::{
            dispatch_table::{DISPATCH_TABLE, DispatchResult},
            registers::{GEN_MAX, TaskRegisters},
        },
        module::{FunctionDescriptor, FunctionId, VbcModule},
    };

    let mut module = VbcModule::new("registers".into());
    let mut body = FunctionDescriptor::new(module.intern_string("refs"));
    let id = FunctionId(0);
    body.id = id;
    body.register_count = 3;
    body.has_source_body = true;
    body.bytecode_offset = 0;
    for inst in [
        Instruction::Ref {
            dst: Reg(1),
            src: Reg(0),
        },
        Instruction::RefMut {
            dst: Reg(2),
            src: Reg(0),
        },
        Instruction::RetV,
    ] {
        encode_instruction(&inst, &mut module.bytecode);
    }
    body.bytecode_length = module.bytecode.len() as u32;
    module.add_function(body);
    module.header.function_table_count = 1;
    let mut state = InterpreterState::new(module.into());
    assert!(state.config.cbgr_enabled);
    let mut parked = TaskRegisters::default();
    let window = 1 << CBGR_REGREF_GEN_BITS;
    let marker = CBGR_NO_CHECK_GENERATION;
    for paged in [false, true] {
        if paged {
            state.registers.push_frame(3);
            state.registers.switch_task(&mut parked);
        }
        for (boundary, expected) in [
            (marker, marker + 1),
            (window, window),
            (window + marker, window + marker + 1),
            (
                (GEN_MAX & !(window - 1)) | marker,
                (GEN_MAX & !(window - 1)) | (marker + 1),
            ),
        ] {
            // The slot is live in a first frame, retired and then reused
            // on the generation that used to issue the unchecked marker.
            let file = &mut state.registers;
            file.push_frame(3);
            let slot = file.physical_slot(0);
            assert_eq!(slot != 0, paged);
            file.pop_frame(0);
            file.seed_observer_generation(slot.try_into().unwrap(), boundary - 3);
            file.push_frame(3);
            file.pop_frame(0);
            file.push_frame(3);
            assert_eq!(file.physical_slot(0), slot);
            state.call_stack.push_frame(id, 3, 0, Reg(0)).unwrap();
            state.set_reg(Reg(0), Value::from_i64(41));
            for dst in [1, 2] {
                let pc = state.pc();
                let op = state.module.bytecode[pc as usize];
                state.set_pc(pc + 1);
                assert!(matches!(
                    DISPATCH_TABLE[op as usize](&mut state).unwrap(),
                    DispatchResult::Continue
                ));
                let value = state.get_reg(Reg(dst));
                assert_eq!(value.cbgr_regref_is_mut(), dst == 2);
                assert_eq!(decode_cbgr_ref(value), (slot, expected & (window - 1)));
                let tag = value.cbgr_regref_generation();
                assert!(checked_operand_generation(tag, expected));
                assert!(validate_cbgr_generation(&state, slot, tag).is_ok());
            }
            assert_eq!(state.registers.get_generation_epoch(slot), (expected, 0));
            // A direct explicit no-check request still obeys the tier contract.
            assert!(!checked_operand_generation(marker, expected));
            assert!(validate_cbgr_generation(&state, slot, marker).is_ok());
            state.registers.bump_generation(slot);
            for dst in [1, 2] {
                let tag = state.get_reg(Reg(dst)).cbgr_regref_generation();
                assert!(matches!(
                    validate_cbgr_generation(&state, slot, tag),
                    Err(InterpreterError::CbgrPanic { .. })
                ));
            }
            state.call_stack.pop_frame().unwrap();
            state.registers.pop_frame(0);
        }
    }
}
