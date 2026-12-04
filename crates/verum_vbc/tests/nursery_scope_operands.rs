//! Lexical nurseries observe the tasks that actually ran, including after a task switch.
#![cfg(feature = "codegen")]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::interpreter::{Interpreter, InterpreterError};
use verum_vbc::{
    VbcModule,
    instruction::{Instruction, Reg, RegRange},
};
use verum_vbc::{deserialize::deserialize_module_validated, serialize::serialize_module};

const SYMBOLS: &str = "mod.vr prelude\nbase/mod.vr mount:Heap\nbase/memory.vr Heap\ncollections/mod.vr mount:List\ncollections/list.vr List\nbase/result.vr Error\nasync/nursery.vr NurseryError";
const CLIENT: &str = r#"
    module nursery_client;
    mount core.async.nursery.NurseryError;
    static mut total: Int = 0;
    async fn add(delta: Int) -> Int {
        unsafe { total += delta; }
        delta
    }
    async fn failed() -> Int {
        throw NurseryError.Panic("child 37")
    }
    async fn raw_failure() -> Int { throw 37 }
    pub async fn empty_scope() -> Int {
        nursery { };
        73
    }
    pub async fn configured() -> Int {
        unsafe { total = 0; }
        nursery(timeout: 1000, max_tasks: 3, on_error: wait_all) {
            spawn add(11);
            nursery(on_error: fail_fast) { spawn add(29); };
            spawn { add(33).await; };
        };
        unsafe { total }
    }
    async fn parent(delta: Int) -> Int {
        nursery { spawn add(delta); };
        delta
    }
    pub async fn switched() -> Int {
        unsafe { total = 0; }
        nursery(on_error: cancel_all) {
            spawn parent(31);
            spawn parent(42);
        };
        unsafe { total }
    }
    pub async fn recovered() -> Int {
        unsafe { total = 0; }
        let value = nursery(on_error: wait_all) {
            spawn failed();
            spawn add(36);
            0
        } recover |error| {
            match error {
                NurseryError.Panic(message) => if message == "child 37" { 37 } else { -1 },
                _ => -2,
            }
        };
        value + unsafe { total }
    }
    pub async fn propagated() -> Int {
        nursery { spawn raw_failure(); };
        0
    }
    pub async fn raw_cause() -> Int {
        nursery { spawn raw_failure(); 0 } recover |fault| {
            match fault {
                NurseryError.Panic(message) => if message == "unhandled exception: 37" { 73 } else { -1 },
                _ => -2,
            }
        }
    }
    fn add_thirty_three() -> Int { unsafe { total += 33; } 33 }
    fn read_total() -> Int { unsafe { total } }
    fn explicit() -> Int { 0 }
"#;

#[test]
fn scoped_children_run_once_and_propagate_failure() {
    let source = stdlib_client::module(SYMBOLS, CLIENT);
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for (layer, image) in [("source", source), ("wire", wire)] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for name in [
            "empty_scope",
            "configured",
            "switched",
            "recovered",
            "raw_cause",
        ] {
            let entry = vm
                .state
                .module
                .find_function_by_name(&format!("nursery_client.{name}"))
                .unwrap();
            let result = vm
                .execute_function(entry)
                .unwrap_or_else(|error| panic!("{layer} {name}: {error}"));
            assert_eq!(result.try_as_i64(), Some(73), "{layer} {name}");
        }
        let entry = vm
            .state
            .module
            .find_function_by_name("nursery_client.propagated")
            .unwrap();
        let error = vm.execute_function(entry).unwrap_err();
        assert!(
            matches!(error, InterpreterError::Panic { ref message } if message.contains("37")),
            "{layer}: {error}"
        );
    }
}

#[test]
fn scoped_children_finish_before_the_body_releases_its_owners() {
    let symbols = SYMBOLS.replace("base/result.vr Error", "base/result.vr Error Result")
        + "\nbase/protocols.vr Drop Drop#drop Debug Formatter FormatSpec FormatError TextAlignment Sign";
    let source = stdlib_client::module(
        &symbols,
        include_str!("fixtures/nursery_cleanup_order.vr"),
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for (layer, image) in [("source", source), ("wire", wire)] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, expected) in [("normal", 1327), ("failure", 129)] {
            let entry = vm
                .state
                .module
                .find_function_by_name(&format!("nursery_order.{name}"))
                .unwrap();
            let value = vm.execute_function(entry).unwrap();
            assert_eq!(value.try_as_i64(), Some(expected), "{layer} {name}");
        }
    }
}

#[test]
fn configured_values_reach_the_entered_nursery() {
    let image = stdlib_client::module(SYMBOLS, CLIENT);
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for image in [image, wire] {
        let entry = image
            .find_function_by_name("nursery_client.configured")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        let outer = vm.state.nurseries.get(0).unwrap();
        assert_eq!(outer.timeout_ms, 1000);
        assert_eq!(outer.max_tasks, 3);
        assert_eq!(outer.error_behavior, 1_u64.into());
        assert_eq!(outer.tasks.len(), 2);
        let inner = vm.state.nurseries.get(1).unwrap();
        assert_eq!(inner.error_behavior, 2_u64.into());
        assert_eq!(inner.tasks.len(), 1);
    }
}

fn replace_explicit_body(image: &mut VbcModule, instructions: &[Instruction]) {
    let entry = image
        .find_function_by_name("nursery_client.explicit")
        .unwrap();
    let offset = image.bytecode.len();
    for instruction in instructions {
        verum_vbc::bytecode::encode_instruction(instruction, &mut image.bytecode);
    }
    let length = image.bytecode.len() - offset;
    let function = image.get_function_mut(entry).unwrap();
    function.bytecode_offset = offset as u32;
    function.bytecode_length = length as u32;
    function.register_count = 8;
    function.instructions = Some(instructions.to_vec());
}

#[test]
fn explicit_spawn_keeps_the_queued_call_and_registers_a_closure_once() {
    use Instruction::*;
    let mut image = stdlib_client::module(SYMBOLS, CLIENT);
    let add = image.find_function_by_name("nursery_client.add").unwrap();
    let closure = image
        .find_function_by_name("nursery_client.add_thirty_three")
        .unwrap();
    replace_explicit_body(
        &mut image,
        &[
            NurseryInit { dst: Reg(2) },
            NurseryEnter { nursery: Reg(2) },
            LoadI {
                dst: Reg(3),
                value: 40,
            },
            Spawn {
                dst: Reg(4),
                func_id: add.0,
                args: RegRange::new(Reg(3), 1),
                lexical_types: Default::default(),
            },
            NurserySpawn {
                dst: Reg(5),
                nursery: Reg(2),
                task: Reg(4),
            },
            NewClosure {
                dst: Reg(6),
                func_id: closure.0,
                captures: Default::default(),
                owns_captures: false,
                capture_types: Some(Default::default()),
                lexical_types: Default::default(),
            },
            NurserySpawn {
                dst: Reg(5),
                nursery: Reg(2),
                task: Reg(6),
            },
            NurseryAwaitAll {
                success: Reg(7),
                nursery: Reg(2),
            },
            NurseryExit { nursery: Reg(2) },
            Ret { value: Reg(5) },
        ],
    );
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for image in [image, wire] {
        let entry = image
            .find_function_by_name("nursery_client.explicit")
            .unwrap();
        let total = image
            .find_function_by_name("nursery_client.read_total")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1));
        assert_eq!(vm.execute_function(total).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn mismatched_scope_exit_is_rejected() {
    use Instruction::*;
    let mut image = stdlib_client::module(SYMBOLS, CLIENT);
    replace_explicit_body(
        &mut image,
        &[
            NurseryInit { dst: Reg(0) },
            NurseryEnter { nursery: Reg(0) },
            NurseryInit { dst: Reg(1) },
            NurseryEnter { nursery: Reg(1) },
            NurseryExit { nursery: Reg(0) },
            Ret { value: Reg(0) },
        ],
    );
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for image in [image, wire] {
        let entry = image
            .find_function_by_name("nursery_client.explicit")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let error = vm.execute_function(entry).unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidBytecode { ref message, .. }
            if message.contains("exit does not match")),
            "{error}"
        );
    }
}

#[test]
fn deadlines_join_descendants_and_retire_owners_on_every_exit() {
    let source = stdlib_client::module(
        include_str!("fixtures/nursery_deadline.symbols"),
        include_str!("fixtures/nursery_deadline.vr"),
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for (layer, image) in [("source", source), ("wire", wire)] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for name in [
            "over_budget", "in_budget", "nested_timeout", "grandchild_timeout", "zero_budget",
            "explicit_return", "nested_return", "early_failure", "body_panic", "body_throw",
            "escape_loop", "expired_during_yield", "outgoing_owner",
        ] {
            let entry = vm.state.module.find_function_by_name(&format!("nursery_budget.{name}")).unwrap();
            let value = vm.execute_function(entry).unwrap_or_else(|error| panic!("{layer} {name}: {error}"));
            assert_eq!(value.try_as_i64(), Some(73), "{layer} {name}");
            if name == "over_budget" { assert_timeout_counts(&vm, layer); }
        }
        let entry = vm.state.module.find_function_by_name("nursery_budget.uncaught_body_panic").unwrap();
        let error = vm.execute_function(entry).unwrap_err();
        assert!(matches!(error, InterpreterError::Panic { ref message } if message == "original nursery failure 37"),
            "{layer} {error}");
    }
}

fn assert_timeout_counts(vm: &Interpreter, layer: &str) {
    let error = vm.state.nurseries.get(0).unwrap().accumulated_error.unwrap();
    let data = error.as_ptr::<u8>().wrapping_add(verum_vbc::interpreter::OBJECT_HEADER_SIZE);
    let object = vm.state.heap.get_object(data).unwrap();
    let ty = vm.state.type_name_index["core.async.nursery.NurseryError"];
    assert_eq!(object.type_id(), ty);
    let data = object.data_slice();
    let tag = u32::from_ne_bytes(data[..4].try_into().unwrap());
    let field_count = u32::from_ne_bytes(data[4..8].try_into().unwrap());
    assert_eq!(field_count, 2);
    let variant = vm.state.module.get_type(ty).unwrap().variants.iter().find(|variant| variant.tag == tag).unwrap();
    assert_eq!(vm.state.module.get_string(variant.name), Some("Timeout"));
    for (field, bytes) in variant.fields.iter().zip(data[8..].chunks_exact(8)) {
        let count = verum_vbc::Value::from_bits(u64::from_ne_bytes(bytes.try_into().unwrap())).try_as_i64();
        match vm.state.module.get_string(field.name).unwrap() {
            "pending_count" => assert_eq!(count, Some(1), "{layer}"),
            "completed_count" => assert_eq!(count, Some(2), "{layer}"),
            name => panic!("{layer}: unexpected Timeout field {name}"),
        }
    }
}
