//! Compare ordinary dispatch with repeated host entries into one admitted image.
//! Only the declaration and operands can survive a visit to a typed site.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instruction,
    copy_plan::CopyFailure,
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{FieldDescriptor, TypeDescriptor, TypeKind},
};

const ENTRY: FunctionId = FunctionId(0);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const CELL: TypeRef = TypeRef::Concrete(TypeId(TypeId::FIRST_USER));
const OWNER: Reg = Reg(300);
const COPY: Reg = Reg(301);
const DROP_LIMIT: &str = "typed destruction exceeds its runtime work budget";

fn program(before: &[I], site: I, after: &[I], result: TypeRef) -> (VbcModule, u32) {
    let mut module = VbcModule::new("typed_sites".into());
    let width = size_of::<Value>() as u32;
    let mut cell = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: module.intern_string("Cell"),
        kind: TypeKind::Record,
        resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
        size: width,
        alignment: width,
        ..Default::default()
    };
    cell.fields.push(FieldDescriptor {
        name: module.intern_string("payload"),
        type_ref: INT,
        declaration_type: Some(INT),
        ..Default::default()
    });
    module.types.push(cell);
    module.header.type_table_count = 1;
    let mut entry = FunctionDescriptor::new(module.intern_string("visit"));
    entry.id = ENTRY;
    entry.params.push(ParamDescriptor {
        name: module.intern_string("input"),
        type_ref: INT,
        ..Default::default()
    });
    entry.register_count = 303;
    entry.return_type = result;
    for op in before {
        encode_instruction(op, &mut module.bytecode);
    }
    encode_instruction(&site, &mut module.bytecode);
    let next = module.bytecode.len() as u32;
    for op in after {
        encode_instruction(op, &mut module.bytecode);
    }
    entry.bytecode_length = module.bytecode.len() as u32;
    module.add_function(entry);
    module.header.function_table_count = 1;
    (module, next)
}

fn machines(module: VbcModule) -> [Interpreter; 2] {
    let bytes = serialize_module(&module).unwrap();
    [
        Interpreter::try_new_validated(module.into()).unwrap(),
        InterpreterImage::decode(&bytes)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap(),
    ]
}

fn warm_copy(vm: &mut Interpreter) {
    for input in [17, -81, 903] {
        let frees = vm.state.heap.stats().total_frees;
        let result = vm
            .execute_function_with_args(ENTRY, &[Value::from_i64(input)])
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(input));
        assert_eq!(vm.state.heap.stats().total_frees - frees, 2);
    }
}

fn exhaust(vm: &mut Interpreter, next: u32, expected: &str) {
    let frees = vm.state.heap.stats().total_frees;
    vm.state.config.typed_copy_limits.max_work = 0;
    let error = vm
        .execute_function_with_args(ENTRY, &[Value::from_i64(65)])
        .unwrap_err();
    assert!(
        matches!(&error, InterpreterError::InvalidOperand { message } if message == expected),
        "{error:?}"
    );
    assert_eq!(vm.state.pc(), next);
    assert_eq!(vm.state.heap.stats().total_frees, frees);
}

fn new_cell() -> [I; 2] {
    [
        I::New {
            dst: OWNER,
            type_id: TypeId::FIRST_USER,
            field_count: 1,
        },
        I::SetF {
            obj: OWNER,
            field_idx: 0,
            value: Reg(0),
        },
    ]
}

fn copy_to(dst: Reg) -> (VbcModule, u32) {
    let [allocate, fill] = new_cell();
    program(
        &[allocate, fill, I::LoadI { dst, value: -1 }],
        I::CloneTyped {
            dst,
            src: OWNER,
            type_ref: CELL,
        },
        &[
            // Changing the original must leave this visit's copy intact.
            I::LoadI {
                dst: Reg(1),
                value: 0,
            },
            I::SetF {
                obj: OWNER,
                field_idx: 0,
                value: Reg(1),
            },
            I::GetF {
                dst: Reg(2),
                obj: dst,
                field_idx: 0,
            },
            I::DropTyped {
                src: OWNER,
                type_ref: CELL,
            },
            I::DropTyped {
                src: dst,
                type_ref: CELL,
            },
            I::Ret { value: Reg(2) },
        ],
        INT,
    )
}

#[test]
fn warm_copy_reads_fresh_storage_and_preserves_destination_on_refusal() {
    let (module, next) = copy_to(COPY);
    for mut vm in machines(module) {
        warm_copy(&mut vm);
        exhaust(&mut vm, next, CopyFailure::WorkLimit.message());
        assert_eq!(vm.state.get_reg(COPY).try_as_i64(), Some(-1));
        assert!(vm.state.heap.contains(vm.state.get_reg(OWNER).as_ptr()));
    }
}

fn check_drop(before: &[I], type_ref: TypeRef, releases: u64, check_owner: impl Fn(&Interpreter)) {
    let (module, next) = program(
        before,
        I::DropTyped {
            src: OWNER,
            type_ref,
        },
        &[I::Ret { value: OWNER }],
        TypeRef::Concrete(TypeId::UNIT),
    );
    for mut vm in machines(module) {
        for input in [22, 77, -130] {
            let frees = vm.state.heap.stats().total_frees;
            let result = vm
                .execute_function_with_args(ENTRY, &[Value::from_i64(input)])
                .unwrap();
            assert!(result.is_unit());
            assert_eq!(vm.state.heap.stats().total_frees - frees, releases);
        }
        exhaust(&mut vm, next, DROP_LIMIT);
        check_owner(&vm);
    }
}

#[test]
fn warm_destruction_charges_each_owner_before_release() {
    check_drop(&new_cell(), CELL, 1, |vm| {
        assert!(vm.state.heap.contains(vm.state.get_reg(OWNER).as_ptr()));
    });
}

#[test]
fn warm_immediate_retirement_cannot_skip_a_new_zero_budget() {
    check_drop(
        &[I::Mov {
            dst: OWNER,
            src: Reg(0),
        }],
        INT,
        0,
        |vm| {
            assert_eq!(vm.state.get_reg(OWNER).try_as_i64(), Some(65));
        },
    );
}

#[test]
fn replacing_the_module_at_the_same_typed_pc_changes_the_copy_destination() {
    let (first, next) = copy_to(COPY);
    let (second, other_next) = copy_to(Reg(302));
    assert_eq!(next, other_next);
    let replacement = InterpreterImage::decode(&serialize_module(&second).unwrap()).unwrap();
    for mut vm in machines(first) {
        warm_copy(&mut vm);
        let original = vm.state.module.clone();
        vm.state.module = replacement.module().clone();
        warm_copy(&mut vm);
        vm.state.module = original;
        warm_copy(&mut vm);
    }
}
