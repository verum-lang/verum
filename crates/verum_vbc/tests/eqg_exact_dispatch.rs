//! Exercise EqG through the table interpreter, including its call and return path.
use std::sync::Arc;
use verum_vbc::{
    Value,
    bytecode::encode_instruction,
    instruction::{Instruction, Reg},
    interpreter::Interpreter,
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeRef},
};

const KEY: TypeId = TypeId(TypeId::FIRST_USER);
const ENCODED: FunctionId = FunctionId(0);
const RUNTIME: FunctionId = FunctionId(1);

fn function(module: &mut VbcModule, name: &str, body: Instruction) {
    let mut f = FunctionDescriptor::new(module.intern_string(name));
    f.id = FunctionId(module.functions.len() as u32);
    f.register_count = 3;
    f.has_source_body = true;
    f.return_type = TypeRef::Concrete(TypeId::BOOL);
    for param in ["self", "other"] {
        f.params.push(ParamDescriptor {
            name: module.intern_string(param),
            type_ref: TypeRef::Concrete(KEY),
            ..Default::default()
        });
    }
    f.bytecode_offset = module.bytecode.len() as u32;
    encode_instruction(&body, &mut module.bytecode);
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
    module.add_function(f);
}

fn image(encoded: &str, methods: &[(&str, Reg)]) -> VbcModule {
    let mut module = VbcModule::new("eqg".into());
    let mut key = TypeDescriptor {
        id: KEY,
        name: module.intern_string("Key"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    key.fields.push(FieldDescriptor {
        name: module.intern_string("bit"),
        type_ref: TypeRef::Concrete(TypeId::BOOL),
        ..Default::default()
    });
    module.add_type(key);
    let selector = module.intern_string(encoded).0 + 1;
    for (name, protocol_id) in [("encoded", selector), ("runtime", 0)] {
        function(
            &mut module,
            name,
            Instruction::CmpG {
                eq: true,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
                protocol_id,
            },
        );
    }
    // Each candidate projects one operand's field. Their truth tables differ
    // from each other and from structural comparison.
    for &(name, obj) in methods {
        function(
            &mut module,
            name,
            Instruction::GetF {
                dst: Reg(2),
                obj,
                field_idx: 0,
            },
        );
    }
    module
}

fn check(vm: &mut Interpreter, entry: FunctionId, expected: fn(bool, bool) -> bool) {
    for (left, right) in [(true, false), (false, true), (false, false), (true, true)] {
        // Even equal values have distinct addresses.
        let args = [left, right].map(|bit| {
            let bytes = Value::from_bool(bit).bits().to_ne_bytes();
            let record = vm
                .state
                .heap
                .alloc_with_init(KEY, bytes.len(), |slot| {
                    slot.copy_from_slice(&bytes);
                })
                .unwrap();
            Value::from_ptr(record.as_ptr())
        });
        let result = vm.execute_function_with_args(entry, &args).unwrap();
        assert!(
            vm.state.last_generic_eq.is_none(),
            "a completed comparison must not keep either input alive at the next host entry"
        );
        assert_eq!(
            result.try_as_bool(),
            Some(expected(left, right)),
            "{entry:?} with ({left}, {right})"
        );
    }
}

#[test]
fn first_exact_name_wins_and_a_qualified_suffix_alone_is_a_miss() {
    let mut vm = Interpreter::new(
        image(
            "catalog.Key",
            &[
                ("other.catalog.Key.eq", Reg(1)),
                ("catalog.Key.eq", Reg(0)),
                ("catalog.Key.eq", Reg(1)),
            ],
        )
        .into(),
    );
    check(&mut vm, ENCODED, |a, _| a);
    check(&mut vm, RUNTIME, |a, b| a == b);
}

#[test]
fn an_encoded_miss_does_not_retry_the_runtime_method() {
    let mut vm = Interpreter::new(
        image(
            "Alias",
            &[
                ("pkg.Alias.eq", Reg(1)),
                ("Key.eq", Reg(0)),
                ("Key.eq", Reg(1)),
            ],
        )
        .into(),
    );
    check(&mut vm, RUNTIME, |a, _| a);
    check(&mut vm, ENCODED, |a, b| a == b);
}

#[test]
fn renaming_descriptors_invalidates_misses_and_changes_first_match() {
    let original = Arc::new(image(
        "Key",
        &[("other.eq", Reg(0)), ("pkg.Key.eq", Reg(1))],
    ));
    let mut vm = Interpreter::new(Arc::clone(&original));
    check(&mut vm, ENCODED, |a, b| a == b);
    let module = Arc::make_mut(&mut vm.state.module);
    let exact = module.intern_string("Key.eq");
    module.functions[3].name = exact;
    check(&mut vm, ENCODED, |_, b| b);
    check(&mut vm, RUNTIME, |_, b| b);
    // The cached second method still has the right name, but loses priority.
    Arc::make_mut(&mut vm.state.module).functions[2].name = exact;
    check(&mut vm, RUNTIME, |a, _| a);
    check(&mut vm, ENCODED, |a, _| a);
    vm.state.module = original;
    check(&mut vm, ENCODED, |a, b| a == b);
    check(&mut vm, RUNTIME, |a, b| a == b);
}
