//! T1807: generic ownership decisions use declarations, never object carriers.
#![cfg(feature = "codegen")]
#[path = "fixtures/declared_list.rs"]
mod declared_list;

use std::sync::Arc;
use verum_common::ResourceDiscipline as D;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::{decode_instructions, encode_instruction},
    bytecode_remap::{IdRemap, rewrite_instruction_ids},
    codegen::VbcCodegen,
    instruction::Reg,
    interpreter::Interpreter,
    types::{TypeId, TypeParamId, TypeRef},
};

// There is deliberately no public source property for this compiler query.
// Retain the source producer's actual generic-call declarations and witnesses,
// replacing only the single query in the branch-free generic function.
fn compile(source: &str) -> VbcModule {
    let mut module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let original = std::mem::take(&mut module.bytecode);
    for function in &mut module.functions {
        let mut body = decode_instructions(
            &original[function.bytecode_offset as usize
                ..(function.bytecode_offset + function.bytecode_length) as usize],
        )
        .unwrap();
        for instruction in &mut body {
            if let Instruction::TypeLayout { dst, type_ref, .. } = instruction {
                *instruction = Instruction::TypeResource {
                    dst: *dst,
                    type_ref: type_ref.clone(),
                };
            }
        }
        function.bytecode_offset = module.bytecode.len() as u32;
        for instruction in &body {
            encode_instruction(instruction, &mut module.bytecode);
        }
        function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
        function.instructions = Some(body);
        function.value_uses = None;
        function.is_generic = !function.type_params.is_empty();
    }
    verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap()
}
fn execute(module: VbcModule, name: &str) -> i64 {
    let id = module.find_function_by_name(name).unwrap();
    Interpreter::new(Arc::new(module))
        .execute_function(id)
        .unwrap()
        .as_i64()
}
fn probe(ty: &str) -> VbcModule {
    compile(&format!(
        r#"
type affine Socket is {{ fd: Int }};
type linear Ticket is {{ id: Int }};
type Holder<T> is {{ value: T }};
fn discipline<T>() -> Int {{ T.size }}
fn outer<U>() -> Int {{ discipline<U>() }}
fn probe() -> Int {{ outer<{ty}>() }}
"#
    ))
}

#[test]
fn generic_query_retains_exact_owned_and_borrowed_components() {
    for (ty, expected) in [
        ("Int", D::Unrestricted),
        ("Socket", D::Affine),
        ("Ticket", D::Linear),
        ("Holder<Socket>", D::Affine),
        ("Holder<Int>", D::Unrestricted),
        ("[Socket; 2]", D::Affine),
        ("&Socket", D::Unrestricted),
        ("&checked Socket", D::Unrestricted),
        ("&unsafe Socket", D::Unrestricted),
    ] {
        assert_eq!(execute(probe(ty), "probe"), expected as u8 as i64, "{ty}");
    }
}

#[test]
fn runtime_extent_arrays_follow_their_declared_element() {
    let source = r#"
        type affine Socket is { fd: Int };
        type linear Ticket is { id: Int };
        fn numbers(input: [Int; _]) {}
        fn sockets(input: [Socket; _]) {}
        fn tickets(input: [Ticket; _]) {}
        fn borrowed(input: [&Socket; _]) {}
        fn paired(input: [(Int, Socket); _]) {}
    "#;
    let image = VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&image).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    for module in [&image, &restored] {
        for (name, expected) in [
            ("numbers", D::Unrestricted),
            ("sockets", D::Affine),
            ("tickets", D::Linear),
            ("borrowed", D::Unrestricted),
            ("paired", D::Affine),
        ] {
            let function = module.get_function(module.find_function_by_name(name).unwrap()).unwrap();
            let declaration = &function.params[0].type_ref;
            assert_eq!(module.resource_discipline(declaration), expected, "{name}: {declaration:?}");
        }
    }
}

#[test]
fn generic_array_handoff_copies_unrestricted_storage_and_moves_exclusive_elements_once() {
    let source = r#"
        module array_handoff;
        mount core.base.protocols.Drop;
        static mut TALLY: Int = 0;
        type affine Ticket is { weight: Int };
        implement Drop for Ticket {
            fn drop(&mut self) { unsafe { TALLY += self.weight; } }
        }
        fn measure<T>(items: [T; _]) -> Int { items.len() }
        fn forward<T>(items: [T; _]) -> Int { measure(items) }
        fn probe() -> Int {
            if forward<Int>([2, 5]) != 2 { return -1; }
            if forward<Ticket>([Ticket { weight: 1 }, Ticket { weight: 2 },
                                Ticket { weight: 4 }]) != 3 { return -2; }
            unsafe { TALLY }
        }
    "#;
    let image = declared_list::compile_consumer(source);
    for module in declared_list::source_and_wire(image) {
        let entry = module.find_function_by_name("array_handoff.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(7));
    }
}

#[test]
fn array_queries_require_an_element_declaration() {
    let image = probe("Socket");
    let unresolved = TypeRef::Generic(TypeParamId(7));
    for array in [
        TypeRef::Concrete(TypeId::ARRAY),
        TypeRef::Instantiated { base: TypeId::ARRAY, args: vec![].into() },
        TypeRef::Instantiated { base: TypeId::ARRAY, args: vec![unresolved].into() },
        TypeRef::Instantiated {
            base: TypeId::ARRAY,
            args: vec![TypeRef::Concrete(TypeId::I64), TypeRef::Concrete(TypeId::I64)].into(),
        },
    ] {
        assert_eq!(image.resource_discipline(&array), D::Unknown, "{array:?}");
    }
}

#[test]
fn unresolved_generic_frame_returns_unknown_not_copy_permission() {
    assert_eq!(
        execute(probe("Socket"), "discipline"),
        D::Unknown as u8 as i64
    );
}

#[test]
fn specialization_resolves_the_same_nested_resource_witness() {
    use verum_vbc::mono::{InstantiationGraph, discover_call_instantiations, monomorphize_minimal};
    for (ty, expected) in [
        ("Holder<Socket>", D::Affine),
        ("Holder<Int>", D::Unrestricted),
    ] {
        let mut module = probe(ty);
        let mut graph = InstantiationGraph::new();
        for function in &mut module.functions {
            function.is_generic = !function.type_params.is_empty();
        }
        for function in &module.functions {
            let instructions = decode_instructions(
                &module.bytecode[function.bytecode_offset as usize
                    ..(function.bytecode_offset + function.bytecode_length) as usize],
            )
            .unwrap();
            discover_call_instantiations(&module, &instructions, function.func_id_base, &mut graph)
                .unwrap();
        }
        let module = monomorphize_minimal(module, &graph).unwrap().module;
        assert_eq!(execute(module, "probe"), expected as u8 as i64);
    }
}

#[test]
fn wire_query_preserves_nested_types_wide_registers_and_next_instruction() {
    let query = Instruction::TypeResource {
        dst: Reg(301),
        type_ref: TypeRef::Tuple(vec![
            TypeRef::Instantiated {
                base: TypeId(7001),
                args: vec![TypeRef::Generic(TypeParamId(0x8000))],
            },
            TypeRef::Concrete(TypeId::INT),
        ]),
    };
    let mut bytes = Vec::new();
    encode_instruction(&query, &mut bytes);
    for end in 1..bytes.len() {
        assert!(
            decode_instructions(&bytes[..end]).is_err(),
            "truncated at {end}"
        );
    }
    let ret = Instruction::Ret { value: Reg(301) };
    encode_instruction(&ret, &mut bytes);
    assert_eq!(decode_instructions(&bytes).unwrap(), [query, ret]);
}

#[test]
fn import_remaps_nested_nominal_ids_without_changing_generic_slots() {
    struct Remap;
    impl IdRemap for Remap {
        fn map_type_id(&self, id: TypeId) -> TypeId {
            TypeId(id.0 + 100)
        }
    }
    let mut query = Instruction::TypeResource {
        dst: Reg(0),
        type_ref: TypeRef::Instantiated {
            base: TypeId(7001),
            args: vec![
                TypeRef::Generic(TypeParamId(12)),
                TypeRef::Concrete(TypeId(7002)),
            ],
        },
    };
    rewrite_instruction_ids(&mut query, &Remap);
    assert_eq!(
        query,
        Instruction::TypeResource {
            dst: Reg(0),
            type_ref: TypeRef::Instantiated {
                base: TypeId(7101),
                args: vec![
                    TypeRef::Generic(TypeParamId(12)),
                    TypeRef::Concrete(TypeId(7102))
                ],
            }
        }
    );
}

#[test]
fn query_validates_destination_register_at_load_time() {
    let mut module = probe("Int");
    verum_vbc::validate::validate_module(&module).expect("valid source query module");
    let function = module
        .functions
        .iter_mut()
        .find(|f| module.strings.get(f.name) == Some("discipline"))
        .unwrap();
    // A real query destination is outside this deliberately invalid frame.
    function.register_count = 0;
    assert!(verum_vbc::validate::validate_module(&module).is_err());
}
