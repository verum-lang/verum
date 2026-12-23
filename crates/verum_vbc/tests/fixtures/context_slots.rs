#[path = "../support/checked_stdlib.rs"]
mod checked_stdlib;
#[path = "../support/selected_stdlib.rs"]
mod selected_stdlib;

pub fn returned_wrapper() -> verum_vbc::VbcModule {
    let source = r#"
        type Reading is (Int);
        implement Reading { fn raw(&self) -> Int { self.0 } }
        context protocol Sensor { fn sample() -> Reading; }
        type Source is ();
        implement Sensor for Source { fn sample() -> Reading { Reading(24) } }
        fn measure() -> Int using [Sensor] {
            let value = Sensor.sample();
            value.raw() + value.raw() + Sensor.sample().raw() + 1
        }
        fn main() -> Int {
            provide Sensor = Source;
            measure()
        }
    "#;
    let ast = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    module.resolve_protocol_dispatch();
    module
}

#[test]
fn context_limits_match_the_declared_abi() {
    use verum_vbc::module::{CTX_FRAME_LIMIT, CTX_SLOT_COUNT};
    let unit = selected_stdlib::source_unit(
        "sys/common.vr",
        "MAX_CONTEXT_SLOTS CONTEXT_SLOT_COUNT CONTEXT_STACK_DEPTH",
        0,
    );
    for (name, expected) in [
        ("MAX_CONTEXT_SLOTS", i64::from(CTX_SLOT_COUNT)),
        ("CONTEXT_SLOT_COUNT", i64::from(CTX_SLOT_COUNT)),
        ("CONTEXT_STACK_DEPTH", CTX_FRAME_LIMIT as i64),
    ] {
        let value = unit.items.iter().find_map(|item| match &item.kind {
            verum_ast::ItemKind::Const(decl) if decl.name.as_str() == name =>
                verum_vbc::codegen::VbcCodegen::extract_const_literal_value(&decl.value),
            _ => None,
        });
        assert_eq!(value, Some(expected), "{name}");
    }
}

pub fn module() -> verum_vbc::VbcModule {
    compile(include_str!("context_slots.vr"), &[])
}

#[allow(dead_code)]
pub fn replaced_provider() -> verum_vbc::VbcModule {
    let test = include_str!("context_slots.vr").replace(
        "Maybe.Some(provider) => ctx_set(typed, provider),",
        "Maybe.Some(_) => {
            let mut other = Reading { value: 43 };
            ctx_set(typed, unsafe { &mut other.value as &unsafe Byte });
            return observe();
        },",
    );
    assert_ne!(test, include_str!("context_slots.vr"));
    compile(&test, &[])
}

pub fn forked_module() -> verum_vbc::VbcModule {
    compile(include_str!("context_forked.vr"), &[("async/executor.vr", "with_forked_env")])
}

fn compile(program: &str, providers: &[(&str, &str)]) -> verum_vbc::VbcModule {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};

    let selection = [
        ("mod.vr", ""),
        ("base/mod.vr", "Result Maybe"),
        ("base/maybe.vr", "Maybe Maybe<T>.is_some"),
        ("base/result.vr", "Result"),
        (
            "sys/common.vr",
            "SysContextError MAX_CONTEXT_SLOTS CONTEXT_SLOT_COUNT CONTEXT_STACK_DEPTH ctx_get ctx_set ctx_clear ctx_has ctx_push_frame ctx_pop_frame __ctx_slot_get_pointer __ctx_slot_set_pointer __ctx_slot_clear_raw __ctx_frame_push_raw __ctx_frame_pop_raw",
        ),
    ];
    let mut units: verum_common::List<_> = providers
        .iter()
        .chain(&selection)
        .enumerate()
        .map(|(index, &(path, names))| match path {
            // Only the Result carrier and its variants are part of the facade.
            "base/result.vr" => selected_stdlib::nominal_declaration(path, names, index),
            _ => selected_stdlib::source_unit(path, names, index),
        })
        .collect();
    // The structural pass below only checks the appended context client.
    // Check pure suppliers such as Maybe.is_some in their declaring units
    // before assembling either the lexical or the forked context image.
    checked_stdlib::check_pure_declarations(&mut units);
    let first = units.last().unwrap().items.len();
    for (index, source) in [include_str!("context_slot_io.vr"), program].into_iter().enumerate() {
        let file = FileId::new((units.len() + index + 1) as u32);
        let test = FastParser::new().parse_module_str(source, file).unwrap();
        units.last_mut().unwrap().items.extend(test.items);
    }
    let structural = units.last().unwrap().items.iter().any(|item| {
        matches!(item.kind, verum_ast::ItemKind::Context(_))
    });
    if structural {
        // Give the checker the selected facade declarations, without
        // importing the complete prelude of unrelated core modules.
        use verum_ast::ItemKind;
        let mut declarations = units.last().unwrap().clone();
        declarations.items.clear();
        for source in &units {
            declarations.items.extend(source.items.iter().filter(|item| {
                matches!(item.kind, ItemKind::Type(_) | ItemKind::Const(_) | ItemKind::Function(_)
                    | ItemKind::Context(_) | ItemKind::Impl(_))
            }).cloned());
        }
        let mut checker = verum_types::infer::TypeChecker::new();
        checker.set_current_module_path("core.sys.common");
        checker.register_primitives();
        let errors = checker.prepare_module_declarations(&declarations);
        assert!(errors.is_empty(), "{errors:?}");
        let unit = units.last_mut().unwrap();
        for item in unit.items.iter().skip(first) {
            checker.check_item(item).unwrap();
        }
        checker.commit_resolved_call_targets(unit);
    }
    let sources: verum_common::List<_> = units.iter().collect();
    let mut generator = VbcCodegen::new();
    generator.initialize();
    generator.collect_unit_declarations(&sources).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_unit_items(&sources, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = generator.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}

/// The named handler instructions predate the numeric slot operations.
pub fn legacy_module() -> verum_vbc::VbcModule {
    use verum_vbc::instruction::{Instruction, Reg};
    use verum_vbc::module::FunctionDescriptor;
    use verum_vbc::types::{TypeId, TypeRef};

    let mut module = verum_vbc::VbcModule::new("legacy_context".into());
    let other = module.intern_string("Unrelated").0;
    let key = module.intern_string("Counter").0;
    let mut function = FunctionDescriptor::new(module.intern_string("main"));
    function.return_type = TypeRef::Concrete(TypeId::INT);
    function.register_count = 2;
    let body = vec![
        Instruction::LoadI {
            dst: Reg(0),
            value: 73,
        },
        Instruction::PushContext {
            name: key,
            handler: Reg(0),
        },
        Instruction::LoadI {
            dst: Reg(0),
            value: 9,
        },
        Instruction::PushContext {
            name: other,
            handler: Reg(0),
        },
        Instruction::PushContext {
            name: key,
            handler: Reg(0),
        },
        Instruction::PopContext { name: other },
        Instruction::PopContext { name: key },
        Instruction::CtxGet {
            dst: Reg(1),
            ctx_type: key,
        },
        Instruction::PopContext { name: key },
        Instruction::Ret { value: Reg(1) },
    ];
    verum_vbc::bytecode::encode_instructions(&body, &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32;
    function.instructions = Some(body);
    module.add_function(function);
    module.header.function_table_count = 1;
    module
}

/// The register order and operation numbers are from the VBC 2.71 wire format.
pub fn numeric_module() -> verum_vbc::VbcModule {
    use verum_vbc::instruction::{Instruction, Reg};
    let mut module = legacy_module();
    module.header.version_minor = 71;
    let body = vec![
        Instruction::LoadI { dst: Reg(0), value: 18 },
        Instruction::LoadI { dst: Reg(1), value: 73 },
        Instruction::SysExtended { sub_op: 0x37, operands: vec![2, 0, 1] },
        Instruction::SysExtended { sub_op: 0x36, operands: vec![2, 0] },
        Instruction::Ret { value: Reg(2) },
    ];
    module.bytecode.clear();
    verum_vbc::bytecode::encode_instructions(&body, &mut module.bytecode);
    module.functions[0].register_count = 3;
    module.functions[0].instructions = Some(body);
    module.functions[0].bytecode_length = module.bytecode.len() as u32;
    module
}
