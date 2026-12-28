use super::*;
use verum_vbc::module::{FunctionDescriptor, FunctionId};
use verum_vbc::types::{TypeDescriptor, TypeId};

fn owner(name: &str) -> (String, VbcModule) {
    let mut module = VbcModule::new(name.to_owned());
    for method in ["drop", "clone"] {
        let id = FunctionId(module.functions.len() as u32);
        let function = FunctionDescriptor {
            id,
            name: module.strings.intern(&format!("Token.{method}")),
            origin_module: Some(module.strings.intern(&format!("{name}.memory"))),
            instructions: Some(vec![Instruction::RetV]),
            ..Default::default()
        };
        module.functions.push(function);
    }
    (name.to_owned(), module)
}
fn consumer(target: &str) -> (String, VbcModule) {
    let mut module = VbcModule::new("consumer".to_owned());
    let first = verum_vbc::module::XMOD_CALL_ID_BAND_BASE;
    for (offset, method) in ["drop", "clone"].iter().enumerate() {
        let name = module.strings.intern(&format!("{target}.Token.{method}"));
        module
            .external_function_names
            .push((FunctionId(first + offset as u32), name));
    }
    module.types.push(TypeDescriptor {
        id: TypeId(19),
        name: module.strings.intern("Token"),
        drop_fn: Some(first),
        clone_fn: Some(first + 1),
        ..Default::default()
    });
    ("consumer".to_owned(), module)
}
#[test]
fn method_keys_borrow_the_complete_receiver_and_member_segments() {
    let mut module = VbcModule::new("primary".into());
    for spelling in [
        "outer.inner.Δείγμα.走る",
        "Other.走る",
        "outer.inner.Δείγμα.走",
        "outer.inner.前Δείγμα.走る",
        "走る",
    ] {
        let mut function = FunctionDescriptor::new(module.strings.intern(spelling));
        function.id = FunctionId(module.functions.len() as u32);
        function.instructions = Some(vec![Instruction::RetV]);
        module.functions.push(function);
    }
    let decoded = [("primary".to_owned(), module)];
    for (wanted, expected) in [
        ("Δείγμα.走る", HashSet::from([0])),
        ("Other.走る", HashSet::from([1])),
        ("走る", HashSet::from([0, 1, 3])),
        ("Δείγμα.走", HashSet::from([2])),
        ("είγμα.走る", HashSet::new()),
    ] {
        let kept = compute_merge_keep_sets(
            &decoded,
            &HashMap::new(),
            &HashSet::new(),
            &HashSet::from([wanted.to_owned()]),
            &mut RequiredArchiveOwners::default(),
            decoded.len(),
            false,
        );
        assert_eq!(kept["primary"], expected, "{wanted}");
    }
}

#[test]
fn named_external_glue_is_kept_by_exact_declaring_file_identity() {
    for reversed in [false, true] {
        let mut decoded = vec![owner("alpha"), owner("beta"), consumer("alpha.memory")];
        if reversed {
            decoded.reverse();
        }
        let mut required = RequiredArchiveOwners::default();
        let keep = compute_merge_keep_sets(
            &decoded,
            &HashMap::new(),
            &HashSet::new(),
            &HashSet::from(["Token".to_owned()]),
            &mut required,
            decoded.len(),
            false,
        );
        assert!(required.calls.is_empty());
        assert_eq!(keep["alpha"], HashSet::from([0, 1]));
        assert!(
            keep["beta"].is_empty(),
            "same-leaf sibling must not satisfy alpha's glue"
        );
    }
}
#[test]
fn missing_qualified_glue_does_not_borrow_an_ancestor_or_sibling() {
    let decoded = vec![
        owner("alpha"),
        owner("beta"),
        consumer("alpha.child.memory"),
    ];
    let mut required = RequiredArchiveOwners::default();
    let keep = compute_merge_keep_sets(
        &decoded,
        &HashMap::new(),
        &HashSet::new(),
        &HashSet::from(["Token".to_owned()]),
        &mut required,
        decoded.len(),
        false,
    );
    assert!(keep["alpha"].is_empty());
    assert!(keep["beta"].is_empty());
    assert_eq!(required.calls.len(), 2);
    for method in ["drop", "clone"] {
        let expected = Text::from(format!("alpha.child.memory.Token.{method}"));
        assert!(required.calls.contains(&expected), "missing request for {expected}");
    }
}

#[test]
fn unused_auxiliary_type_does_not_root_its_external_glue() {
    for target in ["alpha.memory", "missing.memory"] {
        let decoded = [owner("alpha"), consumer(target)];
        let mut required = RequiredArchiveOwners::default();
        let keep = compute_merge_keep_sets(
            &decoded,
            &HashMap::new(),
            &HashSet::new(),
            &HashSet::new(),
            &mut required,
            0,
            false,
        );
        assert!(keep["alpha"].is_empty());
        assert!(required.calls.is_empty());
    }
}

#[test]
fn an_open_method_keeps_only_the_requested_protocol_members_in_auxiliary_groups() {
    use verum_vbc::codegen::VbcCodegen;
    use verum_vbc::instruction::{Reg, RegRange};
    use verum_vbc::types::{TypeParamId, TypeRef};

    fn providers(name: &str) -> (String, VbcModule) {
        let source = r#"
            module sample;
            type Step is protocol { fn advance(&mut self) -> Int; };
            type Cursor<T> is { value: T };
            implement Step for Cursor<Int> { fn advance(&mut self) -> Int { 11 } }
            implement Step for Cursor<UInt64> { fn advance(&mut self) -> Int { 73 } }
        "#
        .replace("module sample;", &format!("module {name};"));
        let ast = verum_fast_parser::Parser::new(&source)
            .parse_module()
            .unwrap();
        let module = VbcCodegen::new().compile_module(&ast).unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        (
            name.into(),
            verum_vbc::deserialize::deserialize_module(&bytes).unwrap(),
        )
    }

    for (selector, generic, live) in [
        ("dyn:sample.Step.advance", true, true),
        ("dyn:Step.advance", true, true),
        ("dyn:sample.Step.advance", false, true),
        ("dyn:sample.Step.advance", true, false),
    ] {
        let mut caller = VbcModule::new("client".into());
        let method_id = caller.strings.intern(selector).0;
        let type_ref = if generic {
            TypeRef::Generic(TypeParamId(0))
        } else {
            TypeRef::Concrete(TypeId::INT)
        };
        caller.functions.push(FunctionDescriptor {
            id: FunctionId(0),
            name: caller.strings.intern("client.walk"),
            instructions: Some(vec![
                Instruction::BindMethodReceiver { type_ref },
                Instruction::CallM {
                    dst: Reg::new(1),
                    receiver: Reg::new(0),
                    method_id,
                    args: RegRange::new(Reg::new(1), 0),
                },
                Instruction::RetV,
            ]),
            ..Default::default()
        });
        let mut roots = HashMap::new();
        if live {
            roots.insert("client".into(), HashSet::from([0]));
        }
        let decoded = vec![
            ("client".into(), caller),
            providers("sample"),
            providers("other"),
        ];
        let keep = compute_merge_keep_sets(
            &decoded,
            &roots,
            &HashSet::new(),
            &HashSet::new(),
            &mut Default::default(),
            1,
            false,
        );
        assert!(
            keep["other"].is_empty(),
            "same protocol leaf in another module"
        );
        if live && generic && selector == "dyn:sample.Step.advance" {
            let ids: HashSet<_> = decoded[1]
                .1
                .types
                .iter()
                .flat_map(|ty| &ty.protocols)
                .flat_map(|row| row.methods.iter().copied())
                .collect();
            assert_eq!(ids.len(), 2);
            assert_eq!(keep["sample"], ids);
        } else {
            assert!(
                keep["sample"].is_empty(),
                "{selector} generic={generic} live={live}"
            );
        }
    }
}

#[test]
fn an_erased_parameter_keeps_only_the_declared_auxiliary_slot_including_defaults() {
    use verum_vbc::codegen::VbcCodegen;
    use verum_vbc::instruction::{Reg, RegRange};

    let providers = |name: &str| {
        let source = format!("module {name};") + r#"
            type Step is protocol {
                fn advance(&mut self, n: Int) -> Int { n + 4 }
                fn remaining(&self) -> Int;
            };
            type Cursor is { value: Int };
            implement Step for Cursor { fn remaining(&self) -> Int { self.value } }
            type Counter is { value: Int };
            implement Step for Counter {
                fn advance(&mut self, n: Int) -> Int { n + 7 }
                fn remaining(&self) -> Int { self.value }
            }
        "#;
        let ast = verum_fast_parser::Parser::new(&source).parse_module().unwrap();
        let module = VbcCodegen::new().compile_module(&ast).unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        (name.to_owned(), verum_vbc::deserialize::deserialize_module(&bytes).unwrap())
    };
    let mut caller = VbcModule::new("client".into());
    let method_id = caller.strings.intern("dyn:sample.Step.advance").0;
    caller.functions.push(FunctionDescriptor {
        id: FunctionId(0),
        name: caller.strings.intern("client.walk"),
        instructions: Some(vec![
            Instruction::CallM {
                dst: Reg(2), receiver: Reg(0), method_id, args: RegRange::new(Reg(1), 1),
            },
            Instruction::RetV,
        ]),
        ..Default::default()
    });
    let decoded = [("client".into(), caller), providers("sample"), providers("other")];
    let keep = compute_merge_keep_sets(
        &decoded, &HashMap::from([("client".into(), HashSet::from([0]))]),
        &HashSet::new(), &HashSet::new(), &mut Default::default(), 1, false,
    );
    let sample = &decoded[1].1;
    let expected: HashSet<_> = sample.functions.iter().filter(|body| {
        body.source_signature.as_ref().is_some_and(|sig| sig.name.as_str() == "advance")
    }).map(|body| body.id.0).collect();
    assert_eq!(expected.len(), 2);
    assert_eq!(keep["sample"], expected);
    assert!(keep["other"].is_empty());
}

#[test]
fn inline_allocation_keeps_all_exact_result_declarations_without_a_call_id() {
    use verum_vbc::instruction::CbgrSubOpcode as C;
    for (opcode, marker) in [
        (C::Alloc, "cbgr_alloc"),
        (C::AllocZeroed, "cbgr_alloc_zeroed"),
        (C::ReallocInternal, "cbgr_realloc"),
    ] {
        let mut caller = VbcModule::new("caller".to_owned());
        caller.functions.push(FunctionDescriptor {
            id: FunctionId(0),
            name: caller.strings.intern("client"),
            instructions: Some(vec![
                Instruction::CbgrExtended {
                    sub_op: opcode.to_byte(),
                    operands: if opcode == C::ReallocInternal {
                        vec![0, 1, 2, 3, 4]
                    } else {
                        vec![0, 1, 2]
                    },
                },
                Instruction::RetV,
            ]),
            ..Default::default()
        });
        let mut provider = VbcModule::new("provider".to_owned());
        for (name, intrinsic) in [
            ("first", Some(marker)),
            ("second", Some(marker)),
            (marker, None),
            ("other", Some("cbgr_allocate")),
        ] {
            let id = FunctionId(provider.functions.len() as u32);
            provider.functions.push(FunctionDescriptor {
                id,
                name: provider.strings.intern(name),
                intrinsic_name: intrinsic.map(|s| provider.strings.intern(s)),
                instructions: Some(vec![Instruction::RetV]),
                ..Default::default()
            });
        }
        let decoded = [("caller".to_owned(), caller), ("provider".to_owned(), provider)];
        let registered = HashMap::from([("caller".to_owned(), HashSet::from([0]))]);
        let mut owners = RequiredArchiveOwners::default();
        // The provider has not been decoded yet. A demand for a new wave
        // must exist even if the local declaration index is still empty.
        compute_merge_keep_sets(
            &decoded[..1],
            &registered,
            &HashSet::new(),
            &HashSet::new(),
            &mut owners,
            1,
            false,
        );
        assert!(owners.calls.contains(&Text::from(format!("core.mem.allocator.{marker}"))));
        let kept = compute_merge_keep_sets(
            &decoded,
            &registered,
            &HashSet::new(),
            &HashSet::new(),
            &mut owners,
            1,
            false,
        );
        assert_eq!(kept["provider"], HashSet::from([0, 1]));
        // An unreachable instruction must not retain a declaration.
        let mut owners = RequiredArchiveOwners::default();
        let kept = compute_merge_keep_sets(
            &decoded,
            &HashMap::new(),
            &HashSet::new(),
            &HashSet::new(),
            &mut owners,
            1,
            false,
        );
        assert!(owners.calls.is_empty());
        assert!(kept["provider"].is_empty());
    }
}
