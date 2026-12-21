//! Runtime type identity in source bytecode, a reloaded module and a linked image.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context};
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction as I, Reg, TypeId, Value, VbcModule, bytecode::encode_instructions_with_fixup,
    codegen::VbcCodegen, deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(source: &str) -> VbcModule {
    let source = Parser::new(source).parse_module().expect("source grammar");
    VbcCodegen::new()
        .compile_module(&source)
        .expect("type-test bytecode")
}

fn reload(module: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(module).unwrap()).unwrap()
}

fn run_all(module: VbcModule) {
    run_all_entry(module, "main");
}

fn run_all_entry(module: VbcModule, entry: &str) {
    let wire = reload(&module);
    for image in [module, wire.clone()] {
        let main = image.find_function_by_name(entry).unwrap();
        let value = Interpreter::try_new_validated(image.into())
            .unwrap()
            .execute_function(main)
            .unwrap();
        assert_eq!(value.try_as_i64(), Some(73));
    }
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
    #[cfg(not(target_os = "macos"))]
    {
        let wire = source_image::specialize(wire);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("runtime_type").with_debug_info(false),
        );
        lowering.lower_module(&wire).unwrap();
        lowering.module().verify().unwrap();
    }
}

#[test]
fn scalar_and_nominal_values_match_their_actual_type() {
    run_all(compile(
        r#"
        type Quota is { limit: Int };
        type Audit is { limit: Int };
        fn main() -> Int {
            let number = match 1 { v is Bool => 0, v is Int => 1, _ => 0 };
            let unit = match () { v is () => 1, _ => 0 };
            let flag = match true { v is Int => 0, v is Bool => 2, _ => 0 };
            let fraction = match 1.5 { v is Float => 4, _ => 0 };
            let short = match "hi" { v is Text => 8, _ => 0 };
            let long = match "longer than seven bytes" { v is Text => 16, _ => 0 };
            let record = Quota { limit: 900 };
            let nominal = match record { v is Audit => 0, v is Quota => 42, _ => 0 };
            unit * number + flag + fraction + short + long + nominal
        }
    "#,
    ));
}

#[test]
fn a_control_flow_join_tests_the_executed_producer_even_when_the_operand_is_overwritten() {
    let mut image = compile(
        r#"
        fn selected(first: Bool) -> Int { 0 }
        fn main() -> Int {
            if selected(true) != 17 { return 1; }
            if selected(false) != 56 { return 2; }
            73
        }
    "#,
    );
    let select = image.find_function_by_name("selected").unwrap();
    let body = [
        I::JmpNot {
            cond: Reg(0),
            offset: 3,
        },
        I::LoadI {
            dst: Reg(1),
            value: 1,
        },
        I::Jmp { offset: 2 },
        I::LoadTrue { dst: Reg(1) },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::IsType {
            dst: Reg(2),
            value: Reg(2),
            type_id: TypeId::INT.0,
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 3,
        },
        I::LoadI {
            dst: Reg(3),
            value: 17,
        },
        I::Ret { value: Reg(3) },
        I::LoadI {
            dst: Reg(3),
            value: 56,
        },
        I::Ret { value: Reg(3) },
    ];
    let function = image.get_function_mut(select).unwrap();
    function.register_count = 4;
    function.instructions = Some(body.into());
    image.bytecode.clear();
    for function in &mut image.functions {
        function.bytecode_offset = image.bytecode.len() as u32;
        function.bytecode_length = encode_instructions_with_fixup(
            function.instructions.as_ref().unwrap(),
            &mut image.bytecode,
        ) as u32;
    }
    run_all(image);
}

#[test]
fn the_vm_checks_boxed_nan_and_does_not_read_an_unowned_address_as_a_record_header() {
    let image = compile(
        r#"
        type Quota is { limit: Int };
        fn test(value: Float) -> Int {
            match value { v is Quota => 1, v is Float => 2, v is Unit => 4, _ => 3 }
        }
    "#,
    );
    for module in [image.clone(), reload(&image)] {
        let entry = module.find_function_by_name("test").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        #[repr(C, align(8))]
        struct Foreign([u32; 8]);
        let mut bytes = Foreign([0; 8]);
        bytes.0[0] = TypeId::FLOAT.0;
        let foreign = Value::from_ptr(bytes.0.as_mut_ptr());
        for (value, expected) in [
            (Value::from_f64(f64::NAN), 2),
            (foreign, 3),
            (Value::unit(), 4),
            (Value::nil(), 3),
        ] {
            assert_eq!(
                vm.execute_function_with_args(entry, &[value])
                    .unwrap()
                    .try_as_i64(),
                Some(expected)
            );
        }
    }
}

#[test]
fn an_erased_parameter_without_an_identity_cannot_authorize_a_native_type_test() {
    let module = compile(
        r#"
        type Service is protocol {};
        type Quota is { limit: Int };
        fn test(value: &dyn Service) -> Int {
            match value { v is Quota => 1, _ => 0 }
        }
    "#,
    );
    let wire = source_image::specialize(reload(&module));
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("erased_type_test").with_debug_info(false),
    );
    let error = lowering
        .lower_module(&wire)
        .expect_err("missing runtime witness");
    let reason = error.to_string();
    for part in ["test at VBC instruction ", "(IsType)", "requires runtime identity", "Quota"] {
        assert!(reason.contains(part), "{reason}");
    }
}

#[test]
fn an_unproven_drop_names_the_exact_body_site_and_source_type() {
    use verum_vbc::TypeRef;
    let mut image = compile("fn inspect(items: [Int]) -> Int { 42 }");
    let id = image.find_function_by_name("inspect").unwrap();
    let mut body = image.get_function(id).unwrap().instructions.clone().unwrap();
    body.insert(0, I::DropTyped {
        src: Reg(0),
        type_ref: TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::INT))),
    });
    let descriptor = image.get_function_mut(id).unwrap();
    descriptor.instructions = Some(body);
    image.bytecode.clear();
    for f in &mut image.functions {
        f.bytecode_offset = image.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(
            f.instructions.as_ref().unwrap(),
            &mut image.bytecode,
        ) as u32;
    }
    for module in [reload(&image), image] {
        let module = source_image::specialize(module);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("drop_site").with_debug_info(false),
        );
        let reason = lowering.lower_module(&module).expect_err("missing owner").to_string();
        for part in ["inspect at VBC instruction 0 (DropTyped, r0)", "concrete owned declaration", "[Int]"] {
            assert!(reason.contains(part), "{reason}");
        }
        assert!(!reason.contains("TypeId("), "{reason}");
    }
}
fn variant_image() -> VbcModule {
    compile(
        r#"
        type Packet<T> is Empty | Full(T);
        type Record<T> is { number: T };
        fn probe(x: Packet<Record<Int>>) -> Int {
            match x {
                Packet.Full(Record { number }) => number,
                Packet.Empty => 0,
            }
        }
        fn main() -> Int {
            let item: Packet<Record<Int>> = Packet.Full(Record { number: 73 });
            probe(item)
        }
    "#,
    )
}

#[test]
fn nested_record_pattern_retains_the_variant_payload_identity() {
    run_all(variant_image());
}

#[test]
fn payload_identity_does_not_come_from_the_test_operand_or_a_stale_argument() {
    // Change the requested record without changing the producing declaration.
    let mut image = compile(
        r#"
        type Packet<T> is Empty | Full(T);
        type Record<T> is { number: T };
        type Audit is { number: Int };
        fn probe(x: Packet<Record<Int>>) -> Int {
            match x {
                Packet.Full(Record { number }) => 0,
                _ => 73,
            }
        }
        fn main() -> Int {
            let item: Packet<Record<Int>> = Packet.Full(Record { number: 12 });
            probe(item)
        }
    "#,
    );
    let audit = image
        .types
        .iter()
        .find(|ty| image.get_string(ty.name) == Some("Audit"))
        .unwrap()
        .id;
    let id = image.find_function_by_name("probe").unwrap();
    let body = image
        .get_function_mut(id)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    let pc = body
        .iter()
        .position(|op| matches!(op, I::IsType { .. }))
        .unwrap();
    let I::IsType { type_id, .. } = &mut body[pc] else {
        unreachable!()
    };
    *type_id = audit.0;
    image.bytecode.clear();
    for f in &mut image.functions {
        f.bytecode_offset = image.bytecode.len() as u32;
        f.bytecode_length =
            encode_instructions_with_fixup(f.instructions.as_ref().unwrap(), &mut image.bytecode)
                as u32;
    }
    run_all(image);

    for mutation in 0..4 {
        let mut image = variant_image();
        let id = image.find_function_by_name("probe").unwrap();
        let descriptor = image.get_function_mut(id).unwrap();
        match mutation {
            0 => descriptor.semantic_params = None,
            1 => {
                let body = descriptor.instructions.as_mut().unwrap();
                body.insert(0, I::LoadTrue { dst: Reg(0) });
            }
            2 => {
                let sum = image
                    .types
                    .iter_mut()
                    .find(|ty| {
                        ty.kind == verum_vbc::types::TypeKind::Sum
                            && ty
                                .variants
                                .iter()
                                .any(|v| v.tag == 1 && v.fields.len() == 1)
                    })
                    .unwrap();
                sum.variants.iter_mut().find(|v| v.tag == 1).unwrap().fields[0].declaration_type =
                    None;
            }
            _ => {
                let body = descriptor.instructions.as_mut().unwrap();
                body.insert(
                    0,
                    I::SetVariantData {
                        variant: Reg(0),
                        field: 0,
                        value: Reg(0),
                    },
                );
            }
        }
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("variant_identity").with_debug_info(false),
        );
        let error = lowering
            .lower_module(&image)
            .expect_err("missing payload evidence");
        let required = if mutation == 2 {
            "has no resolved ownership type for _0"
        } else {
            "requires runtime identity"
        };
        assert!(
            error.to_string().contains(required),
            "mutation {mutation}: {error}"
        );
    }
}

#[test]
fn competing_nominal_payloads_do_not_prove_a_shared_field_identity() {
    let image = compile(
        r#"
        type Debit is { amount: Int };
        type Credit is { amount: Int };
        type Entry is Paid(Debit) | Received(Credit);
        fn inspect(entry: Entry) -> Int {
            match entry {
                Entry.Paid(Debit { amount }) => amount,
                _ => 0,
            }
        }
    "#,
    );
    for module in [reload(&image), image] {
        let wire = source_image::specialize(module);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("mixed_payload").with_debug_info(false),
        );
        let error = lowering
            .lower_module(&wire)
            .expect_err("ambiguous field identity");
        let reason = error.to_string();
        assert!(
            reason.contains("requires runtime identity") && reason.contains("Debit"),
            "{reason}"
        );
    }
}

#[test]
fn t5633_declared_record_parameter_retains_nominal_identity_and_rejects_unverified_signatures() {
    let image = compile(
        r#"
        type PendingSlot<T> is { value: T, ready: Bool };
        fn extract(slot: PendingSlot<Int>) -> Int {
            match slot {
                PendingSlot { value, ready } => if ready { value } else { 0 },
            }
        }
        fn main() -> Int {
            let s = PendingSlot { value: 73, ready: true };
            extract(s)
        }
    "#,
    );
    run_all(image.clone());

    // Negative controls: stripping semantic_params, mutating closure_capture_count,
    // or overwriting the parameter register before IsType must fail cleanly (or
    // not fabricate an identity from the IsType operand).
    for mutation in 0..3 {
        let mut mutated = image.clone();
        let record_id = mutated
            .types
            .iter()
            .find(|ty| mutated.get_string(ty.name).is_some_and(|n| n.contains("PendingSlot")))
            .unwrap()
            .id;
        let id = mutated.find_function_by_name("extract").unwrap();
        let descriptor = mutated.get_function_mut(id).unwrap();
        let has_is_type = descriptor
            .instructions
            .as_ref()
            .is_some_and(|body| body.iter().any(|op| matches!(op, I::IsType { .. })));
        if !has_is_type {
            // Ensure an explicit IsType exists on parameter r0 for negative verification.
            let body = descriptor.instructions.as_mut().unwrap();
            body.insert(
                0,
                I::IsType {
                    dst: Reg(10),
                    value: Reg(0),
                    type_id: record_id.0,
                },
            );
            descriptor.register_count = descriptor.register_count.max(11);
        }
        match mutation {
            0 => descriptor.semantic_params = None,
            1 => descriptor.closure_capture_count = Some(1),
            _ => {
                descriptor.params[0].type_ref = verum_vbc::types::TypeRef::Concrete(
                    verum_vbc::TypeId::INT,
                );
            }
        }
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("param_record_neg").with_debug_info(false),
        );
        let error = lowering
            .lower_module(&mutated)
            .expect_err("unverified record parameter must not prove IsType identity");
        assert!(
            error.to_string().contains("requires runtime identity"),
            "mutation {mutation}: {error}"
        );
    }
}

#[test]
fn verified_dynamic_protocol_field_with_heap_record_implementors_lowers_and_runs_natively() {
    run_all(compile(
        r#"
        type Stored is protocol {};
        type LoanA is { value: Int };
        type LoanB is { value: Int };
        implement Stored for LoanA {}
        implement Stored for LoanB {}

        type Binding is { key: Int, stored: &dyn Stored };
        fn check_key(k: Int, expected: Int) -> Bool { k == expected }
        implement Binding {
            fn read_a(&self) -> Int {
                if !check_key(self.key, 1) { return 0; }
                match self.stored {
                    loan is &LoanA => loan.value,
                    _ => 0,
                }
            }
            fn read_b(&self) -> Int {
                match self.stored {
                    loan is &LoanB => loan.value,
                    _ => 0,
                }
            }
        }
        fn main() -> Int {
            let a = LoanA { value: 41 };
            let b = LoanB { value: 32 };
            let ba = Binding { key: 1, stored: &a as &dyn Stored };
            let bb = Binding { key: 2, stored: &b as &dyn Stored };
            let miss = Binding { key: 1, stored: &b as &dyn Stored };
            if miss.read_a() != 0 { return 1; }
            if ba.read_b() != 0 { return 2; }
            ba.read_a() + bb.read_b()
        }
    "#,
    ));
}

#[test]
fn dynamic_protocol_with_transparent_or_scalar_implementor_still_refuses_native_type_test() {
    let module = compile(
        r#"
        type Mixed is protocol {};
        type Quota is { limit: Int };
        type Transparent is (Int);
        implement Mixed for Quota {}
        implement Mixed for Transparent {}
        type Holder is { stored: &dyn Mixed };
        fn probe(holder: &Holder) -> Int {
            match holder.stored {
                v is &Quota => v.limit,
                _ => 0,
            }
        }
    "#,
    );
    let wire = source_image::specialize(reload(&module));
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("mixed_dyn_refusal").with_debug_info(false),
    );
    let error = lowering
        .lower_module(&wire)
        .expect_err("transparent implementor must refuse heap-header IsType");
    assert!(
        error.to_string().contains("requires runtime identity"),
        "{error}"
    );
}

#[test]
fn multi_arm_record_pattern_preserves_parameter_identity_across_getf() {
    // Mirrors `core.async.future.PendingSlot.into_future(self)` where arm 1
    // reads `self.child` via `GetF` before branching to arm 2's `IsType(self)`.
    run_all(compile(
        r#"
        type Slot is None | Some(Int);
        type Holder is { child: Slot };
        implement Holder {
            fn unwrap_or(self, fallback: Int) -> Int {
                match self {
                    Holder { child: Slot.Some(value) } => value,
                    Holder { child: Slot.None } => fallback,
                }
            }
        }
        fn main() -> Int {
            let a = Holder { child: Slot.Some(41) };
            let b = Holder { child: Slot.None };
            if a.unwrap_or(1) + b.unwrap_or(73) == 114 { 73 } else { 1 }
        }
    "#,
    ));
}

#[test]
fn typed_exception_recovery_preserves_thrown_type_and_rethrows_non_matching_values() {
    run_all(compile(
        r#"
        type Quota is { limit: Int };
        type Audit is { limit: Int };
        fn throw_quota() -> Int { throw Quota { limit: 41 }; }
        fn throw_int() -> Int { throw 32; }
        fn catch_quota_or_rethrow(mode: Int) -> Int {
            try {
                if mode == 0 { throw_quota() } else { throw_int() }
            } recover {
                q is Quota => q.limit,
                _ => 0,
            }
        }
        fn main() -> Int {
            let a = catch_quota_or_rethrow(0);
            let b = try {
                try { throw_int() } recover {
                    q is Quota => q.limit,
                    other is Audit => 99,
                }
            } recover |actual| { actual };
            a + b
        }
    "#,
    ));
}

#[test]
fn typed_panic_record_recovery_distinguishes_thrown_panic_record_from_scalar_throw() {
    run_all_entry(
        compile(
            r#"
            module core.intrinsics.control;
            type Location is { file: Text, line: Int, column: Int };
            type IntrinsicPanicInfo is { message: Text, location: Maybe<Location> };
            fn throw_info() -> Int {
                throw IntrinsicPanicInfo { message: "ordinary", location: Maybe.None };
            }
            fn throw_number() -> Int { throw 32; }
            fn raise_panic() -> Int { panic("boom"); 0 }
            fn main() -> Int {
                let caught_info = try { throw_info() } recover |info: IntrinsicPanicInfo| {
                    if info.message == "ordinary" { 20 } else { 2 }
                };
                let caught_panic = try { raise_panic() } recover |info: IntrinsicPanicInfo| {
                    if info.message == "boom" { 21 } else { 3 }
                };
                let passed_num = try {
                    try { throw_number() } recover |_info: IntrinsicPanicInfo| { 2 }
                } recover |actual| { actual };
                caught_info + caught_panic + passed_num
            }
        "#,
        ),
        "core.intrinsics.control.main",
    );
}
