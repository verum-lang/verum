#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn scalar_method_owners_preserve_integer_equality() {
    let source = r#"
        implement UInt64 { fn identity(self) -> UInt64 { self } }
        type Choice is First(Int) | Second(Int);
        fn same_word(left: UInt64, right: UInt64) -> Bool { left == right }
        fn same_text(left: Text, right: Text) -> Bool { left == right }
        fn same_choice(left: Choice, right: Choice) -> Bool { left == right }
        fn main() -> Int {
            let word = 0x1000_0000_0000_u64;
            if !same_word(word.identity(), word) || same_word(word, word + 8_u64) { return 1; }
            if !same_text("one", "one") || same_text("one", "two") { return 2; }
            if !same_choice(Choice.First(3), Choice.First(3))
                || same_choice(Choice.First(3), Choice.Second(3)) { return 3; }
            73
        }
    "#;
    let wire = source_image::module(source);
    source_image::run_module(wire, |module| {
        use verum_llvm::values::AnyValue;
        let function = module
            .get_functions()
            .find(|f| f.get_name().to_bytes().ends_with(b"same_word"))
            .expect("integer comparison function");
        let ir = function.print_to_string();
        let body = ir.to_str().unwrap();
        assert!(body.contains("icmp eq i64"), "{body}");
        assert!(!body.contains("@verum_generic_eq"), "{body}");
    });
}

#[test]
fn instant_order_uses_the_declared_integer_comparator() {
    let providers = [
        (
            "base/protocols.vr",
            "PartialEq PartialEq#eq PartialEq#ne PartialOrd Eq Ord Ord#cmp",
        ),
        ("base/ordering.vr", "Ordering PartialEq@Ordering.eq"),
        ("intrinsics/arithmetic.vr", "eq"),
        ("base/primitives.vr", "Ord@Int.cmp PartialEq@Int.eq"),
        (
            "time/instant.vr",
            "Instant Instant.from_nanos Ord@Instant.cmp PartialEq@Instant.eq",
        ),
    ];
    let source = include_str!("fixtures/scalar_instant_order.vr");
    let module = joined_task::module_with_source_clients("", &[], &providers, &[source]);
    joined_task::check_both_images(module.clone(), "declared_comparison.probe_order", 73);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let method = wire.scalar_instance_method("Int.cmp", 1).unwrap();
    let target = wire.get_function(method).unwrap();
    assert_eq!(
        wire.get_string(target.name),
        Some("core.base.primitives.Int.cmp")
    );
    assert!(wire.scalar_instance_method("Int.cmp", 2).is_none());
    assert!(wire.scalar_instance_method("Gauge.cmp", 1).is_none());

    let mut competing = wire.clone();
    let mut second = target.clone();
    second.id = verum_vbc::FunctionId(competing.functions.len() as u32);
    second.name = competing.intern_string("another.provider.Int.cmp");
    second.origin_module = Some(competing.intern_string("another.provider"));
    competing.add_function(second);
    assert!(competing.scalar_instance_method("Int.cmp", 1).is_none());

    source_image::run_module(wire, |llvm| {
        use verum_llvm::values::AnyValue;
        let caller = llvm.get_function("core.time.instant.Instant.cmp").unwrap();
        let ir = caller.print_to_string();
        assert!(ir
            .to_str()
            .unwrap()
            .contains("call i64 @core.base.primitives.Int.cmp("));
    });
}
