//! Exercise the real embedded allocator independently of host archive selection.
#![cfg(feature = "codegen")]

use verum_ast::{ItemKind, decl::ImplKind, ty::TypeKind};
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen, deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module, target::TargetCapabilities, target_layout::TargetLayout,
};

#[test]
fn embedded_allocator_aligns_addresses_and_rejects_invalid_ranges_atomically() {
    let mut ast = Parser::new(include_str!("../../../core/sys/embedded.vr"))
        .parse_module()
        .unwrap();
    // Exclude unrelated MMIO and panic definitions, which require the board runtime.
    ast.items.retain(|item| match &item.kind {
        ItemKind::Type(ty) => ty.name.as_str() == "BumpAllocator",
        ItemKind::Impl(decl) => matches!(&decl.kind, ImplKind::Inherent(ty)
            if matches!(&ty.kind, TypeKind::Path(path) if path.last_segment_name() == "BumpAllocator")),
        _ => false,
    });
    assert_eq!(ast.items.len(), 2);
    let probes = Parser::new(
        r#"
        fn allocation_probe() -> Int {
            let mut a = BumpAllocator.new(4097, 16);
            if a.alloc(7, 4) != 4100 || a.used() != 10 || a.remaining() != 6 { return 1; }
            if a.alloc(1, 0) != 0 || a.alloc(1, 3) != 0 || a.alloc(1, -2) != 0 { return 2; }
            if a.alloc(0, 1) != 0 || a.alloc(-1, 1) != 0 || a.alloc(Int.MAX, 1) != 0 { return 3; }
            if a.alloc(2, 8) != 0 || a.used() != 10 { return 4; }
            if a.alloc(1, 8) != 4112 || a.remaining() != 0 || a.alloc(1, 1) != 0 { return 5; }
            a.reset();
            if a.alloc(16, 1) != 4097 || a.used() != 16 { return 6; }
            let mut missing = BumpAllocator.new(0, 4);
            if missing.alloc(1, 1) != 0 || missing.used() != 0 { return 7; }
            let mut huge = BumpAllocator.new(Int.MAX, 2);
            if huge.alloc(1, 2) != 0 || huge.used() != 0 { return 8; }
            let mut last = BumpAllocator.new(65535, 1);
            if last.alloc(1, 1) != 65535 { return 9; }
            0
        }
        fn above_16() -> Int {
            let mut a = BumpAllocator.new(65535, 2);
            a.alloc(1, 2)
        }
        fn above_32() -> Int {
            let mut a = BumpAllocator.new(4294967295, 2);
            a.alloc(1, 2)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    ast.items.extend(probes.items);
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let module = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for bytes in [2, 4, 8] {
        let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
        vm.state.config.target_capabilities = Some(
            TargetCapabilities {
                triple: "fixture".into(),
                layout: TargetLayout::new((bytes, 2), (4, 2), [1, 2, 2, 2, 2], [2, 2], 1).unwrap(),
                max_atomic_bits: 0,
                features: Default::default(),
            }
            .into(),
        );
        for (name, expected) in [
            ("allocation_probe", 0),
            ("above_16", if bytes == 2 { 0 } else { 65536 }),
            ("above_32", if bytes <= 4 { 0 } else { 4294967296 }),
        ] {
            let entry = module.find_function_by_name(name).unwrap();
            let result = vm.execute_function(entry).unwrap();
            assert_eq!(
                result.try_as_i64(),
                Some(expected),
                "{bytes} byte pointer, {name}"
            );
        }
    }
}
