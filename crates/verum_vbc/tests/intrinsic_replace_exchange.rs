//! T4911: Positive execution control for direct `@intrinsic("replace", ...)`
//! exchanging an external reference into an incoming `Maybe<&Int>` slot across
//! both source VBC and validated wire images.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn direct_replace_intrinsic_exchanges_external_reference_in_source_and_wire() {
    let source = r#"
        module exchange_probe;
        type Cell<T> is Vacant | Occupied(T);
        fn install(slot: &mut Cell<&Int>, external: &Int) -> Cell<&Int> {
            @intrinsic("replace", slot, Cell.Occupied(external))
        }
        fn probe() -> Int {
            let first = 30;
            let second = 43;
            let mut slot: Cell<&Int> = Cell.Occupied(&first);
            let old = install(&mut slot, &second);
            let a = match old { Cell.Occupied(r) => *r, Cell.Vacant => 0 };
            let b = match slot { Cell.Occupied(r) => *r, Cell.Vacant => 0 };
            a + b
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("exchange_probe"));
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    codegen
        .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
        .unwrap();
    let module = codegen.finalize_module_from_state().unwrap();
    let bytes = serialize_module(&module).unwrap();
    let wire = deserialize_module_validated(&bytes).unwrap();
    for (stage, image) in [("source", module), ("wire", wire)] {
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        let entry = vm
            .module()
            .find_function_by_name("exchange_probe.probe")
            .unwrap();
        let value = vm.execute_function(entry).unwrap();
        assert_eq!(value.try_as_i64(), Some(73), "{stage} direct replace probe");
    }
}
