//! Borrowing an affine place to compute a return value leaves its cleanup live.
#![cfg(feature = "codegen")]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const SOURCE: &str = r#"
module reservation;
mount core.base.protocols.{Drop, Deref, DerefMut};
type Record is { digit: Int };
type Slot is { value: Int };
implement Slot {
    fn take(&mut self) -> Int {
        let saved = self.value;
        *self = Slot { value: 0 };
        saved
    }
}
type Store is { entry: Slot };
type affine Lease<T> is { target: &mut T, releases: &mut Record };
implement<T> Deref for Lease<T> {
    type Target = T;
    fn deref(&self) -> &T { self.target }
}
implement<T> DerefMut for Lease<T> {
    fn deref_mut(&mut self) -> &mut T { self.target }
}
implement<T> Drop for Lease<T> {
    fn drop(&mut self) { self.releases.digit += 1; }
}
fn consume(storage: &mut Store, observed: &mut Record) -> Int {
    let mut lease: Lease<Store> = Lease { target: storage, releases: observed };
    while (*lease).entry.value > 0 {
        return (*lease).entry.take();
    }
    0
}
fn probe() -> Int {
    let mut storage = Store { entry: Slot { value: 7 } };
    let mut observed = Record { digit: 0 };
    let first = consume(&mut storage, &mut observed);
    let count = observed.digit;
    let second = consume(&mut storage, &mut observed);
    first * 1000 + count * 100 + second * 10 + observed.digit
}
"#;

fn compile(bootstrap: bool) -> VbcModule {
    let protocols = selected_stdlib::source_unit("base/protocols.vr", "Drop Deref DerefMut", 1);
    let ast = Parser::new(SOURCE).parse_module().expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("reservation"));
    if bootstrap {
        let units = [&protocols, &ast];
        codegen.collect_unit_declarations(&units).unwrap();
        codegen.resolve_pending_imports();
        codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
        codegen.finalize_module_from_state().unwrap()
    } else {
        let declarations = VbcCodegen::with_config(CodegenConfig::new("core.base.protocols"))
            .compile_module(&protocols).unwrap();
        codegen.initialize();
        codegen.import_archive_module_types(&declarations);
        codegen.compile_additional_module(&ast).unwrap()
    }
}

#[test]
fn an_early_return_through_a_mutable_projection_releases_its_owner_once() {
    for bootstrap in [false, true] {
        let module = compile(bootstrap);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let entry = image.find_function_by_name("reservation.probe").unwrap();
            let actual = Interpreter::new(image.into()).execute_function(entry).unwrap();
            assert_eq!(actual.as_i64(), 7102, "bootstrap={bootstrap}");
        }
    }
}
