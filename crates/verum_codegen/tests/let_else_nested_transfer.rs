#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/canonical_drop.rs"]
mod canonical_drop;
#[path = "support/source_image.rs"]
mod source_image;

use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

#[test]
fn native_let_else_transfers_nested_variant_field_once_without_double_drop() {
    let source = r#"
        mount core.base.protocols.Drop;
        static mut ORDER: Int = 0;
        type affine Watch is { digit: Int };
        implement Drop for Watch {
            fn drop(&mut self) {
                unsafe { ORDER = ORDER * 10 + self.digit; }
            }
        }
        type Choice<T> is Empty | Present(T);
        type affine PendingSlot<F> is { sibling: Watch, child: Choice<F> };
        implement<F> PendingSlot<F> {
            fn into_future(self) -> F {
                let PendingSlot { sibling: _, child: Choice.Present(value) } = self else {
                    unreachable()
                };
                value
            }
        }
        fn main() -> Int {
            {
                let slot: PendingSlot<Watch> = PendingSlot {
                    sibling: Watch { digit: 7 },
                    child: Choice.Present(Watch { digit: 3 }),
                };
                let extracted = slot.into_future();
                if unsafe { ORDER } != 7 { return 1; }
                let _ = extracted.digit;
            }
            unsafe { ORDER }
        }
    "#;
    let ast = Parser::new(source).parse_module().expect("parse source");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("let_else_native"));
    canonical_drop::initialize(&mut codegen);
    let module = codegen.compile_additional_module(&ast).expect("compile");
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("serialize");
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).expect("wire");
    for img in [module, wire.clone()] {
        let entry = img.find_function_by_name("let_else_native.main").unwrap();
        let mut vm =
            verum_vbc::interpreter::Interpreter::try_new_validated(std::sync::Arc::new(img))
                .unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}
