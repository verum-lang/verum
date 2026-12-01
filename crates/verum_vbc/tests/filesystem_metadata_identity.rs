//! Host filesystem values must use the declaration that owns their layout.
#![cfg(feature = "codegen")]

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn filesystem_metadata_uses_its_declaring_module_in_both_registration_orders() {
    let foreign = FastParser::new()
        .parse_module_str("public type FsMetadataRaw is { marker: Int };", FileId::new(1))
        .unwrap();
    let filesystem = selected_stdlib::nominal_declaration("io/fs.vr", "FsMetadataRaw", 1);

    for declarations in [
        [("user.model", &foreign), ("core.io.fs", &filesystem)],
        [("core.io.fs", &filesystem), ("user.model", &foreign)],
    ] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new("application"));
        generator.initialize();
        generator.collect_owned_unit_declarations(&declarations).unwrap();
        generator.resolve_pending_imports();
        generator.compile_owned_unit_items(&declarations, ItemFailurePolicy::Strict).unwrap();
        let image = generator.finalize_module().unwrap();
        let wire = serialize_module(&image).unwrap();
        for module in [image, deserialize_module_validated(&wire).unwrap()] {
            let vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
            let types = &vm.state.type_name_index;
            let file = types["core.io.fs.FsMetadataRaw"];
            let user = types["user.model.FsMetadataRaw"];
            assert_ne!(file, user);
            assert_eq!(vm.state.module.get_type_field_count(file), Some(11));
            assert_eq!(vm.state.module.get_type_field_count(user), Some(1));
        }
    }
}
