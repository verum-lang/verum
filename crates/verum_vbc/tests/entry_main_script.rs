//! T5658: Unified Tier-0 / Tier-1 VBC entry discovery for script modules
//! (`__verum_script_main`).

use verum_vbc::module::{EntryMain, FunctionDescriptor, VbcModule};
use verum_vbc::types::{TypeId, TypeRef};

fn add_zero_arg_fn(module: &mut VbcModule, name: &str) -> usize {
    let name_id = module.intern_string(name);
    let mut desc = FunctionDescriptor::new(name_id);
    desc.return_type = TypeRef::Concrete(TypeId::UNIT);
    let id = module.add_function(desc);
    id.0 as usize
}

#[test]
fn entry_main_selects_script_main_over_dependency_main() {
    let mut module = VbcModule::new("script_test".to_string());
    let _dep_main = add_zero_arg_fn(&mut module, "main");
    let script_idx = add_zero_arg_fn(&mut module, "__verum_script_main");

    assert_eq!(
        module.entry_main(),
        EntryMain::Unique { index: script_idx },
        "__verum_script_main must take precedence over a bare main in the same VBC module"
    );
}

#[test]
fn entry_main_selects_qualified_script_main() {
    let mut module = VbcModule::new("script_mod".to_string());
    let script_idx = add_zero_arg_fn(&mut module, "myscript.__verum_script_main");

    assert_eq!(
        module.entry_main(),
        EntryMain::Unique { index: script_idx },
        "qualified *.__verum_script_main must resolve as unique entry"
    );
}

#[test]
fn entry_main_reports_duplicate_script_main_as_ambiguous() {
    let mut module = VbcModule::new("dup_script".to_string());
    let _first = add_zero_arg_fn(&mut module, "__verum_script_main");
    let _second = add_zero_arg_fn(&mut module, "other.__verum_script_main");

    assert!(
        matches!(module.entry_main(), EntryMain::Ambiguous { candidates } if candidates.len() == 2),
        "duplicate __verum_script_main definitions must be reported as ambiguous"
    );
}

#[test]
fn strip_compile_only_metadata_roundtrips_cleanly() {
    let mut module = VbcModule::new("strip_test".to_string());
    let idx = add_zero_arg_fn(&mut module, "__verum_script_main");
    module.functions[idx].optimization_hints.is_pure = true;
    module.strip_compile_only_metadata();
    assert!(!module.functions[idx].optimization_hints.is_pure);
    assert!(module.functions[idx].source_signature.is_none());
    let bytes = verum_vbc::serialize::serialize_module_compressed(
        &module,
        verum_vbc::compression::CompressionOptions::lz4(),
    )
    .expect("stripped module must serialize");
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes)
        .expect("stripped module must deserialize cleanly");
    assert_eq!(decoded.entry_main(), EntryMain::Unique { index: idx });
}
