//! Pin the source owners of named and glob imports in the baked prelude.

use verum_common::Text;
use verum_compiler::embedded_stdlib_metadata::get_runtime_metadata;

#[test]
fn prelude_and_base_publish_their_declared_owners() {
    let metadata = get_runtime_metadata().expect("embedded stdlib metadata");
    let exports = |module: &str| {
        metadata
            .module_reexports
            .get(&Text::from(module))
            .unwrap_or_else(|| panic!("missing exports for {module}"))
    };
    let assert_owner = |module: &str, name: &str, owner: &str| {
        let mut matches = exports(module)
            .iter()
            .filter(|(alias, _, _)| alias.as_str() == name);
        let (_, declared, origin) = matches
            .next()
            .unwrap_or_else(|| panic!("missing {module}.{name}"));
        assert_eq!(declared.as_str(), name);
        assert_eq!(origin.as_str(), owner);
        assert!(matches.next().is_none(), "ambiguous {module}.{name}");
    };

    for module in ["core.prelude", "core.base"] {
        for name in ["range", "repeat"] {
            assert_owner(module, name, "core.base.iterator");
        }
        for name in ["take", "swap", "replace"] {
            assert_owner(module, name, "core.base.memory");
        }
    }

    // The application template imports List and Text through core.base.
    // Bare "collections.list" would refer to a nonexistent child of base.
    for (name, owner) in [
        ("List", "core.collections.list"),
        ("Map", "core.collections.map"),
        ("Set", "core.collections.set"),
        ("Text", "core.text.text"),
    ] {
        assert_owner("core.base", name, owner);
    }

    // core/mod.vr selects iterator names and mounts memory.*. Process
    // arguments belong to the explicit environment API in core/base/mod.vr.
    assert_owner("core.base", "args_count", "core.base.env");
    assert!(
        !exports("core.prelude")
            .iter()
            .any(|(name, _, _)| name.as_str() == "args_count")
    );
}
