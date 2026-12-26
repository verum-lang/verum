//! A facade can rename an export. Only its referenced declarations are roots.
use super::expand_glob_reexports;
use verum_common::{List, Set, Text};
use verum_types::core_metadata_index::CoreMetadataIndex;

fn check_layout_exports(entries: &List<(Text, Text, Text)>) {
    for name in ["Constraint", "LayoutConstraint"] {
        let used = [name.to_owned()].into_iter().collect();
        let mut additions = List::new();
        expand_glob_reexports(entries, &used, &Set::new(), &mut additions);
        assert_eq!(
            additions.as_slice(),
            [
                "LayoutConstraint",
                "core.term.layout.constraint.LayoutConstraint",
                "term.layout.constraint.LayoutConstraint",
            ],
            "unexpected owner, wholesale module or unused sibling for {name}"
        );
    }
    let mut additions = List::new();
    expand_glob_reexports(entries, &Default::default(), &Set::new(), &mut additions);
    assert!(additions.is_empty());
}

#[test]
fn renamed_and_direct_exports_do_not_request_the_entire_owner() {
    let rows = [
        ("Constraint", "LayoutConstraint"),
        ("LayoutConstraint", "LayoutConstraint"),
        ("Layout", "TermLayout"),
    ]
    .into_iter()
    .map(|(local, original)| {
        (
            local.into(),
            original.into(),
            "core.term.layout.constraint".into(),
        )
    })
    .collect();
    check_layout_exports(&rows);
}

#[test]
fn published_layout_exports_have_the_same_demand() {
    let loaded;
    let (index, archive) =
        if let Some(index) = crate::embedded_stdlib_metadata::get_runtime_metadata_index() {
            (
                index,
                crate::embedded_stdlib_vbc::get_runtime_archive().unwrap(),
            )
        } else if let Some(path) = std::env::var_os("VERUM_TEST_RUNTIME_ARCHIVE") {
            let path = std::path::PathBuf::from(path);
            let bytes = std::fs::read(path.with_extension("core_metadata")).unwrap();
            loaded = verum_vbc::archive::read_archive_from_file(&path).unwrap();
            (
                CoreMetadataIndex::open_owned(bytes.into()).unwrap().into(),
                &loaded,
            )
        } else {
            return;
        };
    let rows = index
        .module_reexports()
        .get(&Text::from("core.term.layout"))
        .unwrap();
    check_layout_exports(rows);

    // The packed entry may contain several source modules. Its name
    // selects storage, while origin_module proves the declaration owner.
    let mut demand = List::new();
    let used = ["Constraint".to_owned()].into_iter().collect();
    expand_glob_reexports(rows, &used, &Set::new(), &mut demand);
    let prefixes = super::build_wanted_module_prefixes(&demand.into_iter().collect());
    let selected = archive
        .module_names_ordered()
        .into_iter()
        .filter(|name| prefixes.contains(*name))
        .max_by_key(|name| name.len())
        .expect("the demand must select the entry carrying the declaration");
    let packed = archive.load_module(selected).unwrap();
    assert!(packed.types.iter().any(|ty| {
        packed.get_string(ty.name) == Some("LayoutConstraint")
            && ty.origin_module.and_then(|id| packed.get_string(id))
                == Some("core.term.layout.constraint")
    }));
}

#[test]
fn private_mount_usage_retains_its_alias_and_not_the_unused_namesake() {
    let rows = [
        ("Meter", "Counter", "core.meters"),
        ("Other", "Counter", "core.other"),
    ]
    .into_iter()
    .map(|(alias, name, module)| (alias.into(), name.into(), module.into()))
    .collect();
    let used = ["Meter".to_owned()].into_iter().collect();
    let mounts = [Text::from("Meter")].into_iter().collect();
    let mut additions = List::new();
    expand_glob_reexports(&rows, &used, &mounts, &mut additions);
    assert_eq!(
        additions.as_slice(),
        ["Meter", "Counter", "core.meters.Counter", "meters.Counter"]
    );
}
