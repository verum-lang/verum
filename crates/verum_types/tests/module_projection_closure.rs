//! Scoped projections must agree with the original fixed-point closure over
//! the full, declaration-owned export tables, including IDs and visibility.

use std::sync::Arc;
use verum_common::{List, Set, Text};
use verum_modules::{ModuleId, ModulePath};
use verum_types::{
    core_metadata::{CORE_METADATA_VERSION, CoreMetadata, StaticDescriptor},
    core_metadata_index::{CoreMetadataIndex, encode_metadata_v2},
    module_projection::{project_modules, project_modules_from_index},
};

fn legacy_closure(metadata: &CoreMetadata, roots: &Set<Text>) -> Set<Text> {
    let mut selected = roots.clone();
    loop {
        let before = selected.len();
        for module in selected.clone() {
            let mut prefix = module.as_str();
            while let Some(cut) = prefix.rfind('.') {
                prefix = &prefix[..cut];
                selected.insert(prefix.into());
            }
            if let Some(exports) = metadata.module_reexports.get(&module) {
                selected.extend(exports.iter().map(|(_, _, source)| source.clone()));
            }
        }
        if before == selected.len() {
            return selected;
        }
    }
}

fn declare(metadata: &mut CoreMetadata, owner: &str) {
    metadata.statics.insert(
        format!("{owner}.value").into(),
        StaticDescriptor {
            name: "value".into(),
            module_path: owner.into(),
            ty: "Int".into(),
            is_mut: false,
        },
    );
}

fn link(metadata: &mut CoreMetadata, facade: &str, name: &str, owner: &str, original: &str) {
    metadata
        .module_reexports
        .entry(facade.into())
        .or_default()
        .push((name.into(), original.into(), owner.into()));
}

#[test]
fn scoped_projection_matches_fixed_point_in_memory_and_from_directory() {
    let mut md = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    for owner in ["origin", "leaf.unrelated", "other"] {
        declare(&mut md, owner);
    }
    let mut previous = Text::from("origin");
    for step in 0..128 {
        let name = Text::from(format!("hop{step:03}"));
        link(&mut md, &name, "value", &previous, "value");
        previous = name;
    }
    // Both paths reach the same original declaration. A missing intermediate
    // parent must not hide the edge at its own parent.
    link(&mut md, "leaf", "exposed", "hop127", "value");
    link(&mut md, "leaf", "exposed", "origin", "value");
    link(&mut md, "leaf.middle.child", "renamed", "leaf", "exposed");
    link(&mut md, "leaf", "exposed", "leaf.middle.child", "renamed");
    // A cycle with no declaration and a dangling target contribute no names.
    link(&mut md, "a", "ghost", "b", "ghost");
    link(&mut md, "b", "ghost", "a", "ghost");
    link(&mut md, "a", "missing", "absent", "value");
    link(&mut md, "a", "self_ref", "a", "self_ref");

    let mut next = 0;
    let all = project_modules(&md, None, |_| {
        next += 1;
        ModuleId::new(next)
    })
    .unwrap();
    let module = |name: &str| all.iter().find(|m| m.path.to_string() == name).unwrap();
    assert!(module("a").exports.is_empty());
    assert!(module("b").exports.is_empty());
    let alias = module("leaf.middle.child")
        .exports
        .get(&"renamed".into())
        .unwrap();
    assert_eq!(alias.original_name.as_deref(), Some("value"));
    assert_eq!(alias.source_module, module("origin").id);
    let stable_id = |path: &ModulePath| all.iter().find(|m| &m.path == path).unwrap().id;
    let bytes = encode_metadata_v2(&md).expect("valid metadata");
    let index = CoreMetadataIndex::open_owned(Arc::from(bytes)).unwrap();
    assert_eq!(
        project_modules_from_index(&index, None, stable_id).unwrap(),
        all
    );
    for roots in [
        &[][..],
        &["leaf.middle.unknown"],
        &["hop127", "hop042"],
        &["leaf.middle.child", "a"],
        &["b", "other", "absent"],
    ] {
        let scope = roots.iter().copied().map(Text::from).collect();
        let closure = legacy_closure(&md, &scope);
        let expected: List<_> = all
            .iter()
            .filter(|m| closure.contains(&Text::from(m.path.to_string())))
            .cloned()
            .collect();
        let memory = project_modules(&md, Some(&scope), stable_id).unwrap();
        let packed = project_modules_from_index(&index, Some(&scope), stable_id).unwrap();
        assert_eq!(memory, expected, "in-memory roots {roots:?}");
        assert_eq!(packed, expected, "indexed roots {roots:?}");
    }
    assert_eq!(index.loaded_shard_count(), 0);
}

#[test]
fn only_reachable_conflicts_reject_a_scoped_projection() {
    let mut md = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    declare(&mut md, "left");
    declare(&mut md, "right");
    link(&mut md, "bad", "answer", "left", "value");
    link(&mut md, "bad", "answer", "right", "value");
    link(&mut md, "front", "answer", "bad", "answer");

    let unrelated = Set::from_iter([Text::from("left")]);
    let modules = project_modules(&md, Some(&unrelated), |_| ModuleId::new(1)).unwrap();
    assert_eq!(modules.len(), 1);
    let reachable = Set::from_iter([Text::from("front.child")]);
    let error = project_modules(&md, Some(&reachable), |_| {
        panic!("invalid metadata allocated IDs")
    })
    .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("conflicting metadata export bad.answer")
    );
    assert!(
        encode_metadata_v2(&md)
            .unwrap_err()
            .contains("conflicting metadata export bad.answer")
    );
}
