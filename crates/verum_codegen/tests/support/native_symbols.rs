//! Native object contract shared by cross-target codegen tests.

use verum_common::{List, Text};
use verum_llvm::object_file::{
    BinaryFormat, Object, ObjectFile, ObjectKind, ObjectSection, ObjectSymbol, SectionKind,
};

/// Require the named definitions to point into actual code bytes, then
/// return the external dependencies. Local helpers are not imports.
pub fn checked_imports(object: &ObjectFile, roots: &[&str]) -> List<Text> {
    let file = object.native_metadata().expect("native object metadata");
    assert_eq!(file.kind(), ObjectKind::Relocatable);
    let format = file.format();
    for &root in roots {
        let name = match format {
            BinaryFormat::MachO => format!("_{root}"),
            _ => root.to_owned(),
        };
        let symbol = file
            .symbols()
            .find(|s| s.is_definition() && s.name_bytes().is_ok_and(|n| n == name.as_bytes()))
            .unwrap_or_else(|| panic!("{format:?}: missing definition of {name}"));
        let index = symbol.section_index().expect("function has a section");
        let section = file.section_by_index(index).expect("function section");
        assert_eq!(section.kind(), SectionKind::Text, "{format:?}: {name}");
        let offset = symbol.address().checked_sub(section.address());
        let data = section.data().expect("function bytes");
        assert!(
            offset.is_some_and(|n| n < data.len() as u64),
            "{format:?}: {name} outside text"
        );
    }
    file.symbols()
        // COFF weak externals are reported as weak with no definition.
        .filter(|s| s.is_undefined() || (s.is_weak() && !s.is_definition()))
        .map(|s| Text::from(import_name(format, s.name().expect("import name"))))
        .collect()
}

pub fn import_name(format: BinaryFormat, name: &str) -> &str {
    // A COFF import address symbol may also carry C decoration after __imp_.
    let name = if format == BinaryFormat::Coff {
        name.strip_prefix("__imp_").unwrap_or(name)
    } else {
        name
    };
    name.trim_start_matches('_')
}
