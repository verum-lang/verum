use super::{PROTOCOLS, companion_templates};
use verum_ast::{FileId, ItemKind, Module, source_implementation::AssociatedImplementationSource};
use verum_fast_parser::FastParser;
use verum_types::core_metadata::{CoreMetadata, ImplementationDescriptor};
use verum_types::core_metadata_index::CoreMetadataIndex;

fn index(metadata: &CoreMetadata) -> CoreMetadataIndex {
    CoreMetadataIndex::from_metadata(metadata.clone().into())
}

const SOURCE: &str = "
    implement<T: Bound> Derived for T {}
    implement<T, U: Convert<T>> Expose<U> for T {}
    implement Fallback for Concrete {}
    implement<T> Inspect for Container<T> {}
";

fn parse(text: &str, file: u32) -> Module {
    FastParser::new()
        .parse_module_str(text, FileId::new(file))
        .expect("valid implementation grammar")
}

fn row(owner: &str, source: &str) -> ImplementationDescriptor {
    let module = parse(source, 87);
    let ItemKind::Impl(decl) = &module.items[0].kind else {
        panic!("expected implementation")
    };
    ImplementationDescriptor {
        source_implementation: Some(
            AssociatedImplementationSource::new(owner.into(), decl).unwrap(),
        ),
        protocol: "Derived".into(),
        target_type: "T".into(),
        generic_params: Default::default(),
        where_clause: Default::default(),
        associated_types: Default::default(),
        methods: Default::default(),
        protocol_args: Default::default(),
    }
}

#[test]
fn selected_owner_deduplicates_reexports_and_keeps_unattached_templates() {
    let companion = parse(SOURCE, 0);
    let mut metadata = CoreMetadata::default();
    metadata
        .implementations
        .push(row("foreign.protocols", SOURCE));
    let before = companion_templates(&companion, &index(&metadata)).unwrap();
    assert_eq!(before.items.as_slice(), &companion.items.as_slice()[..2]);

    let retained = row(PROTOCOLS, SOURCE);
    let mut exported = retained.clone();
    exported.protocol = format!("{PROTOCOLS}.Derived").into();
    metadata.implementations.extend([retained, exported]);
    let after = companion_templates(&companion, &index(&metadata)).unwrap();
    assert_eq!(after.items.as_slice(), &companion.items.as_slice()[1..2]);
}

#[test]
fn same_byte_range_with_a_different_declaration_is_not_a_receipt() {
    let companion = parse(SOURCE, 0);
    let mut metadata = CoreMetadata::default();
    let changed = SOURCE.replace("Derived", "Another");
    metadata.implementations.push(row(PROTOCOLS, &changed));
    let error = companion_templates(&companion, &index(&metadata)).unwrap_err();
    assert!(error.to_string().contains("disagrees"));
    metadata.implementations.push(row(PROTOCOLS, SOURCE));
    let error = companion_templates(&companion, &index(&metadata)).unwrap_err();
    assert!(error.to_string().contains("ambiguous"));
}
