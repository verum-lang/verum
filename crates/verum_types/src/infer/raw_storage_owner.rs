//! The defining module can accept responsibility for a sealed handle's raw
//! addresses and callback environments. Managed fields retain their lifetimes.
use super::TypeChecker;
use verum_ast::{
    ImplDecl, ItemKind, TypeDecl, TypeDeclBody, TypeKind, Visibility,
    decl::{ImplKind, ResourceModifier},
};
use verum_common::{Set, Text};

const PROTOCOL_OWNER: &str = "core.base.protocols";
const PROTOCOL: &str = "OwnedRawStorage";
pub(super) const RAW_STORAGE_PROTOCOL: &str = "core.base.protocols.OwnedRawStorage";

fn sealed(declaration: &TypeDecl) -> bool {
    declaration.resource_modifier == Some(ResourceModifier::Affine)
        && declaration.generics.is_empty()
        && declaration.value_params.is_empty()
        && matches!(&declaration.body, TypeDeclBody::Record(fields) if !fields.is_empty()
            && fields.iter().all(|field| field.visibility == Visibility::Private && field.default_value.is_none()))
}

fn marker(declaration: &TypeDecl) -> bool {
    declaration.name.name == PROTOCOL
        && declaration.generics.is_empty()
        && declaration.value_params.is_empty()
        && matches!(&declaration.visibility, Visibility::PublicIn(path) if path.as_ident().is_some_and(|id| id.name == "core"))
        && matches!(&declaration.body, TypeDeclBody::Protocol(body) if !body.is_context
            && body.extends.is_empty() && body.items.is_empty() && body.generic_where_clause.is_none())
}

impl TypeChecker {
    fn names_raw_storage(
        &self,
        written: &Text,
        owner: &str,
        items: Option<&[verum_ast::Item]>,
    ) -> bool {
        if written.contains(".") {
            return written == RAW_STORAGE_PROTOCOL;
        }
        if let Some(items) = items {
            let snapshot = self.module_registry.read().clone();
            return self
                .find_type_declaration_with_source_module_inner(
                    items,
                    written,
                    &owner.into(),
                    &snapshot,
                    &mut Set::new(),
                    true,
                    true,
                )
                .is_some_and(|(declaration, module)| {
                    module == PROTOCOL_OWNER && marker(&declaration)
                });
        }
        self.core_metadata
            .as_ref()
            .and_then(|metadata| metadata.get_declaration_type_bindings(owner))
            .and_then(|bindings| bindings.get(written))
            .and_then(Option::as_ref)
            .is_some_and(|qualified| qualified == RAW_STORAGE_PROTOCOL)
    }

    fn raw_storage_witness(
        &self,
        implementation: &ImplDecl,
        owner: &str,
        leaf: &str,
        items: Option<&[verum_ast::Item]>,
    ) -> bool {
        let ImplKind::Protocol {
            protocol,
            protocol_args,
            for_type,
        } = &implementation.kind
        else {
            return false;
        };
        let TypeKind::Path(target) = &for_type.kind else {
            return false;
        };
        implementation.is_unsafe
            && implementation.generics.is_empty()
            && implementation.generic_where_clause.is_none()
            && implementation.meta_where_clause.is_none()
            && implementation.specialize_attr.is_none()
            && implementation.items.is_empty()
            && protocol_args.is_empty()
            && (target.as_ident().is_some_and(|id| id.name == leaf)
                || self.path_to_string(target).as_str() == format!("{owner}.{leaf}"))
            && self.names_raw_storage(&self.path_to_string(protocol), owner, items)
    }

    pub(super) fn has_raw_storage_owner(&self, key: &Text) -> bool {
        let Some((owner, leaf)) = key.rsplit_once('.') else {
            return false;
        };
        if !owner.starts_with("core.") {
            return false;
        }
        let archived = self.core_metadata.as_ref();
        let metadata_type = |name: &Text| {
            archived.and_then(|metadata| {
                Self::metadata_type_with_declaring_key(metadata, name)?
                    .source_declaration
                    .as_ref()
            })
        };
        let candidate = self
            .source_type_registration
            .completed_declaration(key)
            .or_else(|| metadata_type(key));
        if !candidate.is_some_and(sealed) {
            return false;
        }

        // A live source file owns even an empty set of implementations. A
        // projected archive module has no items and replays its saved header.
        let live = self
            .with_declaring_source_items(owner, |items| {
                if items.is_empty() {
                    return None;
                }
                let declared = self
                    .source_type_item_index(items, leaf, true)
                    .is_some_and(|i| matches!(&items[i].kind, ItemKind::Type(d) if sealed(d)));
                Some(
                    declared
                        && items
                            .iter()
                            .filter(|item| {
                                item.attributes.is_empty()
                                    && matches!(&item.kind, ItemKind::Impl(implementation)
                    if self.raw_storage_witness(implementation, owner, leaf, Some(items)))
                            })
                            .count()
                            == 1,
                )
            })
            .flatten();
        let witnessed = live.unwrap_or_else(|| {
            let Some(metadata) = archived else {
                return false;
            };
            let candidate_impls: Vec<&crate::core_metadata::ImplementationDescriptor> =
                if let Some(in_mem) = metadata.as_in_memory() {
                    let Some(indices) = self
                        .metadata_impls_by_owner
                        .as_ref()
                        .and_then(|index| index.get(key))
                    else {
                        return false;
                    };
                    indices
                        .iter()
                        .filter_map(|index| in_mem.implementations.get(*index))
                        .collect()
                } else {
                    // A partial bucket cannot establish a unique storage witness.
                    let Ok(headers) = metadata.implementations_for_owner(key.as_str()) else {
                        return false;
                    };
                    headers.into_iter().map(|(_, imp)| imp).collect()
                };
            candidate_impls
                .into_iter()
                .filter(|header| {
                    header.protocol == PROTOCOL
                        || self.names_raw_storage(&header.protocol, owner, None)
                })
                .filter_map(|header| header.source_implementation.as_ref())
                .filter(|source| {
                    source.origin_module() == owner
                        && source.declaration().is_ok_and(|implementation| {
                            self.raw_storage_witness(&implementation, owner, leaf, None)
                        })
                })
                .count()
                == 1
        });
        if !witnessed {
            return false;
        }
        self.with_declaring_source_items(PROTOCOL_OWNER, |items| {
            (!items.is_empty()).then(|| {
                self.source_type_item_index(items, PROTOCOL, true)
                    .is_some_and(|i| matches!(&items[i].kind, ItemKind::Type(d) if marker(d)))
            })
        })
        .flatten()
        .unwrap_or_else(|| metadata_type(&RAW_STORAGE_PROTOCOL.into()).is_some_and(marker))
    }
}
