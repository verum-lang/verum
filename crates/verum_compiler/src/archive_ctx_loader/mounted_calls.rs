//! A private mount of a free function can give a bare call one exact root.
//! A leaf lookup would additionally enqueue every namesake in the archive.

use super::{CodegenContext, FormattedCallHarvest, Harvest, SymbolGraph};
use verum_common::{Map, Maybe, Text};
use verum_types::CoreMetadataIndex;

impl Harvest<'_> {
    pub(super) fn qualify_mounted_calls(
        &mut self,
        entry: &verum_ast::Module,
        ctx: &CodegenContext,
        graph: &SymbolGraph,
        metadata: &CoreMetadataIndex,
    ) {
        // The checker records one binding per name in the entry. A nested
        // namespace, competing mount or non-prelude glob needs a separate scope
        // witness. An explicit source-written `mount core.prelude.*;` is safe
        // for any name not exported/re-exported by `core.prelude` itself
        // (verified against metadata + symbol manifest below) while keeping
        // prelude-exported names conservative when written explicitly.
        let has_only_prelude_glob = self.glob_modules.len() == 1
            && self.glob_modules.contains_borrowed(verum_ast::prelude::IMPLICIT_PRELUDE);
        let prelude_was_injected = has_only_prelude_glob
            && entry.items.iter().any(|item| {
                verum_ast::prelude::is_injected_prelude_mount(item, entry.file_id)
            });
        if self.nested_mount_scope || (!self.glob_modules.is_empty() && !has_only_prelude_glob) {
            return;
        }
        let prelude_exports_name = |name: &str| -> bool {
            let prelude_mod = verum_common::Text::from(verum_ast::prelude::IMPLICIT_PRELUDE);
            if metadata
                .module_reexports()
                .get(&prelude_mod)
                .is_some_and(|rows| rows.iter().any(|(exported, _, _)| exported.as_str() == name))
            {
                return true;
            }
            if crate::stdlib_symbol_manifest::get_manifest()
                .and_then(|m| m.module(verum_ast::prelude::IMPLICIT_PRELUDE))
                .is_some_and(|syms| syms.public().any(|s| s.name == name))
            {
                return true;
            }
            false
        };
        let mut private = Map::<&Text, Maybe<&Text>>::new();
        for (local, paths) in &self.deferred_mounts {
            if self.direct_calls.contains(local) {
                let full = paths.iter().find(|path| path.starts_with("core."));
                private
                    .entry(local)
                    .and_modify(|key| *key = None)
                    .or_insert(full);
            }
        }
        let trace = std::env::var_os("VERUM_TRACE_WANTED").is_some();
        for (local, path) in private {
            let Some(path) = path else { continue };
            if has_only_prelude_glob && !prelude_was_injected && prelude_exports_name(local.as_str())
            {
                continue;
            }
            let Some((owner, leaf)) = path.rsplit_once('.') else {
                continue;
            };
            let Some(relative) = path.as_str().strip_prefix("core.") else {
                continue;
            };
            let carried = ctx.carried_mount_bindings.get(local.as_str());
            if trace {
                eprintln!("[wanted] private call {local} path={path} carried={carried:?}");
            }
            // Keep all existing evidence for values and methods. A backend
            // rewrite of format_debug also requires its concrete twin.
            if self.names.contains(local.as_str())
                || self.selectors.contains(local.as_str())
                || self.mount_uses.contains(local)
                || FormattedCallHarvest::formats_its_arguments(leaf)
                || leaf == "format_debug"
                || !carried.is_some_and(|key| key == path.as_str() || key == relative)
                || !metadata
                    .own_surface_free_fns(owner)
                    .is_some_and(|items| items.iter().any(|item| item.as_str() == leaf))
                || !graph.has_symbol(path.as_str())
            {
                continue;
            }
            // Change only this direct call's contribution. Keep the deferred
            // mount: an independent reference in another source still needs
            // the original unqualified and alias spellings.
            self.direct_calls.remove(local);
            self.names.insert(path.to_string());
            self.names.insert(relative.to_string());
            if trace {
                eprintln!("[wanted] qualified call {local} -> {path}");
            }
        }
    }
}
