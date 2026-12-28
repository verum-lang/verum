//! Canonical module qualification shared by archive producers and consumers.
use crate::Text;

/// The anonymous root has no segments. Every segment in a named owner must be present.
pub fn has_empty_module_segment(owner: &str) -> bool {
    !owner.is_empty() && owner.split('.').any(str::is_empty)
}

/// Rank copies of one declaration by their source authority. A direct
/// declaration in its owning compilation unit outranks imported carriers.
pub fn declaration_priority(unit: &str, owner: &str, name: &str) -> u8 {
    let local = owner == unit
        || owner
            .strip_prefix(unit)
            .is_some_and(|suffix| suffix.starts_with('.'));
    u8::from(local) * 2 + u8::from(!name.contains('.'))
}

/// Return the part of the owner and the separator to prepend to `name`.
/// Only a dotted descriptor can already include part of its owner.
#[inline]
fn qualification_prefix<'a>(owner: &'a str, name: &str) -> (&'a str, &'static str) {
    if owner.is_empty() {
        return ("", "");
    }
    if name.contains('.') {
        // Try the longest owner suffix first. Both ends of an overlap must
        // fall on segment boundaries, including adjacent or trailing dots.
        let starts = std::iter::once(0).chain(owner.match_indices('.').map(|(i, _)| i + 1));
        for start in starts {
            let (prefix, suffix) = owner.split_at(start);
            if name
                .strip_prefix(suffix)
                .is_some_and(|tail| tail.is_empty() || tail.starts_with('.'))
            {
                return (prefix, "");
            }
        }
    }
    (owner, ".")
}

/// Join an owner and a descriptor name, preserving the longest shared suffix.
/// A descriptor may already be promoted fully or relative to its module.
pub fn qualify_module_name(module_name: &str, name: &str) -> Text {
    let mut result = Text::new();
    qualify_module_name_into(module_name, name, &mut result);
    result
}

/// Write the canonical name into reusable scratch, replacing the previous key.
pub fn qualify_module_name_into(module_name: &str, name: &str, result: &mut Text) {
    let (prefix, separator) = qualification_prefix(module_name, name);
    result.clear();
    result.reserve_exact(prefix.len() + separator.len() + name.len());
    result.push_str(prefix);
    result.push_str(separator);
    result.push_str(name);
}

/// Compare the exact output of [`qualify_module_name`] without allocating it.
#[inline]
pub fn is_qualified_module_name(owner: &str, name: &str, expected: &str) -> bool {
    let Some(before_name) = expected.strip_suffix(name) else {
        return false;
    };
    let (prefix, separator) = qualification_prefix(owner, name);
    before_name.strip_suffix(separator) == Some(prefix)
}
