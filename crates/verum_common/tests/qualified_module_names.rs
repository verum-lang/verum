use verum_common::qualified_name::{
    is_qualified_module_name, qualify_module_name, qualify_module_name_into,
};
use verum_common::{List, Text};

#[test]
fn anonymous_root_preserves_declaration_identity() {
    for name in ["", "alpha", "alpha.Token", "alpha.beta.receive"] {
        assert_eq!(qualify_module_name("", name).as_str(), name);
    }
}

#[test]
fn named_owners_preserve_longest_declared_overlap() {
    for (owner, name, expected) in [
        ("alpha", "Token", "alpha.Token"),
        ("alpha", "alpha.Token", "alpha.Token"),
        ("alpha.beta", "beta.Token", "alpha.beta.Token"),
        ("alpha.beta", "gamma.Token", "alpha.beta.gamma.Token"),
    ] {
        assert_eq!(qualify_module_name(owner, name).as_str(), expected);
    }
}

#[test]
fn comparisons_preserve_segment_boundaries_and_empty_segments() {
    for (owner, name, expected) in [
        ("", "", ""),
        ("", "alpha.Token", "alpha.Token"),
        ("alpha", "", "alpha."),
        ("alpha", "alpha", "alpha.alpha"),
        ("alpha.beta", "eta.Token", "alpha.beta.eta.Token"),
        ("alpha.bet", "beta.Token", "alpha.bet.beta.Token"),
        ("a.b.a.b", "a.b.x", "a.b.a.b.x"),
        ("a.b.a.b", "a.b.a.b.x", "a.b.a.b.x"),
        ("a.b.c", "b.c", "a.b.c"),
        ("a.", ".Token", "a..Token"),
        ("a..b", ".b.x", "a..b.x"),
        (".", "..", ".."),
        ("α.世界", "世界.∑", "α.世界.∑"),
        ("α.世界", "界.∑", "α.世界.界.∑"),
    ] {
        assert_eq!(qualify_module_name(owner, name).as_str(), expected);
        assert!(is_qualified_module_name(owner, name, expected));
        assert!(!is_qualified_module_name(
            owner,
            name,
            &format!(".{expected}")
        ));
        assert!(!is_qualified_module_name(
            owner,
            name,
            &format!("{expected}.")
        ));
    }
}

#[test]
fn comparison_preserves_long_utf8_prefixes() {
    for size in [0, 1, 254, 255, 256, 65_534, 65_535, 65_536] {
        let head = "a".repeat(size);
        let owner = format!("{head}.界");
        let expected = format!("{owner}.β");
        assert!(is_qualified_module_name(&owner, "界.β", &expected));
        assert!(!is_qualified_module_name(&owner, "界.β", &owner));
        assert!(!is_qualified_module_name(
            &owner,
            "界.β",
            &format!("{head}界.β")
        ));
    }
}

// Independent reference for the former segment-based join. Comparing only
// the two production APIs would miss a shared error in overlap selection.
fn segment_join(owner: &str, name: &str) -> Text {
    if owner.is_empty() {
        return name.into();
    }
    if name.contains('.') {
        let segments: List<_> = owner.split('.').collect();
        let parts: List<_> = name.split('.').collect();
        for overlap in (1..=segments.len().min(parts.len())).rev() {
            let keep = segments.len() - overlap;
            if segments.as_slice()[keep..] == parts.as_slice()[..overlap] {
                return if keep == 0 {
                    name.into()
                } else {
                    format!("{}.{}", segments.as_slice()[..keep].join("."), name).into()
                };
            }
        }
    }
    format!("{owner}.{name}").into()
}

#[test]
fn qualification_and_comparison_match_segment_join() {
    let segments = ["", "a", "aa", "界"];
    let mut paths = List::<Text>::new();
    for a in segments {
        paths.push(a.into());
        for b in segments {
            paths.push(format!("{a}.{b}").into());
            for c in segments {
                paths.push(format!("{a}.{b}.{c}").into());
            }
        }
    }
    let mut scratch = Text::with_capacity(96);
    let capacity = scratch.capacity();
    for owner in &paths {
        for name in &paths {
            let expected = segment_join(owner, name);
            assert_eq!(qualify_module_name(owner, name), expected);
            qualify_module_name_into(owner, name, &mut scratch);
            assert_eq!(scratch, expected);
            assert_eq!(scratch.capacity(), capacity);
            let plain = format!("{owner}.{name}");
            for candidate in [expected.as_str(), owner.as_str(), name.as_str(), &plain, ""] {
                assert_eq!(
                    is_qualified_module_name(owner, name, candidate),
                    candidate == expected.as_str(),
                    "owner={owner:?}, name={name:?}, candidate={candidate:?}",
                );
            }
        }
    }
}
