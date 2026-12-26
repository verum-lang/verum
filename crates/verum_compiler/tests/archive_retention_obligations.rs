//! T6419. Independently check the explicit obligations of construction-only
//! leaves from retention_report.py --construction-leaves on a final wave.
//! Supply VERUM_TEST_RETENTION_REPORT (one JSON record), VERUM_TEST_RUNTIME_ARCHIVE
//! and VERUM_TEST_LINKED_VBC (uncompressed image) to the ignored test.
//! This measures the frontier. It never changes a keep set. Implicit lookups
//! in backends, reflection and unobserved consumers still require a proof.
use serde::Deserialize;
use std::path::PathBuf;
use verum_common::{List, Map, OrderedMap, Set, Text};
use verum_vbc::module::Constant;
use verum_vbc::{FunctionDescriptor, FunctionId, Instruction, StringId, VbcModule};

#[derive(Deserialize)]
struct Projection {
    schema: Text,
    phase: Text,
    primary: usize,
    keep_all: bool,
    owners: OrderedMap<usize, Text>,
    construction_leaves: List<(usize, u32, Text, u32, u32)>,
}

#[derive(Default)]
struct References {
    slots: Set<u32>,
    direct: Set<u32>,
    selectors: Set<Text>,
}

fn selector(name: &str) -> &str {
    // Match overloads and wrapper fallback by bare member. This only pins
    // additional bodies. Identity checks must still use the full spelling.
    name.rsplit([':', '.'])
        .next()
        .unwrap()
        .split('#')
        .next()
        .unwrap()
}

impl References {
    fn metadata(m: &VbcModule) -> Self {
        let mut refs = Self::default();
        for ty in &m.types {
            refs.slots.extend(ty.drop_fn);
            refs.slots.extend(ty.clone_fn);
            for row in ty.protocols.iter().chain(&ty.blanket_implementations) {
                refs.slots.extend(row.methods.iter().copied());
            }
        }
        for (id, _) in m.global_ctors.iter().chain(&m.global_dtors) {
            refs.slots.insert(id.0);
        }
        for (_, id, _) in &m.mount_aliases {
            refs.slots.insert(id.0);
        }
        for c in &m.constants {
            if let Constant::Function(id) = c {
                refs.slots.insert(id.0);
            }
        }
        for row in &m.function_variants {
            refs.slots.insert(row.function_id.0);
        }
        for row in &m.specializations {
            refs.slots.insert(row.generic_fn.0);
        }
        for row in &m.theorems {
            refs.slots.extend(row.proposition_body.map(|id| id.0));
        }
        for symbol in &m.ffi_symbols {
            refs.slots.extend(symbol.wrapper_fn.map(|id| id.0));
        }
        for id in m
            .resolved_protocol_dispatch
            .values()
            .chain(m.resolved_band_map.values())
        {
            refs.slots.insert(id.0);
        }
        for f in &m.functions {
            if let Some(parent) = f
                .declaration_identity
                .as_ref()
                .and_then(|d| d.lexical_parent)
            {
                refs.slots.insert(parent.0);
            }
        }
        refs
    }

    fn observe(&mut self, m: &VbcModule, insn: &Instruction) {
        self.direct.extend(insn.direct_callable_operands().copied());
        if let Instruction::CallM { method_id, .. } = insn {
            let name = m.get_string(StringId(*method_id)).unwrap();
            assert!(!selector(name).is_empty());
            self.selectors.insert(Text::from(selector(name)));
        }
    }

    fn scan_linked(m: &VbcModule) -> Self {
        let mut refs = Self::metadata(m);
        // Inspect even uncalled bodies. No assumption about which branches
        // ran, or about the configuration used when observing the program.
        let code = m
            .functions
            .iter()
            .map(|f| (f.bytecode_offset, f.bytecode_length))
            .chain(
                m.specializations
                    .iter()
                    .map(|f| (f.bytecode_offset, f.bytecode_length)),
            )
            .chain(
                m.function_variants
                    .iter()
                    .flat_map(|v| &v.variants)
                    .map(|f| (f.bytecode_offset, f.bytecode_length)),
            );
        let mut ranges = List::new();
        for (start, size) in code {
            if size != 0 {
                let end = start.checked_add(size).unwrap();
                ranges.push((start, end));
                let bytes = &m.bytecode[start as usize..end as usize];
                for insn in verum_vbc::bytecode::decode_instructions(bytes).unwrap() {
                    refs.observe(m, &insn);
                }
            }
        }
        ranges.sort_unstable();
        assert!(
            ranges.as_slice().windows(2).all(|r| r[0].1 <= r[1].0),
            "shared code needs range accounting"
        );
        refs
    }
}

fn equal_origin(a: &FunctionDescriptor, b: &FunctionDescriptor) -> bool {
    a.source_definition.is_some()
        && a.source_definition == b.source_definition
        && a.params.len() == b.params.len()
        && a.type_params.len() == b.type_params.len()
        && a.parent_type.is_some()
        && b.parent_type.is_some()
}

// FunctionId, TypeId and StringId are all local to their own module.
fn origin<'a>(m: &'a VbcModule, f: &FunctionDescriptor) -> Option<(&'a str, &'a str, &'a str)> {
    let owner = |id| verum_vbc::module::declaration_origin(&m.name, id, |s| m.get_string(s)).ok();
    let ty = m.get_type(f.parent_type?)?;
    Some((
        owner(f.origin_module)?,
        owner(ty.origin_module)?,
        m.get_string(ty.name)?,
    ))
}

#[test]
fn equal_spelling_cannot_certify_a_different_or_missing_definition() {
    let mut a = FunctionDescriptor::new(StringId(0));
    a.parent_type = Some(verum_vbc::TypeId(7));
    assert!(!equal_origin(&a, &a));
    a.source_definition = Some(verum_vbc::module::SourceDefinitionIdentity {
        version: 1,
        digest: [1; 32],
        implementation_scope: Some([2; 32]),
    });
    let mut b = a.clone();
    b.parent_type = Some(verum_vbc::TypeId(71));
    assert!(equal_origin(&a, &b));
    b.source_definition.as_mut().unwrap().implementation_scope = Some([3; 32]);
    assert!(!equal_origin(&a, &b));
    b.source_definition = a.source_definition;
    b.source_definition.as_mut().unwrap().digest[0] ^= 1;
    assert!(!equal_origin(&a, &b));
}

#[test]
fn observers_include_closures_aliases_slots_and_overloaded_members() {
    use verum_vbc::{ProtocolId, Reg, RegRange, TypeDescriptor, types::ProtocolImpl};
    let mut m = VbcModule::new("sample".into());
    let mut ty = TypeDescriptor {
        drop_fn: Some(1),
        clone_fn: Some(2),
        ..Default::default()
    };
    let slot = |id| ProtocolImpl {
        source_implementation: None,
        protocol: ProtocolId(90),
        methods: [id].into(),
        application: None,
        associated_types: Default::default(),
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    };
    ty.protocols.push(slot(3));
    ty.blanket_implementations.push(slot(4));
    m.types.push(ty);
    m.global_ctors.push((FunctionId(5), 0));
    m.global_dtors.push((FunctionId(6), 0));
    m.mount_aliases
        .push((StringId(2), FunctionId(7), StringId(3)));
    m.constants.push(Constant::Function(FunctionId(8)));
    let mut refs = References::metadata(&m);
    assert!((1..=8).all(|id| refs.slots.contains(&id)));
    assert!(!refs.slots.contains(&9));
    refs.observe(
        &m,
        &Instruction::NewClosure {
            dst: Reg(0),
            func_id: 9,
            captures: Default::default(),
            owns_captures: false,
            capture_types: None,
            lexical_types: Default::default(),
        },
    );
    assert!(refs.direct.contains(&9));
    let method_id = m.strings.intern("dyn:project.Protocol.visit#1").0;
    refs.observe(
        &m,
        &Instruction::CallM {
            dst: Reg(0),
            receiver: Reg(1),
            method_id,
            args: RegRange::new(Reg(0), 0),
        },
    );
    assert!(
        refs.selectors
            .contains_borrowed(selector("archive.Box.visit"))
    );
    assert!(
        !refs
            .selectors
            .contains_borrowed(selector("archive.Box.visit_all"))
    );
}

fn file(key: &str) -> PathBuf {
    std::env::var_os(key).expect(key).into()
}

#[test]
#[ignore = "requires the matching archive, linked VBC and final owner wave"]
fn construction_obligations() {
    let report: Projection =
        serde_json::from_slice(&std::fs::read(file("VERUM_TEST_RETENTION_REPORT")).unwrap())
            .unwrap();
    assert_eq!(report.schema.as_str(), "keep/1");
    assert_eq!(report.phase.as_str(), "primary");
    assert!(!report.keep_all && report.primary <= report.owners.len());
    let archive =
        verum_vbc::archive::read_archive_from_file(&file("VERUM_TEST_RUNTIME_ARCHIVE")).unwrap();
    let linked = verum_vbc::deserialize::deserialize_module_validated(
        &std::fs::read(file("VERUM_TEST_LINKED_VBC")).unwrap(),
    )
    .unwrap();
    let refs = References::scan_linked(&linked);
    let mut by_name = Map::new();
    for f in &linked.functions {
        let name = linked.get_string(f.name).unwrap();
        by_name
            .entry(name)
            .and_modify(|target| *target = None)
            .or_insert(Some(f));
    }
    let mut counts = OrderedMap::<Text, usize>::new();
    let mut frontier = List::new();
    let mut seen = Set::new();
    let mut bytes = 0u64;
    let mut unique_owners = Set::new();
    for (&entry, owner) in &report.owners {
        assert!(entry < report.owners.len() && unique_owners.insert(owner));
        let mut rows = report
            .construction_leaves
            .iter()
            .filter(|r| r.0 == entry)
            .peekable();
        if rows.peek().is_none() {
            continue;
        }
        assert!(entry < report.primary);
        let m = archive.load_module(owner.as_str()).unwrap();
        let archive_refs = References::metadata(&m);
        for (_, raw, name, size, parent) in rows {
            assert!(seen.insert((entry, *raw)));
            let original = m.get_function(FunctionId(*raw)).unwrap();
            assert_eq!(original.id.0, *raw);
            assert_eq!(original.parent_type.unwrap().0, *parent);
            assert_eq!(original.bytecode_length, *size);
            assert_eq!(m.get_string(original.name), Some(name.as_str()));
            let Some(Some(f)) = by_name.get(&name.as_str()) else {
                *counts.entry(Text::from("ambiguous or absent")).or_default() += 1;
                continue;
            };
            let category = if !equal_origin(original, f) {
                "missing or changed definition"
            } else if origin(&m, original).is_none_or(|key| Some(key) != origin(&linked, f)) {
                "missing or changed owner"
            } else if archive_refs.slots.contains(raw) {
                "archive metadata"
            } else if refs.slots.contains(&f.id.0) {
                "linked metadata"
            } else if refs.direct.contains(&f.id.0) {
                "operand"
            } else if refs.selectors.contains_borrowed(selector(name.as_str())) {
                "selector"
            } else {
                bytes += u64::from(f.bytecode_length);
                frontier.push(f.id.0);
                "implicit proof required"
            };
            *counts.entry(Text::from(category)).or_default() += 1;
        }
    }
    assert_eq!(seen.len(), report.construction_leaves.len());
    assert_eq!(seen.len(), counts.values().sum::<usize>());
    frontier.sort_unstable();
    assert!(frontier.as_slice().windows(2).all(|w| w[0] != w[1]));
    println!(
        "{}",
        serde_json::json!({"classes":counts,"code_bytes":bytes,"linked_ids":frontier})
    );
}
