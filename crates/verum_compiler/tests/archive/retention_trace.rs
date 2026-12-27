//! Keep-wave tests against decoded VBC. The trace must describe the same
//! closure with and without observation, including shared bodies and cycles.
use super::*;
use serde_json::{Value, json};
use verum_vbc::instruction::{Reg, RegRange};
use verum_vbc::module::{FunctionDescriptor, FunctionId};
use verum_vbc::types::{FieldDescriptor, ProtocolId, ProtocolImpl, TypeDescriptor};

fn fixture(lifetime_first: bool) -> VbcModule {
    let mut m = VbcModule::new("sample".to_owned());
    for name in [
        "__tls_init_sample",
        "Widget.release",
        "deep.label.Widget.copy",
        "destroy_child",
        "clone_child",
        "slot",
        "blanket",
        "callback",
        "Widget.make",
        "elsewhere.Widgets.make",
        "Child.unrequested",
    ] {
        let mut f = FunctionDescriptor::new(m.strings.intern(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.instructions = Some(vec![Instruction::RetV]);
        m.functions.push(f);
    }
    let slot = |id| ProtocolImpl {
        source_implementation: None,
        protocol: ProtocolId(903),
        methods: vec![id],
        application: None,
        associated_types: Default::default(),
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    };
    for (id, name, child, drop) in [(901, "Widget", 902, 1), (902, "Child", 901, 3)] {
        let mut ty = TypeDescriptor {
            id: TypeId(id),
            name: m.strings.intern(name),
            drop_fn: Some(drop),
            clone_fn: Some(drop + 1),
            ..Default::default()
        };
        ty.fields.push(FieldDescriptor {
            type_ref: TypeRef::Concrete(TypeId(child)),
            ..Default::default()
        });
        if id == 901 {
            ty.protocols.push(slot(5));
            ty.blanket_implementations.push(slot(6));
        }
        m.types.push(ty);
    }
    let mut body = vec![
        Instruction::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId(901)),
        },
        Instruction::New {
            dst: Reg(0),
            type_id: 901,
            field_count: 1,
        },
    ];
    if !lifetime_first {
        body.reverse();
    }
    body.push(Instruction::New {
        dst: Reg(0),
        type_id: 901,
        field_count: 1,
    });
    body.push(Instruction::NewClosure {
        dst: Reg(0),
        func_id: 7,
        captures: Default::default(),
        owns_captures: false,
        capture_types: None,
        lexical_types: Default::default(),
    });
    body.push(Instruction::BindMethodReceiver {
        type_ref: TypeRef::Concrete(TypeId(901)),
    });
    body.push(Instruction::CallM {
        dst: Reg(0),
        receiver: Reg(1),
        method_id: m.strings.intern("make").0,
        args: RegRange::new(Reg(0), 0),
    });
    body.push(Instruction::RetV);
    m.functions[0].instructions = Some(body);
    m
}

fn rows(dir: &std::path::Path) -> List<Value> {
    let files: List<_> = dir.read_dir().unwrap().map(|p| p.unwrap().path()).collect();
    assert_eq!(files.len(), 1);
    std::fs::read_to_string(&files[0])
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn trace_reconciles_independent_reasons_without_changing_the_closure() {
    for lifetime_first in [true, false] {
        let decoded = [("sample".to_owned(), fixture(lifetime_first))];
        let mut index = RetentionIndex::new(1);
        index.append(&decoded);
        let dir = tempfile::tempdir().unwrap();
        let run = |probe| {
            compute_merge_keep_sets_with_graph(
                probe,
                &index,
                &HashMap::new(),
                &HashSet::new(),
                &HashSet::new(),
                &mut RequiredArchiveOwners::default(),
                false,
                None,
                &mut Bodies::new((1, 0)),
            )
            .unwrap()
        };
        let plain = run(None);
        let traced = run(Some(
            retention_trace::Probe::open(dir.path(), "fixture").unwrap(),
        ));
        assert_eq!(plain, traced);
        // The recursive field requires glue only. A same-suffix method on
        // Widgets is not a dispatch candidate of the concrete Widget call.
        assert_eq!(traced["sample"], (0..=8).collect::<HashSet<_>>());
        let records = rows(dir.path());
        assert_eq!(records[0][0], "keep/1");
        assert_eq!(
            records.last().unwrap(),
            &json!(["end", records.len() - 1, 9])
        );
        let count = |tag: &str| {
            records
                .iter()
                .filter(|row| row[0] == "edge" && row[3] == tag)
                .count()
        };
        assert_eq!(count("construct.surface"), 2);
        assert_eq!(count("receiver.surface"), 1);
        assert_eq!(count("component"), 2);
        assert_eq!(count("life.drop"), 2);
        assert_eq!(count("life.clone"), 2);
        assert_eq!(count("surface.protocol"), 1);
        assert_eq!(count("surface.blanket"), 1);
        assert_eq!(count("method.concrete"), 1);
        assert!(
            records
                .iter()
                .any(|r| r[3] == "direct.local" && r[4] == json!([7, "Closure"]))
        );
        assert!(
            records
                .iter()
                .any(|r| r[3] == "surface.name" && r[2] == json!({"F":[0,8]}))
        );
        let mut admitted = HashSet::new();
        for (i, r) in records.iter().enumerate() {
            if r[0] == "admit" {
                assert!(admitted.insert(r[2].as_u64().unwrap() as u32));
                assert_eq!(records[i - 1][2], json!({"F":[0,r[2]]}));
            }
        }
        assert_eq!(admitted, traced["sample"]);
    }
}

#[test]
fn failed_body_validation_never_produces_a_complete_trace() {
    let mut m = fixture(true);
    m.functions[7].instructions = None;
    m.functions[7].bytecode_length = 1;
    let decoded = [("sample".to_owned(), m)];
    let mut index = RetentionIndex::new(1);
    index.append(&decoded);
    let dir = tempfile::tempdir().unwrap();
    let result = compute_merge_keep_sets_with_graph(
        Some(retention_trace::Probe::open(dir.path(), "fixture").unwrap()),
        &index,
        &HashMap::new(),
        &HashSet::new(),
        &HashSet::new(),
        &mut RequiredArchiveOwners::default(),
        false,
        None,
        &mut Bodies::new((1, 0)),
    );
    assert!(matches!(result, Err(CtxLoadError::ModuleDecode { .. })));
    assert!(rows(dir.path()).iter().all(|row| row[0] != "end"));
}
