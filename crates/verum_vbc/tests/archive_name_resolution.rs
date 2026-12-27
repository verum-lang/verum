//! Import the same archive-local numbers through changing mounted and archive
//! bindings. Check the calls after publication, when local IDs are dense again.
#![cfg(feature = "codegen")]

use verum_common::{List, Map};
use verum_vbc::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instruction,
    codegen::{FunctionInfo, FunctionRegistry, VbcCodegen},
    instruction::{Instruction, Reg, RegRange},
    module::XMOD_CALL_ID_BAND_BASE,
    stub_ranges::{STAGE1_BASE, STAGE5_BASE, in_xmod_call_band},
    types::{TypeId, TypeRef},
};

const BAND: u32 = XMOD_CALL_ID_BAND_BASE + 7;

fn binding(id: u32) -> FunctionInfo {
    FunctionInfo {
        id: FunctionId(id),
        ..FunctionInfo::default()
    }
}

// Each member owns function zero. Its external names and strings can disappear
// as soon as the merge returns, well before the consumer is finalized.
fn import(client: &mut VbcCodegen, name: &str, id: u32, calls: &[(u32, &str)]) {
    let mut member = VbcModule::new("fixture".into());
    let mut f = FunctionDescriptor::new(member.intern_string(name));
    f.id = FunctionId(0);
    f.register_count = 1;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.has_source_body = true;
    if calls.is_empty() {
        encode_instruction(
            &Instruction::LoadI {
                dst: Reg(0),
                value: i64::from(id),
            },
            &mut member.bytecode,
        );
    }
    for &(func_id, target) in calls {
        let sid = member.intern_string(target);
        member
            .external_function_names
            .push((FunctionId(func_id), sid));
        encode_instruction(
            &Instruction::Call {
                dst: Reg(0),
                func_id,
                args: RegRange {
                    start: Reg(0),
                    count: 0,
                },
            },
            &mut member.bytecode,
        );
    }
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut member.bytecode);
    f.bytecode_length = member.bytecode.len() as u32;
    member.add_function(f);
    let ids: Map<_, _> = [(0, FunctionId(id))].into_iter().collect();
    assert_eq!(
        client.merge_archive_function_bodies(&member, &ids.into()),
        1,
        "{name}"
    );
}

fn consumer(base: &[(&str, u32)]) -> VbcCodegen {
    let mut client = VbcCodegen::new();
    import(&mut client, "fixture.inherited", 101, &[]);
    import(&mut client, "fixture.mounted", 102, &[]);
    import(&mut client, "fixture.archived", 103, &[]);
    let mut registry = FunctionRegistry::new();
    for &(name, id) in base {
        registry.insert(name.into(), binding(id));
    }
    registry.prepare_shared_base();
    client.import_shared_function_registry(registry.into());
    client
}

fn edges(module: &VbcModule, caller: &str) -> List<u32> {
    let id = module.find_function_by_name(caller).unwrap();
    let body = module
        .get_function(id)
        .unwrap()
        .instructions
        .as_ref()
        .unwrap();
    body.iter()
        .flat_map(|op| op.direct_callable_operands().copied())
        .collect()
}

fn external(module: &VbcModule, id: u32) -> &str {
    let mut rows = module
        .external_function_names
        .iter()
        .filter(|(fid, _)| fid.0 == id);
    let (_, sid) = rows
        .next()
        .expect("the emitted operand must carry its name");
    assert!(rows.next().is_none(), "ambiguous external id {id}");
    module.get_string(*sid).unwrap()
}

#[test]
fn each_merge_sees_the_live_binding_and_keeps_earlier_calls_bound() {
    const NAME: &str = "api.select";
    let mut client = consumer(&[(NAME, 101)]);
    client.record_archive_function_name(NAME, FunctionId(103));
    client.record_archive_function_name(NAME, FunctionId(102));
    // An explicit external spelling wins even over the caller's own local ID.
    let calls = [(0, NAME), (STAGE5_BASE, NAME), (BAND, NAME)];
    import(&mut client, "fixture.first", 201, &calls);
    client.ctx_mut().functions.insert(NAME.into(), binding(102));
    import(&mut client, "fixture.shadow", 202, &calls);
    client.ctx_mut().functions.remove(NAME).unwrap();
    import(&mut client, "fixture.removed", 203, &calls);
    client
        .ctx_mut()
        .functions
        .insert(NAME.into(), binding(STAGE1_BASE));
    import(&mut client, "fixture.pending", 204, &calls);
    client.ctx_mut().functions.insert(NAME.into(), binding(101));
    import(&mut client, "fixture.restored", 205, &calls);

    let image = client.finalize_module_from_state().unwrap();
    for (caller, target) in [
        ("fixture.first", "fixture.inherited"),
        ("fixture.shadow", "fixture.mounted"),
        ("fixture.removed", "fixture.archived"),
        ("fixture.pending", "fixture.archived"),
        ("fixture.restored", "fixture.inherited"),
    ] {
        let target = image.find_function_by_name(target).unwrap();
        assert_eq!(edges(&image, caller).as_slice(), &[target.0; 3], "{caller}");
    }
}

#[test]
fn suffix_ranking_combines_live_names_and_archive_keys_without_bare_matches() {
    let mut client = consumer(&[
        ("a.geom.read", 101),
        ("b.geom.read", 101),
        ("a.deep.geom.write", 101),
        ("z.geom.draw", 101),
        ("Shape.fill", 101),
        ("api.only", 101),
    ]);
    client.ctx_mut().functions.remove("a.geom.read").unwrap();
    client
        .ctx_mut()
        .functions
        .insert("b.geom.read".into(), binding(102));
    for key in [
        "b.geom.read",
        "z.geom.write",
        "a.geom.draw",
        "draw.Shape.fill",
    ] {
        client.record_archive_function_name(key, FunctionId(103));
    }
    import(
        &mut client,
        "fixture.ranked",
        201,
        &[
            (STAGE5_BASE, "geom.read"),            // same key, mounted wins
            (STAGE5_BASE - 1, "geom.write"),       // shortest qualified key wins
            (STAGE5_BASE - 2, "core.geom.draw"),   // lexical tie across sources
            (STAGE1_BASE, "core.draw.Shape.fill"), // most specific stripped key
            (STAGE5_BASE - 3, "only"),             // no suffix search for a bare name
        ],
    );
    let image = client.finalize_module_from_state().unwrap();
    let mounted = image.find_function_by_name("fixture.mounted").unwrap().0;
    let archived = image.find_function_by_name("fixture.archived").unwrap().0;
    let unresolved = STAGE5_BASE - 3;
    assert_eq!(
        edges(&image, "fixture.ranked").as_slice(),
        &[mounted, archived, archived, archived, unresolved]
    );
    assert_eq!(external(&image, unresolved), "only");
}

#[test]
fn stripped_and_ranked_names_survive_without_a_body_or_a_mounted_entry() {
    let mut client = VbcCodegen::new();
    client.record_archive_function_name("Clock.tick", FunctionId(101));
    client.record_archive_function_name("sys.io.flush", FunctionId(102));
    client.record_archive_function_name("alias.tick", FunctionId(101));
    import(
        &mut client,
        "fixture.first",
        201,
        &[
            (STAGE5_BASE, "core.time.Clock.tick"),
            (STAGE5_BASE - 1, "io.flush"),
        ],
    );
    import(
        &mut client,
        "fixture.second",
        202,
        &[(STAGE5_BASE, "alias.tick")],
    );
    let image = client.finalize_module_from_state().unwrap();
    let ids = edges(&image, "fixture.first");
    assert_eq!(ids.len(), 2);
    assert!(ids.iter().copied().all(in_xmod_call_band));
    assert_eq!(external(&image, ids[0]), "Clock.tick");
    assert_eq!(external(&image, ids[1]), "sys.io.flush");
    assert_eq!(edges(&image, "fixture.second").as_slice(), &[ids[0]]);
}

#[test]
fn member_local_band_numbers_do_not_alias_and_repeated_names_share_one_operand() {
    let mut client = VbcCodegen::new();
    import(&mut client, "fixture.one", 201, &[(BAND, "queue.read")]);
    import(
        &mut client,
        "fixture.two",
        202,
        &[(BAND, "queue.write"), (BAND + 1, "queue.read")],
    );
    let image = client.finalize_module_from_state().unwrap();
    let first = edges(&image, "fixture.one");
    let second = edges(&image, "fixture.two");
    assert_eq!(second.len(), 2);
    assert!(second.iter().copied().all(in_xmod_call_band));
    assert_ne!(second[0], second[1]);
    assert_eq!(first.as_slice(), &[second[1]]);
    assert_eq!(external(&image, second[0]), "queue.write");
    assert_eq!(external(&image, second[1]), "queue.read");
}
