//! Replay the private producer proof against changes at final relocation.
use super::*;
use crate::codegen::ItemFailurePolicy;

#[path = "../support/selected_stdlib.rs"]
mod selected_stdlib;

#[path = "private_scalar_step.rs"]
mod private_scalar_step;

#[cfg(feature = "heap_census")]
#[path = "step_ownership.rs"]
mod step_ownership;

fn compile_walk(source_map: bool) -> (VbcCodegen, VbcModule) {
    // The consumer sorts before its callees in the canonical writer.
    let source = r#"module caller;
        fn walk() -> Int { for i in 1..1 { return 7; } 0 }
        fn delayed() { defer { for j in 1..1 {} } }
        fn shifted() { let offset = 1; defer { for j in 1..1 {} } }
    "#;
    let iterator = selected_stdlib::source_unit(
        "base/iterator.vr",
        "Iterator Iterator#next IntoIterator IntoIterator#into_iter Range \
         Iterator@Range<Int>.next IntoIterator@Range<Int>.into_iter",
        0,
    );
    let maybe = selected_stdlib::nominal_declaration("base/maybe.vr", "Maybe", 1);
    let caller = verum_fast_parser::FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(100))
        .unwrap();
    let units = [&iterator, &maybe, &caller];
    let mut cg = VbcCodegen::new();
    cg.config.source_map = source_map;
    cg.initialize();
    cg.collect_unit_declarations(&units).unwrap();
    cg.resolve_pending_imports();
    cg.compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let module = cg.finalize_module().unwrap();
    (cg, module)
}

#[test]
fn only_an_unobserved_temporary_can_replace_call_staging() {
    for source_map in [false, true] {
        let (mut cg, image) = compile_walk(source_map);
        let index = image.find_function_by_name("caller.walk").unwrap().0 as usize;
        let caller = &cg.functions[index];
        let site = &cg.cursor_sites[&caller.descriptor.id].sites[0];
        let code = &caller.instructions[site.start..site.entry];
        let [
            producer @ ..,
            Instruction::Call { dst, args, .. },
            Instruction::Mov { .. },
        ] = code
        else {
            panic!("missing call boundary")
        };
        assert_eq!(args.start == *dst, !source_map);
        if source_map {
            assert!(
                matches!(producer.last(), Some(Instruction::Mov { dst: arg, src })
                if *arg == args.start && src == dst)
            );
            continue;
        }

        let method = cg
            .ctx
            .lookup_function_by_id(site.conversion)
            .unwrap()
            .clone();
        cg.ctx.begin_function("guard", &[], None);
        cg.ctx.instructions.extend_from_slice(producer);
        let direct = |cg: &VbcCodegen| cg.direct_record_receiver(&method, &[*dst], 0);
        assert_eq!(direct(&cg), Some(*dst));
        for op in [
            Instruction::Mov {
                dst: site.owner,
                src: *dst,
            },
            Instruction::Ref {
                dst: site.owner,
                src: *dst,
            },
            Instruction::TryBegin { handler_offset: 1 },
            Instruction::LoadTrue { dst: *dst },
        ] {
            cg.ctx.instructions.push(op);
            assert_eq!(direct(&cg), None);
            cg.ctx.instructions.pop();
        }
        cg.ctx.define_label("another_entry");
        assert_eq!(direct(&cg), None);
        cg.ctx.begin_function("guard", &[], None);
        cg.ctx.instructions.extend_from_slice(producer);
        cg.ctx.registers.pin_referent(*dst);
        assert_eq!(direct(&cg), None);
    }
}

#[test]
fn only_the_selected_linked_step_can_authorize_retirement() {
    let (mut cg, mut module) = compile_walk(false);
    let index_of = |name| module.find_function_by_name(name).unwrap().0 as usize;
    for name in ["caller.delayed", "caller.shifted"] {
        let deferred = &cg.functions[index_of(name)];
        assert!(
            deferred
                .instructions
                .iter()
                .any(|op| matches!(op, Instruction::CallM { .. }))
        );
        assert!(!cg.cursor_sites.contains_key(&deferred.descriptor.id));
    }
    let index = index_of("caller.walk");
    let caller = &cg.functions[index];
    let sites = &cg.cursor_sites[&caller.descriptor.id];
    let [site] = sites.sites.as_slice() else {
        panic!("one cursor")
    };
    let local = |id| {
        FunctionId(
            cg.functions
                .iter()
                .position(|body| body.descriptor.id == id)
                .unwrap() as u32,
        )
    };
    let conversion = local(site.conversion);
    let step = local(site.step);
    let authorize =
        |image: &VbcModule, body: &[Instruction]| site.authorize(image, body, conversion, step);
    let mut body = module.functions[index].instructions.clone().unwrap();
    let Instruction::TryBegin { handler_offset } = &body[site.entry] else {
        panic!("handler")
    };
    let end = site
        .entry
        .checked_add_signed(*handler_offset as isize)
        .unwrap();
    for op in &mut body[site.entry..end] {
        if matches!(op, Instruction::DropTyped { src, .. } if *src == site.owner) {
            *op = Instruction::DropRef { src: site.owner };
        }
    }
    assert_eq!(authorize(&module, &body), Some(end));

    // A caller modified after sealing must fail even if its cursor prefix
    // and the entire linked callee set stayed the same.
    module.functions[index].instructions = Some(body.clone());
    let mut stale = caller.clone();
    stale.instructions.push(Instruction::Nop);
    sites.apply(&mut module, &stale, index, |_| {
        panic!("stale site was queried")
    });
    assert_eq!(
        module.functions[index].instructions.as_deref(),
        Some(body.as_slice())
    );

    for selector in ["next", "dyn:foreign.Iterator.next"] {
        let mut wrong = body.clone();
        let Instruction::CallM { method_id, .. } = &mut wrong[site.entry + 2] else {
            panic!("step")
        };
        *method_id = module.intern_string(selector).0;
        assert!(authorize(&module, &wrong).is_none());
    }
    let mut wrong = body.clone();
    let Instruction::CallM { dst, .. } = &mut wrong[site.entry + 2] else {
        panic!("step")
    };
    *dst = site.owner;
    assert!(authorize(&module, &wrong).is_none());
    assert!(
        site.authorize(&module, &body, conversion, conversion)
            .is_none()
    );

    // An unrelated declaration with the same numeric owner and layout has
    // no authority over a standard runtime carrier.
    let owner = module
        .types
        .iter()
        .position(|d| Some(d.id) == site.cursor.base_type_id())
        .unwrap();
    let original = module.types[owner].origin_module;
    let foreign = module.intern_string("foreign.cursor");
    module.types[owner].origin_module = Some(foreign);
    assert!(authorize(&module, &body).is_none());
    module.types[owner].origin_module = original;

    // A retained source ordinal cannot override the actual declaration tag.
    let protocol = module
        .types
        .iter()
        .position(|d| d.id == site.protocol)
        .unwrap();
    let tag = module.types[protocol].variants[0].tag;
    module.types[protocol].variants[0].tag = u32::MAX;
    assert!(authorize(&module, &body).is_none());
    module.types[protocol].variants[0].tag = tag;
    assert_eq!(authorize(&module, &body), Some(end));

    // Retain the original row, then link a competing implementation with
    // the same receiver and spelling. Any-row membership would still pass.
    let mut other = module.get_function(step).unwrap().clone();
    other.id = FunctionId(module.functions.len() as u32);
    let other = module.add_function(other);
    let carrier = &mut module.types[owner];
    let mut competing = carrier
        .protocols
        .iter()
        .find(|row| row.protocol.0 == site.protocol.0)
        .unwrap()
        .clone();
    competing.methods[tag as usize] = other.0;
    carrier.protocols.push(competing);
    assert!(authorize(&module, &body).is_none());

    // A duplicate ID must retain exactly the winning producer's sites.
    let id = stale.descriptor.id;
    cg.set_prefer_existing_functions(true);
    assert!(!cg.push_function_dedup(stale.clone()));
    assert!(cg.cursor_sites.contains_key(&id));
    cg.set_prefer_existing_functions(false);
    assert!(cg.push_function_dedup(stale));
    assert!(!cg.cursor_sites.contains_key(&id));
}
