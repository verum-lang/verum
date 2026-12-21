//! A linked Heap must share its constructor, payload representation and destructor.
#![cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;

use verum_ast::{FileId, ItemKind, decl::ImplItemKind};
use verum_common::List;
use verum_fast_parser::FastParser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn heap_program(client: &str) -> verum_vbc::VbcModule {
    ownership_program(client, false)
}

fn ownership_program(client: &str, shared: bool) -> verum_vbc::VbcModule {
    let parser = FastParser::new();
    let mut inputs = List::new();
    // Mounts and complete selected function bodies retain their source ownership.
    let files: &[(&str, &[&str])] = &[
        (
            include_str!("../../../core/base/memory.vr"),
            if shared {
                &[
                    "Shared",
                    "SharedInner",
                    "new",
                    "try_new",
                    "strong_count",
                    "borrow",
                    "try_unwrap",
                    "drop",
                    "release_shared_allocation",
                    "clone",
                ]
            } else {
                &[
                    "Heap",
                    "new",
                    "try_new",
                    "new_default",
                    "default",
                    "validate_cbgr",
                    "as_ref",
                    "as_mut",
                    "drop",
                    "from_raw",
                    "into_raw",
                    "into_inner",
                    "leak",
                    "header_generation",
                    "current_epoch",
                    "is_valid",
                    "GEN_OFFSET",
                    "EPOCH_CAPS_OFFSET",
                ]
            },
        ),
        (
            include_str!("../../../core/base/protocols.vr"),
            &["Drop", "Default", "Clone"],
        ),
        (include_str!("../../../core/base/result.vr"), &["Result"]),
        (
            include_str!("../../../core/mem/allocator.vr"),
            &["AllocError", "message", "cbgr_alloc", "cbgr_dealloc"],
        ),
        (
            include_str!("../../../core/mem/header.vr"),
            &["HEADER_SIZE", "GEN_OFFSET", "EPOCH_CAPS_OFFSET"],
        ),
        (
            include_str!("../../../core/mem/hazard.vr"),
            &[
                "HAZARD_POINTERS_PER_THREAD",
                "MAX_THREADS",
                "WORD_BYTES",
                "ROW_BYTES",
                "TABLE",
                "RETIRED_HEAD",
                "RETIRED_COUNT",
                "current_table",
                "hazard_domain_active",
                "is_hazard_protected",
                "noop_retired_drop",
                "RetiredNode",
                "enqueue",
                "retire_cbgr_raw",
                "retire_cbgr_with_drop",
            ],
        ),
        (
            include_str!("../../../core/intrinsics/atomic.vr"),
            &[
                "atomic_load_u32",
                "ORDERING_ACQUIRE",
                "atomic_cas_u32",
                "atomic_fetch_sub_u32",
                "fence_order",
                "atomic_fence",
                "MemoryOrder",
                "ORDERING_RELAXED",
                "ORDERING_RELEASE",
                "ORDERING_ACQ_REL",
                "ORDERING_SEQ_CST",
                "atomic_load_u64",
                "atomic_cas_u64",
                "atomic_fetch_add_u64",
            ],
        ),
        (
            include_str!("../../../core/intrinsics/runtime/cbgr.vr"),
            &["cbgr_allocate", "cbgr_deallocate", "cbgr_invalidate"],
        ),
        (
            include_str!("../../../core/intrinsics/memory.vr"),
            &["forget"],
        ),
    ];
    for (source, names) in files {
        let mut unit = parser
            .parse_module_str(source, FileId::new(inputs.len() as u32))
            .unwrap();
        unit.items.retain_mut(|item| match &mut item.kind {
            ItemKind::Module(owner) => owner.items.is_none(),
            ItemKind::Mount(_) => true,
            ItemKind::Const(item) => names.contains(&item.name.as_str()),
            ItemKind::Static(item) => names.contains(&item.name.as_str()),
            ItemKind::Type(item) => names.contains(&item.name.as_str()),
            ItemKind::Protocol(item) => names.contains(&item.name.as_str()),
            ItemKind::Function(item) => names.contains(&item.name.as_str()),
            ItemKind::Impl(implementation) => {
                use verum_ast::{TypeKind, decl::ImplKind};
                let target = match &implementation.kind {
                    ImplKind::Inherent(target)
                    | ImplKind::Protocol {
                        for_type: target, ..
                    } => target,
                };
                let target = if let TypeKind::Generic { base, .. } = &target.kind {
                    base.as_ref()
                } else {
                    target
                };
                let TypeKind::Path(path) = &target.kind else {
                    return false;
                };
                if !path
                    .as_ident()
                    .is_some_and(|name| names.contains(&name.as_str()))
                {
                    return false;
                }
                implementation.items.retain(|item| {
                    matches!(&item.kind,
                    ImplItemKind::Function(method) if names.contains(&method.name.as_str()))
                });
                !implementation.items.is_empty()
            }
            _ => false,
        });
        inputs.push(unit);
    }
    inputs.push(
        parser
            .parse_module_str(client, FileId::new(inputs.len() as u32))
            .unwrap(),
    );
    let units = inputs.iter().collect::<List<_>>();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new(""));
    compiler.initialize();
    compiler.collect_unit_declarations(&units).unwrap();
    compiler.resolve_pending_imports();
    compiler
        .compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = compiler.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}

#[test]
fn actual_heap_moves_and_borrows_its_declared_payload_in_both_tiers() {
    let source = heap_program(
        r#"
        module owning_heap;
        mount core.base.memory.Heap;
        mount core.base.protocols.Drop;
        mount core.base.result.Result;
        static mut RELEASED: Int = 0;
        type affine Ticket is { count: Int };
        implement Drop for Ticket {
            fn drop(&mut self) { unsafe { RELEASED = RELEASED + self.count; } }
        }
        type Record is { number: Int };
        fn wide_is(value: &Int128, expected: Int128) -> Bool { *value == expected }
        fn main() -> Int {
            let wide: Int128 = (1_i128 << 90_i128) + 13_i128;
            let big: Heap<Int128> = Heap.new(wide);
            if !wide_is(big.as_ref(), wide) { return 1; }
            let mut small: Heap<Byte> = Heap.new(23_u8);
            *small.as_mut() = 240_u8;
            if *small != 240_u8 { return 2; }
            let floating = Heap.new(-13.75);
            if *floating != -13.75 { return 3; }
            let record = match Heap.try_new(Record { number: 19 }) {
                Result.Ok(owner) => owner,
                _ => return 4,
            };
            let ptr = record.into_raw();
            let restored: Heap<Record> = unsafe { Heap.from_raw(ptr) };
            if restored.number != 19 { return 5; }
            let original = Heap.new(Record { number: 41 });
            let borrow = original.leak();
            if borrow.number != 41 { return 7; }
            borrow.number = 61;
            if borrow.number != 61 { return 8; }
            {
                let ticket = Heap.new(Ticket { count: 73 });
                if ticket.as_ref().count != 73 || unsafe { RELEASED } != 0 { return 6; }
            }
            unsafe { RELEASED }
        }
    "#,
    );
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [source, wire.clone()] {
        let main = image.find_function_by_name("owning_heap.main").unwrap();
        let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}

#[test]
fn heap_drops_a_payload_instantiated_with_unit_once() {
    let source = heap_program(r#"
        module unit_payload;
        mount core.base.memory.Heap;
        mount core.base.protocols.Drop;
        static mut RELEASED: Int = 0;
        type affine Ticket<T> is { value: T, count: Int };
        implement<T> Drop for Ticket<T> {
            fn drop(&mut self) { unsafe { RELEASED = RELEASED + self.count; } }
        }
        fn main() -> Int {
            {
                let ticket: Heap<Ticket<()>> = Heap.new(Ticket { value: (), count: 37 });
                if ticket.as_ref().count != 37 || unsafe { RELEASED } != 0 { return 1; }
            }
            if unsafe { RELEASED } != 37 { return 2; }
            {
                let ticket: Heap<Ticket<()>> = Heap.new(Ticket { value: (), count: 36 });
                if ticket.as_ref().count != 36 || unsafe { RELEASED } != 37 { return 3; }
            }
            unsafe { RELEASED }
        }
    "#);
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [source, wire.clone()] {
        let main = image.find_function_by_name("unit_payload.main").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}

#[test]
fn raw_transfers_preserve_the_source_heap_initializer() {
    let source = heap_program(r#"
        module initialized;
        mount core.base.memory.Heap;
        mount core.mem.allocator.cbgr_dealloc;
        fn issue() -> &unsafe mut Int { Heap.new(37).into_raw() }
        fn fill(ptr: &unsafe mut Int, number: Int) {
            unsafe { @intrinsic("heap_slot_init", ptr, number); }
        }
        fn shared(ptr: &unsafe Int) -> Int { unsafe { *@intrinsic("heap_slot_ref", ptr) } }
        fn take(ptr: &unsafe mut Int) -> Int { unsafe { @intrinsic("heap_slot_take", ptr) } }
        fn wrong(ptr: &unsafe mut UInt64) -> UInt64 { unsafe { @intrinsic("heap_slot_take", ptr) } }
        fn resize(ptr: &unsafe mut Int, size: Int) -> Int {
            unsafe { @intrinsic("cbgr_realloc_user", ptr as Int, size) }
        }
        unsafe fn retire(ptr: &unsafe mut Int) { let _ = cbgr_dealloc(ptr as &unsafe Byte); }
    "#);
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [source, wire] {
        let id = |name: &str| image.find_function_by_name(&format!("initialized.{name}")).unwrap();
        let (issue, fill, shared, take, wrong, resize, retire) =
            (id("issue"), id("fill"), id("shared"), id("take"), id("wrong"), id("resize"), id("retire"));
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let ptr = vm.execute_function(issue).unwrap();
        let new_value = verum_vbc::Value::from_i64(73);
        let error = vm.call(fill, &[ptr, new_value]).unwrap_err();
        assert!(error.to_string().contains("already contains"), "{error}");
        assert_eq!(vm.call(resize, &[ptr, verum_vbc::Value::from_i64(4)]).unwrap().try_as_i64(), Some(0));
        let moved = vm.call(resize, &[ptr, verum_vbc::Value::from_i64(32)]).unwrap();
        assert!(moved.try_as_i64().is_some_and(|address| address != 0));
        assert!(vm.call(shared, &[ptr]).is_err());
        let ptr = moved;
        let error = vm.call(wrong, &[ptr]).unwrap_err();
        assert!(error.to_string().contains("differs from the allocating constructor"), "{error}");
        assert_eq!(vm.call(shared, &[ptr]).unwrap().try_as_i64(), Some(37));
        assert_eq!(vm.call(take, &[ptr]).unwrap().try_as_i64(), Some(37));
        for access in [shared, take] {
            let error = vm.call(access, &[ptr]).unwrap_err();
            assert!(error.to_string().contains("already transferred"), "{error}");
        }
        vm.call(fill, &[ptr, new_value]).unwrap();
        assert_eq!(vm.call(take, &[ptr]).unwrap(), new_value);
        vm.call(retire, &[ptr]).unwrap();
        let error = vm.call(shared, &[ptr]).unwrap_err();
        assert!(error.to_string().contains("complete live allocation"), "{error}");
    }
}

#[test]
fn a_foreign_heap_constructor_retains_its_source_declaration() {
    source_image::run(
        r#"
        module separate;
        type Heap<T> is { tag: Int, payload: T };
        implement<T> Heap<T> {
            fn new(payload: T) -> Heap<T> { Heap { tag: 36, payload: payload } }
        }
        fn main() -> Int {
            let foreign = Heap.new(37);
            foreign.tag + foreign.payload
        }
    "#,
    );
}

#[test]
fn heap_default_and_static_protocol_methods_use_the_selected_implementation() {
    let module = heap_program(
        r#"
        module static_identities;
        mount core.base.memory.Heap;
        mount core.base.protocols.Default;
        type Values is protocol { fn zero() -> Self; fn one() -> Self; };
        type Alternate is protocol { fn zero() -> Self; };
        type Mark is { number: Int };
        type Other is { number: Int };
        implement Default for Mark { fn default() -> Mark { Mark { number: 11 } } }
        implement Default for Other { fn default() -> Other { Other { number: 59 } } }
        implement Values for Mark {
            fn zero() -> Mark { Mark { number: 23 } }
            fn one() -> Mark { Mark { number: 39 } }
        }
        implement Alternate for Mark { fn zero() -> Mark { Mark { number: 83 } } }
        implement Values for Other {
            fn zero() -> Other { Other { number: 7 } }
            fn one() -> Other { Other { number: 5 } }
        }
        fn initial<T: Default>() -> T { T.default() }
        fn zero<T: Values>() -> T { T.zero() }
        fn one<T: Values>() -> T { T.one() }
        fn alternate<T: Alternate>() -> T { T.zero() }
        fn main() -> Int {
            let a: Mark = initial();
            let b: Mark = zero();
            let c: Mark = one();
            let x: Other = initial();
            let y: Other = zero();
            let z: Other = one();
            let fourth: Mark = alternate();
            if fourth.number != 83 { return 3; }
            let boxed: Heap<Mark> = Heap.new_default();
            let other: Heap<Other> = Heap.default();
            if boxed.number != 11 || other.number != 59 { return 1; }
            if x.number != 59 || y.number != 7 || z.number != 5 { return 2; }
            a.number + b.number + c.number
        }
    "#,
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, wire.clone()] {
        let main = image
            .find_function_by_name("static_identities.main")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}

#[test]
fn entering_a_generic_static_call_without_its_type_argument_fails_in_both_tiers() {
    use verum_vbc::{
        Instruction,
        bytecode::{decode_instructions, encode_instructions},
    };
    let mut wire = source_image::module(
        r#"
        module missing;
        type Make is protocol { fn default() -> Self; };
        type Mark is { value: Int };
        implement Make for Mark { fn default() -> Mark { Mark { value: 73 } } }
        fn produce<T: Make>() -> Int { let marker: T = T.default(); 73 }
        fn main() -> Int { produce<Mark>() }
    "#,
    );
    let main = wire.find_function_by_name("missing.main").unwrap();
    let entry = &mut wire.functions[main.0 as usize];
    let start = entry.bytecode_offset as usize;
    let body = &wire.bytecode[start..start + entry.bytecode_length as usize];
    let mut instructions = decode_instructions(body).unwrap();
    let mut removed = 0;
    for instruction in &mut instructions {
        if let Instruction::CallG {
            dst, func_id, args, ..
        } = instruction
        {
            *instruction = Instruction::Call {
                dst: *dst,
                func_id: *func_id,
                args: *args,
            };
            removed += 1;
        }
    }
    assert_eq!(removed, 1);
    let mut bytes = Vec::new();
    encode_instructions(&instructions, &mut bytes);
    entry.bytecode_offset = wire.bytecode.len() as u32;
    entry.bytecode_length = bytes.len() as u32;
    wire.bytecode.extend_from_slice(&bytes);

    let mut vm = Interpreter::try_new_validated(std::sync::Arc::new(wire.clone())).unwrap();
    let error = vm.execute_function(main).unwrap_err();
    assert!(error.to_string().contains("witness"), "{error}");
    let run = source_image::execute_module(wire, |_| {});
    assert!(!run.status.success());
    let stderr = verum_common::Text::from_utf8_lossy(&run.stderr);
    assert!(stderr.contains("concrete type witness"), "{stderr}");
}

#[test]
fn owned_slots_require_the_declared_raw_place_and_an_exact_encoding() {
    use verum_vbc::{
        Instruction,
        bytecode::{decode_instructions, encode_instructions},
        instruction::{HeapSlotAction, Reg},
        types::{TypeId, TypeRef},
    };
    for (body, reason) in [
        (r#"fn read(p: &unsafe mut Int) -> Int { @intrinsic("heap_slot_take", p) }"#, "requires unsafe"),
        (r#"fn read(p: Int) -> Int { unsafe { @intrinsic("heap_slot_take", p) } }"#, "raw pointee"),
        (r#"fn read(p: &unsafe Int) -> Int { unsafe { @intrinsic("heap_slot_take", p) } }"#, "raw pointee"),
        (r#"fn write(p: &unsafe mut Int) { unsafe { @intrinsic("heap_slot_init", p, true); } }"#, "initializer must have"),
    ] {
        let ast = verum_fast_parser::Parser::new(body).parse_module().unwrap();
        let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
        assert!(error.to_string().contains(reason), "{body}: {error}");
    }
    for action in [
        HeapSlotAction::Take, HeapSlotAction::Init(Reg(513)),
        HeapSlotAction::Borrow { mutable: false }, HeapSlotAction::Borrow { mutable: true },
    ] {
        let instruction = Instruction::HeapSlot {
            dst: Reg(128),
            address: Reg(256),
            action,
            type_ref: TypeRef::Concrete(TypeId::U128),
        };
        let mut bytes = Vec::new();
        encode_instructions(std::slice::from_ref(&instruction), &mut bytes);
        assert_eq!(decode_instructions(&bytes).unwrap(), vec![instruction]);
        let mut trailing = bytes.clone();
        trailing[2] += 1;
        trailing.push(0);
        assert!(decode_instructions(&trailing).is_err());
        bytes.pop();
        assert!(decode_instructions(&bytes).is_err());
    }
}

#[test]
fn open_static_methods_bind_their_protocol_and_receiver_in_native_code() {
    source_image::run(include_str!(
        "../../verum_vbc/tests/fixtures/open_static_implementation.vr"
    ));
}

#[test]
fn erased_heap_calls_the_issuing_payload_destructor() {
    let source = heap_program(include_str!("fixtures/erased_heap_destruction.vr"));
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [source, wire.clone()] {
        let main = image.find_function_by_name("heap_owner_probe.main").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}

#[test]
fn an_initialized_native_heap_survives_relocation_and_refuses_a_truncated_extent() {
    let module = heap_program(
        r#"
        module transferred;
        mount core.base.memory.Heap;
        fn main() -> Int {
            let original = Heap.new(73).into_raw();
            let empty = unsafe { @intrinsic("cbgr_realloc_user", original as Int, 0) };
            if empty != 0 { return 6; }
            let shortened = unsafe { @intrinsic("cbgr_realloc_user", original as Int, 4) };
            if shortened != 0 { return 7; }
            let address = unsafe { @intrinsic("cbgr_realloc_user", original as Int, 80) };
            if address == 0 { return 8; }
            let owner: Heap<Int> = unsafe { Heap.from_raw(address as &unsafe mut Int) };
            owner.into_inner()
        }
    "#,
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn native_heap_access_checks_the_issuing_type_extent_and_liveness() {
    for (name, body) in [
        (
            "wrong_type",
            r#"let p = Heap.new(37).into_raw();
            unsafe { @intrinsic("heap_slot_drop", p as &unsafe mut UInt64); }"#,
        ),
        (
            "twice",
            r#"let p = Heap.new(37).into_raw();
            unsafe { @intrinsic("heap_slot_drop", p); @intrinsic("heap_slot_drop", p); }"#,
        ),
        (
            "retired",
            r#"let p = Heap.new(37).into_raw();
            let owner: Heap<Int> = unsafe { Heap.from_raw(p) };
            let value = owner.into_inner();
            if value != 37 { return 9; }
            unsafe { @intrinsic("heap_slot_drop", p); }"#,
        ),
    ] {
        let client =
            format!("module {name}; mount core.base.memory.Heap; fn main() -> Int {{ {body} 73 }}");
        let module = heap_program(&client);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let refused = source_image::execute_module(wire, |_| {});
        let message = verum_common::Text::from_utf8_lossy(&refused.stderr);
        assert!(
            message
                .contains("Heap requires a live allocation and its matching initialized element"),
            "{name}: {:?} {message}",
            refused.status
        );
    }
}

#[test]
fn shared_last_release_dispatches_the_concrete_destructor_after_erasure() {
    let source = ownership_program(include_str!("fixtures/erased_shared_destruction.vr"), true);
    let mut bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let old = verum_vbc::format::SHARED_SLOT_VERSION - 1;
    bytes[6..8].copy_from_slice(&old.to_le_bytes());
    let err = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap_err();
    assert!(
        err.to_string().contains("Shared allocation ownership"),
        "{err}"
    );
    for image in [source, wire.clone()] {
        let main = image
            .find_function_by_name("shared_owner_probe.main")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}

#[test]
fn shared_slot_transfers_the_unique_payload() {
    let source = ownership_program(
        r#"
        module unique_owner;
        mount core.base.memory.Shared;
        mount core.base.result.Result;
        fn main() -> Int {
            match Shared.new(73).try_unwrap() {
                Result.Ok(n) => n,
                Result.Err(other) => 3,
            }
        }
    "#,
        true,
    );
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let main = wire.find_function_by_name("unique_owner.main").unwrap();
    let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    source_image::run_module(wire, |_| {});
}

#[test]
fn shared_slot_refuses_invalid_ownership_before_access() {
    for (name, size, body) in [
        ("short", 16, ""),
        (
            "wrong",
            24,
            r#"@intrinsic("shared_slot_drop", p as &unsafe mut UInt64);"#,
        ),
        ("heap", 24, r#"@intrinsic("heap_slot_take", p);"#),
        (
            "twice",
            24,
            r#"@intrinsic("shared_slot_take", p); @intrinsic("shared_slot_take", p);"#,
        ),
        (
            "stale",
            24,
            r#"@intrinsic("shared_slot_drop", p); @intrinsic("shared_slot_init", p, 9);"#,
        ),
    ] {
        let source = format!(
            r#"
            module invalid_owner;
            mount core.mem.allocator.cbgr_alloc;
            mount core.base.result.Result;
            fn main() -> Int {{
                let (ptr, gen, epoch) = match cbgr_alloc({size}, 8) {{
                    Result.Ok(data) => data,
                    Result.Err(error) => return 4,
                }};
                let p = ptr as &unsafe mut Int;
                unsafe {{
                    @intrinsic("shared_slot_init", p, 73);
                    {body}
                }}
                73
            }}
        "#
        );
        let module = heap_program(&source);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let main = wire.find_function_by_name("invalid_owner.main").unwrap();
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        let err = vm.execute_function(main).unwrap_err();
        assert!(
            matches!(
                err,
                verum_vbc::interpreter::InterpreterError::InvalidOperand { .. }
            ),
            "{name}: {err}"
        );
        let refused = source_image::execute_module(wire, |_| {});
        let message = verum_common::Text::from_utf8_lossy(&refused.stderr);
        // The rejected operation determines the diagnostic. The cross-family
        // case attempts a Heap extraction from a Shared owner.
        let expected = if name == "heap" {
            "Heap requires a live allocation and its matching initialized element"
        } else {
            "Shared requires a live allocation with the expected payload type and ownership state"
        };
        assert!(
            message.contains(expected),
            "{name}: {:?} {message}",
            refused.status
        );
    }
}
