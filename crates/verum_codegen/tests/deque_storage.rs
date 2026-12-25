//! Native ring operations use the declared owner, initialized run and allocation extent.
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[cfg(target_os = "macos")]
#[test]
fn reallocation_preserves_the_wrapped_affine_sequence() {
    let source = include_str!("../../verum_vbc/tests/fixtures/deque_resize.vr");
    let manifest = include_str!("../../verum_vbc/tests/fixtures/deque_resize.symbols");
    let module = joined_task::module_from_units(manifest, "collections/deque.vr", source, &[]);
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    source_image::run_module(wire, |_| {});
}

#[cfg(target_os = "macos")]
#[test]
fn from_list_clones_each_original_element_on_the_selected_protocol() {
    let source = r#"
        type Entry is { marker:Int, selected:&Int };
        static mut clones:Int = 0;
        implement Clone for Entry {
            fn clone(&self)->Self {
                unsafe { clones += 1; }
                Entry {marker:self.marker, selected:&self.marker}
            }
        }
        public fn main()->Int {
            let other=9;
            let original:List<Entry> = [
                Entry {marker:31,selected:&other}, Entry {marker:42,selected:&other}
            ];
            let copied:Deque<Entry> = Deque.from_list(&original);
            if copied.len()!=2 || unsafe { clones != 2 } { return 1; }
            if copied.index(0).marker!=31 || copied.index(1).marker!=42 { return 2; }
            *copied.index(0).selected + *copied.index(1).selected
        }
    "#;
    let roster = include_str!("../../verum_vbc/tests/fixtures/deque_resize.symbols");
    let module = joined_task::module_from_units(roster, "collections/deque.vr", source, &[
        ("mod.vr", ""),
        ("base/mod.vr", "Maybe Result"),
        ("collections/mod.vr", "mount:List"),
        ("collections/deque.vr", "Deque<T>.from_list Deque<T>.with_capacity Deque<T>.try_with_capacity Deque<T>.len"),
        ("collections/list.vr", "List List<T>.len Drop@List<T>.drop List<T>.clear List<T>.truncate List<T>.pop List<T>.free_buffer Index@List<T>.index"),
        ("intrinsics/memory.vr", "list_storage_read list_storage_resize"),
        ("base/memory.vr", "try_alloc"),
        ("mem/allocator.vr", "cbgr_alloc"),
        ("base/protocols.vr", "Clone Clone#clone Index Index#index"),
    ]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    source_image::run_module(verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap(), |_| {});
}

use std::process::Command;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_common::{Text, layout};
use verum_fast_parser::Parser;
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    memory_buffer::MemoryBuffer,
    targets::{InitializationConfig, Target},
    values::{AnyValue, CallSiteValue},
};
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    types::TypeId,
};

extern "C" fn rejected(status: u64) {
    std::process::exit(72 + status as i32);
}

#[test]
fn declared_slots_transfer_borrow_and_reject_invalid_extents() {
    const MODE: &str = "VERUM_TEST_DEQUE_INVALID_SLOT";
    let mut source = Parser::new(include_str!("../../../core/collections/deque.vr"))
        .parse_module()
        .unwrap();
    source.items.retain(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Module(m) if m.items.is_none())
            || item
                .kind
                .type_or_protocol_name()
                .is_some_and(|name| name.as_str() == "Deque")
    });
    let methods = Parser::new(
        r#"
        public fn take_slot(q: &mut Deque<Int>, i: Int) -> Int {
            @intrinsic("deque_storage_take", q, i)
        }
        public fn write_slot(q: &mut Deque<Int>, i: Int, v: Int) {
            @intrinsic("deque_storage_write", q, i, v)
        }
        public fn borrow_slot(q: &mut Deque<Int>, i: Int) -> &mut Int {
            @intrinsic("deque_storage_ref_mut", q, i)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    source.items.extend(methods.items);
    let vbc = VbcCodegen::with_config(CodegenConfig::new("core.collections.deque"))
        .compile_module(&source)
        .unwrap();
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("ring").with_debug_info(false),
    );
    lower.lower_module(&vbc).unwrap();
    let address = lower
        .module()
        .get_function("verum_deque_storage_slot")
        .unwrap();
    let mut runtime_calls = address
        .get_basic_blocks()
        .into_iter()
        .flat_map(|block| block.get_instructions())
        .filter_map(|instruction| CallSiteValue::try_from(instruction).ok())
        .filter_map(|call| call.get_called_fn_value());
    let exit = runtime_calls.next().expect("the invalid slot exits");
    assert!(runtime_calls.next().is_none());
    let exit_name = exit.get_name().to_str().unwrap();
    assert_eq!(exit_name.split('.').next(), Some("verum_internal_exit_i64"));
    let mut ir = Text::from(format!("declare void @{exit_name}(i64)\n"));
    ir.push_str(address.print_to_string().to_str().unwrap());
    let actual_name = |suffix: &str| {
        let f = vbc
            .functions
            .iter()
            .find(|f| vbc.get_string(f.name).is_some_and(|n| n.ends_with(suffix)))
            .unwrap();
        lower.get_function_by_id(f.id.0).unwrap()
    };
    let wrappers = [
        actual_name("take_slot"),
        actual_name("write_slot"),
        actual_name("borrow_slot"),
    ];
    for f in wrappers {
        ir.push_str(f.print_to_string().to_str().unwrap());
    }
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let exe = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(),
            "ring",
        ))
        .unwrap();
    exe.verify().unwrap();
    let engine = exe
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    let exe = engine.module();
    engine.add_global_mapping(
        &exe.get_function(exit_name).unwrap(),
        rejected as *const () as usize,
    );
    // The backing includes the documented CBGR header. The runtime owner is
    // the ordinary 24-byte ObjectHeader followed by its four declared words.
    const N: usize = layout::ALLOCATION_HEADER_SIZE as usize / 8;
    let mut backing = [0_u64; N + 4];
    backing[layout::ALLOCATION_HEADER_SIZE_OFFSET as usize / 8] = 32;
    let data = backing[N..].as_mut_ptr();
    let mut owner = [0_u64; 7];
    owner[0] = TypeId::DEQUE.0.into();
    let shape = layout::OBJECT_HEADER_SIZE_OFFSET as usize;
    // SAFETY: shape is the aligned u32 ObjectHeader.size within our owner.
    unsafe {
        owner
            .as_mut_ptr()
            .cast::<u8>()
            .add(shape)
            .cast::<u32>()
            .write(56);
    }
    owner[3..].copy_from_slice(&[data as u64, 3, 2, 4]);
    let owner_ptr = owner.as_mut_ptr();
    // SAFETY: the three lowered source declarations take an address word and
    // integer slots. The stack allocations outlive all native calls.
    unsafe {
        let take = engine
            .get_function::<unsafe extern "C" fn(*mut u64, u64) -> u64>(
                wrappers[0].get_name().to_str().unwrap(),
            )
            .unwrap();
        let write = engine
            .get_function::<unsafe extern "C" fn(*mut u64, u64, u64)>(
                wrappers[1].get_name().to_str().unwrap(),
            )
            .unwrap();
        let borrow = engine
            .get_function::<unsafe extern "C" fn(*mut u64, u64) -> *mut u64>(
                wrappers[2].get_name().to_str().unwrap(),
            )
            .unwrap();
        match std::env::var(MODE).as_deref() {
            Ok("vacant") => {
                borrow.call(owner_ptr, 1);
                panic!("borrowed vacant slot");
            }
            Ok("extent") => {
                backing[0] = 33;
                std::hint::black_box(&backing);
                take.call(owner_ptr, 3);
                panic!("accepted a partial extra slot");
            }
            _ => {}
        }
        write.call(owner_ptr, 3, 41);
        write.call(owner_ptr, 0, 17);
        let slot = borrow.call(owner_ptr, 3);
        assert_eq!(slot, data.add(3));
        slot.write(42);
        assert_eq!(take.call(owner_ptr, 3), 42);
        assert_eq!(backing[N + 3], 0);
        assert_eq!(take.call(owner_ptr, 0), 17);
    }
    for mode in ["vacant", "extent"] {
        let child = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "declared_slots_transfer_borrow_and_reject_invalid_extents",
            ])
            .env(MODE, mode)
            .status()
            .unwrap();
        assert_eq!(child.code(), Some(73), "{mode}");
    }
}
