//! DropRef distinguishes owned object bases from returned interior references.
//! Runtime controls use padded live allocations so baseline failures are wrong
//! state changes, not undefined reads. Source controls inspect actual wire code.

use super::cbgr::{handle_drop_ref, handle_drop_typed};
use super::cbgr_helpers::encode_cbgr_ref;
use super::ffi_extended::{cbgr_user_allocate, cbgr_user_deallocate};
use crate::interpreter::{
    InterpreterError, heap,
    state::{InterpreterState, PendingException},
};
use crate::module::{FunctionDescriptor, VbcModule};
use crate::types::{CbgrTier, Mutability, TypeId, TypeParamDescriptor, TypeParamId, TypeRef};
use crate::{FunctionId, Reg, Value};
use std::sync::Arc;
use verum_common::List;

#[path = "../interpreter/typed_drop_records.rs"]
mod typed_drop_records;

const VALUE_BYTES: usize = std::mem::size_of::<Value>();

struct Fixture {
    state: InterpreterState,
    allocations: List<i64>,
}

impl Fixture {
    fn new() -> Self {
        let mut module = VbcModule::new("drop_authority".into());
        let offset = module.append_bytecode(&[0]);
        let name = module.intern_string("drop_authority.probe");
        module.add_function(FunctionDescriptor {
            id: FunctionId(0),
            name,
            bytecode_offset: offset,
            bytecode_length: 1,
            register_count: 4,
            ..FunctionDescriptor::default()
        });
        let mut state = InterpreterState::new(Arc::new(module));
        state.registers.push_frame(4);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .expect("probe frame");
        Self {
            state,
            allocations: List::new(),
        }
    }

    fn object(&mut self, type_id: TypeId, values: &[Value]) -> heap::Object {
        let object = self
            .state
            .heap
            .alloc_array(type_id, values.len())
            .expect("heap object");
        // SAFETY: allocation and initialized slice contain the same slot count.
        unsafe {
            std::ptr::copy_nonoverlapping(values.as_ptr(), object.data_ptr().cast(), values.len())
        };
        object
    }

    fn shared(&mut self, carrier_fields: usize) -> (heap::Object, *mut Value) {
        let address = cbgr_user_allocate(&mut self.state, (3 * VALUE_BYTES) as i64, 8);
        assert!(address > 0);
        self.allocations.push(address);
        let inner = address as *mut Value;
        // SAFETY: the actual allocator registered three complete Value slots.
        unsafe {
            inner.write(Value::from_i64(2));
            inner.add(1).write(Value::from_i64(1));
            inner.add(2).write(Value::from_i64(77));
        }
        let fields = [
            Value::from_i64(address),
            Value::from_i64(1),
            Value::from_i64(2),
        ];
        let carrier = self.object(TypeId::SHARED, &fields[..carrier_fields]);
        (carrier, inner)
    }

    fn decoy(&mut self, inner: *mut Value) -> *mut Value {
        // Complete initialized padding for the old false header and ptr read.
        let backing = self.object(
            TypeId::UNIT,
            &[
                Value::from_i64(991),
                Value::from_i64(520),
                Value::unit(),
                Value::unit(),
                Value::from_i64(inner as i64),
                Value::from_i64(992),
            ],
        );
        // SAFETY: second of six initialized slots.
        let slot = unsafe { backing.data_ptr().cast::<Value>().add(1) };
        self.state.cbgr_mutable_ptrs.insert(slot as usize);
        slot
    }

    fn drop_value(&mut self, value: Value) {
        self.state.set_reg(Reg(0), value);
        self.drop_register();
    }

    fn drop_register(&mut self) {
        self.state.set_pc(0);
        handle_drop_ref(&mut self.state).expect("DropRef");
    }

    fn prepare_typed_drop(&mut self, value: Value, type_ref: TypeRef) {
        let module = Arc::make_mut(&mut self.state.module);
        module.bytecode.clear();
        crate::bytecode::encode_instruction(
            &crate::instruction::Instruction::DropTyped {
                src: Reg(0),
                type_ref,
            },
            &mut module.bytecode,
        );
        module.functions[0].bytecode_length = module.bytecode.len() as u32;
        self.state.set_reg(Reg(0), value);
        // The dispatcher has consumed Extended + DropTyped before this handler.
        self.state.set_pc(2);
    }

    fn drop_typed_reference(&mut self, value: Value) {
        self.prepare_typed_drop(value, reference_type());
        handle_drop_typed(&mut self.state).expect("declared reference cleanup");
    }

    fn cleanup_state(&self) -> (bool, u32) {
        (
            self.state.get_reg(Reg(0)).is_unit(),
            self.state.registers.get_generation(0),
        )
    }
}

fn reference_type() -> TypeRef {
    TypeRef::reference(TypeRef::Concrete(TypeId::INT), Mutability::Immutable, CbgrTier::Tier0)
}

fn prepare_generic_drop(value: Value, witness: Option<TypeRef>, work: usize) -> Fixture {
    let mut fixture = Fixture::new();
    let id = TypeParamId(7);
    fixture.prepare_typed_drop(value, TypeRef::Generic(id));
    let state = &mut fixture.state;
    let function = &mut Arc::make_mut(&mut state.module).functions[0];
    function.is_generic = true;
    function.type_params.push(TypeParamDescriptor { id, ..Default::default() });
    if let Some(ty) = witness {
        state.call_stack.set_generic_witnesses(Box::new([ty]));
    }
    state.config.typed_copy_limits.max_work = work;
    state.current_exception = Some(PendingException::Thrown(Value::from_i64(73)));
    fixture
}

#[test]
fn resolved_ignore_and_vacant_owner_charge_one_root_and_preserve_the_outer_throw() {
    for (witness, value) in [
        (TypeRef::Concrete(TypeId::INT), Value::from_i64(41)),
        (reference_type(), Value::cbgr_regref(1, 2, false)),
        (TypeRef::Concrete(TypeId::TEXT), Value::unit()),
    ] {
        for work in [0, 1] {
            let mut fixture = prepare_generic_drop(value, Some(witness.clone()), work);
            let state = &mut fixture.state;
            let generation = state.registers.get_generation(0);
            let sibling = state.registers.get_generation(1);
            let result = handle_drop_typed(state);
            assert_eq!(state.pc() as usize, state.module.bytecode.len());
            assert!(matches!(&state.current_exception, Some(PendingException::Thrown(v))
                if v.try_as_i64() == Some(73)));
            assert_eq!(state.registers.get_generation(1), sibling);
            if work == 0 {
                assert!(matches!(result, Err(InterpreterError::InvalidOperand { message })
                    if message == "typed destruction exceeds its runtime work budget"));
                assert_eq!(state.get_reg(Reg(0)).to_bits(), value.to_bits());
                assert_eq!(state.registers.get_generation(0), generation);
            } else {
                assert!(matches!(result.unwrap(), super::super::DispatchResult::Continue));
                assert_eq!(fixture.cleanup_state(), (true, generation + 1));
            }
        }
    }
    // A lexical reference has never needed a walk or its root budget.
    let mut fixture = Fixture::new();
    fixture.state.config.typed_copy_limits.max_work = 0;
    let generation = fixture.state.registers.get_generation(0);
    fixture.drop_typed_reference(Value::cbgr_regref(1, 2, false));
    assert_eq!(fixture.cleanup_state(), (true, generation + 1));
}

#[test]
fn a_vacant_slot_still_needs_a_witness_and_a_register_borrow_is_not_vacant() {
    for (value, witness, cause) in [
        (Value::unit(), None, "unresolved declaration witnesses"),
        (Value::cbgr_regref(1, 2, true), Some(TypeRef::Concrete(TypeId::TEXT)),
            "Text requires a live record allocation"),
    ] {
        let mut fixture = prepare_generic_drop(value, witness, 1);
        let state = &mut fixture.state;
        let generation = state.registers.get_generation(0);
        let result = handle_drop_typed(state);
        assert!(matches!(result, Err(InterpreterError::InvalidOperand { ref message })
            if message.contains(cause)), "{result:?}");
        assert_eq!(state.pc() as usize, state.module.bytecode.len());
        assert_eq!(state.registers.get_generation(0), generation);
        assert_eq!(state.get_reg(Reg(0)).to_bits(), value.to_bits());
    }
}

#[test]
fn an_owned_tuple_of_immediates_still_charges_its_field_and_releases_the_owner() {
    for work in [2, 3] {
        let mut fixture = Fixture::new();
        let object = fixture.object(TypeId::TUPLE, &[Value::from_i64(42)]);
        let value = Value::from_ptr(object.as_ptr());
        fixture.prepare_typed_drop(value, TypeRef::Tuple(vec![TypeRef::Concrete(TypeId::INT)]));
        let state = &mut fixture.state;
        state.config.typed_copy_limits.max_work = work;
        let generation = state.registers.get_generation(0);
        let result = handle_drop_typed(state);
        if work == 2 {
            assert!(matches!(result, Err(InterpreterError::InvalidOperand { message })
                if message == "typed destruction exceeds its runtime work budget"));
            assert_eq!(state.get_reg(Reg(0)).to_bits(), value.to_bits());
            assert_eq!(state.registers.get_generation(0), generation);
            assert!(state.heap.contains(object.as_ptr()));
        } else {
            result.expect("root, release and field");
            assert!(!state.heap.contains(object.as_ptr()));
            assert_eq!(fixture.cleanup_state(), (true, generation + 1));
        }
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        for address in self.allocations.iter().copied() {
            cbgr_user_deallocate(&mut self.state, address);
        }
    }
}

#[test]
fn interior_520_drop_preserves_unrelated_shared_count_and_cleans_register() {
    let mut fixture = Fixture::new();
    let (_, inner) = fixture.shared(3);
    let slot = fixture.decoy(inner);
    let generation = fixture.state.registers.get_generation(0);
    fixture.drop_value(Value::from_ptr(slot));
    // SAFETY: both pointers still belong to their live owned allocations.
    let (strong, value) = unsafe { ((*inner).as_i64(), (*slot).as_i64()) };
    assert_eq!(
        (strong, value, fixture.cleanup_state()),
        (2, 520, (true, generation + 1))
    );
    assert!(fixture.state.cbgr_mutable_ptrs.contains(&(slot as usize)));
}

#[test]
fn final_interior_slot_drop_does_not_need_a_following_header() {
    let mut fixture = Fixture::new();
    let (_, inner) = fixture.shared(3);
    let padded = fixture.decoy(inner);
    fixture.drop_value(Value::from_ptr(padded));
    // Fail the old implementation before testing a genuinely last Value slot.
    assert_eq!(
        unsafe { (*inner).as_i64() },
        2,
        "safe padded authority prerequisite"
    );
    let backing = fixture.object(TypeId::UNIT, &[Value::from_i64(520)]);
    let slot = backing.data_ptr().cast::<Value>();
    fixture.state.cbgr_mutable_ptrs.insert(slot as usize);
    let generation = fixture.state.registers.get_generation(0);
    fixture.drop_value(Value::from_ptr(slot));
    assert_eq!(fixture.cleanup_state(), (true, generation + 1));
    assert_eq!(unsafe { (*slot).as_i64() }, 520);
}

#[test]
fn genuine_shared_drop_decrements_once_and_finishes_register_cleanup() {
    for fields in [1, 3] {
        let mut fixture = Fixture::new();
        let (carrier, inner) = fixture.shared(fields);
        let generation = fixture.state.registers.get_generation(0);
        fixture.drop_value(Value::from_ptr(carrier.as_ptr()));
        assert_eq!(
            (unsafe { (*inner).as_i64() }, fixture.cleanup_state()),
            (1, (true, generation + 1))
        );
        fixture.drop_register();
        assert_eq!(
            (unsafe { (*inner).as_i64() }, fixture.cleanup_state()),
            (1, (true, generation + 2))
        );
        assert_eq!(unsafe { (*inner.add(1)).as_i64() }, 1);
        assert_eq!(unsafe { (*inner.add(2)).as_i64() }, 77);
    }
}

#[test]
fn ordinary_interior_drop_retains_slot_and_reference_cleanup() {
    let mut fixture = Fixture::new();
    let backing = fixture.object(TypeId::UNIT, &[Value::from_i64(17); 4]);
    let slot = backing.data_ptr().cast::<Value>();
    fixture.state.cbgr_mutable_ptrs.insert(slot as usize);
    let generation = fixture.state.registers.get_generation(0);
    fixture.drop_value(Value::from_ptr(slot));
    assert_eq!(fixture.cleanup_state(), (true, generation + 1));
    assert_eq!(unsafe { (*slot).as_i64() }, 17);
}

#[test]
fn register_reference_drop_does_not_invalidate_the_referent_register() {
    let mut fixture = Fixture::new();
    fixture.state.set_reg(Reg(1), Value::from_i64(520));
    let referent_generation = fixture.state.registers.get_generation(1);
    let dropped_generation = fixture.state.registers.get_generation(0);
    fixture.drop_value(encode_cbgr_ref(1, referent_generation));
    assert_eq!(fixture.cleanup_state(), (true, dropped_generation + 1));
    assert_eq!(
        fixture.state.registers.get_generation(1),
        referent_generation
    );
    assert_eq!(fixture.state.get_reg(Reg(1)).as_i64(), 520);
}

#[test]
fn short_shared_drop_does_not_follow_an_absent_pointer_field() {
    let mut fixture = Fixture::new();
    for size in 0..VALUE_BYTES {
        let (mut padded, inner) = fixture.shared(3);
        let allocated_size = padded.header().size;
        // SAFETY: the fixture exclusively shortens a live, padded carrier.
        // Its initialized pointer slot remains physically present.
        unsafe { padded.header_mut() }.size = size as u32;
        fixture.drop_value(Value::from_ptr(padded.as_ptr()));
        // SAFETY: dropping the value leaves the carrier allocated. Restore
        // its exact extent with no outstanding header borrows.
        unsafe { padded.header_mut() }.size = allocated_size;
        assert_eq!(
            unsafe { (*inner).as_i64() },
            2,
            "declared pointer-field bound {size}"
        );
        assert!(fixture.state.get_reg(Reg(0)).is_unit());

        // The baseline fails above, before these actual short allocations.
        let short = fixture
            .state
            .heap
            .alloc(TypeId::SHARED, size)
            .expect("short carrier");
        let generation = fixture.state.registers.get_generation(0);
        fixture.drop_value(Value::from_ptr(short.as_ptr()));
        assert_eq!(fixture.cleanup_state(), (true, generation + 1));
    }
}

#[test]
fn invalid_shared_drop_does_not_touch_the_inner_count() {
    let mut fixture = Fixture::new();
    let (mut carrier, inner) = fixture.shared(3);
    let flags = carrier.header().flags;
    // SAFETY: exclusively mark the live fixture unavailable without retiring it.
    unsafe { carrier.header_mut() }.flags.insert(heap::ObjectFlags::FREED);
    let generation = fixture.state.registers.get_generation(0);
    fixture.drop_value(Value::from_ptr(carrier.as_ptr()));
    // SAFETY: the fixture still owns the untouched allocation exclusively.
    unsafe { carrier.header_mut() }.flags = flags;
    assert_eq!(
        (unsafe { (*inner).as_i64() }, fixture.cleanup_state()),
        (2, (true, generation + 1))
    );
}

#[test]
fn typed_reference_cleanup_retires_the_local_slot_and_preserves_the_owner() {
    use crate::value::Capabilities;
    let mut fixture = Fixture::new();
    let backing = fixture.object(TypeId::UNIT, &[Value::from_i64(520)]);
    let owner = fixture.object(TypeId::UNIT, &[Value::from_ptr(backing.as_ptr().cast::<u8>())]);
    let field = fixture
        .state
        .heap
        .project_slot(owner.as_ptr() as usize, 0, backing.as_ptr() as usize, 0, Capabilities::READ_ONLY)
        .expect("live field borrow");
    fixture.state.set_reg(Reg(1), field);
    let local_generation = fixture.state.registers.get_generation(0);
    let alias_generation = fixture.state.registers.get_generation(1);
    fixture.drop_typed_reference(field);
    assert_eq!(fixture.cleanup_state(), (true, local_generation + 1));
    assert!(
        super::cbgr_helpers::validate_cbgr_generation(&fixture.state, 0, local_generation).is_err()
    );
    assert_eq!(fixture.state.registers.get_generation(1), alias_generation);
    assert!(fixture.state.heap.contains(owner.as_ptr()));
    let alias = fixture
        .state
        .heap
        .thin_ref(fixture.state.get_reg(Reg(1)))
        .expect("sibling borrow remains live");
    // SAFETY: the unchanged live owner still owns this checked Value slot.
    assert_eq!(
        unsafe { alias.ptr.cast::<Value>().read() }.try_as_i64(),
        Some(520)
    );
    // SAFETY: retire the known owner, which invalidates all remaining field tickets.
    unsafe {
        fixture.state.heap.free(owner);
    }
    assert!(
        fixture
            .state
            .heap
            .thin_ref(fixture.state.get_reg(Reg(1)))
            .is_err()
    );
}

#[cfg(feature = "codegen")]
fn emitted_probe(source: &str) -> List<crate::instruction::Instruction> {
    use crate::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};
    let ast = verum_fast_parser::Parser::new(source)
        .parse_module()
        .expect("source grammar");
    let mut maybe = verum_fast_parser::Parser::new(include_str!("../../../../core/base/maybe.vr"))
        .parse_module()
        .expect("canonical Maybe grammar");
    maybe.items.retain(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Module(decl) if decl.items.is_none())
            || item
                .kind
                .type_or_protocol_name()
                .is_some_and(|name| name.as_str() == "Maybe")
    });
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("drop_authority"));
    compiler
        .collect_unit_declarations(&[&maybe, &ast])
        .expect("declared source owners");
    compiler.resolve_pending_imports();
    compiler
        .compile_unit_items(&[&maybe, &ast], ItemFailurePolicy::Strict)
        .expect("source codegen");
    let module = compiler
        .finalize_module_from_state()
        .expect("source module");
    let bytes = crate::serialize::serialize_module(&module).expect("wire writer");
    let module = crate::deserialize::deserialize_module(&bytes).expect("wire reader");
    let entry = module
        .functions
        .iter()
        .find(|function| module.get_string(function.name) == Some("drop_authority.probe"))
        .expect("exact probe declaration");
    let mut offset = entry.bytecode_offset as usize;
    let end = offset + entry.bytecode_length as usize;
    let mut instructions = List::new();
    while offset < end {
        instructions.push(
            crate::bytecode::decode_instruction(&module.bytecode, &mut offset)
                .expect("wire instruction"),
        );
    }
    instructions
}

#[cfg(feature = "codegen")]
#[test]
fn a_returned_borrow_local_reaches_declared_reference_cleanup_in_emitted_code() {
    use crate::instruction::Instruction;
    use verum_common::Set;
    let instructions = emitted_probe(
        r#"
module drop_authority;
fn borrowed(input: &Int) -> &Int { input }
fn probe(input: &Int) -> Int {
    let value: &Int = borrowed(input);
    *value
}
"#,
    );
    let mut returned = Set::new();
    let mut cleaned = false;
    for instruction in &instructions {
        match instruction {
            Instruction::Call { dst, .. } => {
                returned.insert(*dst);
            }
            Instruction::Mov { dst, src } if returned.contains(src) => {
                returned.insert(*dst);
            }
            Instruction::DropRef { src }
            | Instruction::DropTyped {
                src,
                type_ref: crate::types::TypeRef::Reference { .. },
            } if returned.contains(src) => {
                cleaned = true;
            }
            _ => {}
        }
    }
    assert!(
        cleaned,
        "returned reference must exercise register cleanup: {instructions:?}"
    );
}

#[cfg(feature = "codegen")]
#[test]
fn a_returned_maybe_borrow_payload_is_checked_and_read_in_emitted_code() {
    use crate::instruction::Instruction;
    use verum_common::Set;
    let instructions = emitted_probe(
        r#"
module drop_authority;
mount core.base.maybe.Maybe;
fn borrowed(input: &Int) -> Maybe<&Int> { Maybe.Some(input) }
fn probe(input: &Int) -> Int {
    match borrowed(input) { Maybe.Some(value) => *value, Maybe.None => 0 }
}
"#,
    );
    let mut payload = Set::new();
    let mut checked = Set::new();
    let mut checked_read = false;
    for instruction in &instructions {
        match instruction {
            Instruction::GetVariantData { dst, .. } => {
                payload.insert(*dst);
            }
            Instruction::Mov { dst, src } if payload.contains(src) => {
                payload.insert(*dst);
            }
            Instruction::ChkRef { ref_reg } if payload.contains(ref_reg) => {
                checked.insert(*ref_reg);
            }
            Instruction::Deref { ref_reg, .. } if checked.contains(ref_reg) => {
                checked_read = true;
            }
            _ => {}
        }
    }
    // Pattern-bound borrowed payloads are checked and read, but this lowering
    // does not assert a cleanup opcode for the payload. The explicit local
    // test pins the returned-reference path; the runtime control above proves
    // typed cleanup retires that slot without destroying its owner.
    // Inspect the Some arm without conflating registers reused by the None
    // arm. This is an instruction-boundary control, not a CFG execution proof.
    assert!(
        checked_read,
        "borrowed payload must be checked before reading: {instructions:?}"
    );
    assert!(matches!(instructions.last(), Some(Instruction::Ret { .. })));
    eprintln!("returned Maybe borrow lowering: {instructions:?}");
}

#[test]
fn reset_abandons_interrupted_field_drops_before_the_next_drop_ref() {
    use crate::interpreter::script_engine::ScriptValueOwned;
    let mut fixture = Fixture::new();
    let vm = &mut fixture.state;
    let old = vm.heap.alloc_array(TypeId::INT, 1).unwrap();
    let interrupted = Value::from_ptr(old.as_ptr());
    vm.escape_cells
        .push(Box::new(std::cell::UnsafeCell::new(interrupted)));
    let initial_level = vm.log_level;
    vm.log_level = 4;
    let host_address = vm.escape_cells[0].get();
    vm.pending_drops.push(interrupted);
    vm.current_exception = Some(PendingException::Thrown(interrupted));
    vm.host_globals.insert("old".into(), interrupted);
    vm.shared_writes
        .insert("old".into(), ScriptValueOwned::Int(73));
    vm.defer_stack.push((7, 73));
    vm.coop_pump_depth = 1;
    vm.cbgr_generation_counter = 73;
    vm.cbgr_ref_creation_epoch.insert(7, 71);
    vm.cbgr_mutable_ptrs.insert(7);
    vm.cbgr_validation_count = 1;
    vm.next_fd = 123;
    vm.open_files.insert(
        122,
        std::fs::File::open(concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml")).unwrap(),
    );
    vm.reset();
    assert_eq!(vm.escape_cells[0].get(), host_address);
    assert!(vm.escape_cells[0].get_mut().is_nil());
    assert_eq!(vm.log_level, initial_level);
    assert!(vm.pending_drops.is_empty());
    assert!(vm.current_exception.is_none());
    assert!(vm.host_globals.is_empty());
    assert!(vm.shared_writes.is_empty());
    assert!(vm.defer_stack.is_empty());
    assert_eq!(vm.coop_pump_depth, 0);
    assert!(vm.cbgr_ref_creation_epoch.is_empty());
    assert!(vm.cbgr_mutable_ptrs.is_empty());
    assert_eq!(vm.cbgr_validation_count, 0);
    assert_eq!(vm.cbgr_generation_counter, 73);
    assert_eq!(vm.next_fd, 123);
    assert!(vm.open_files.is_empty());
    vm.registers.push_frame(4);
    vm.call_stack
        .push_frame(FunctionId(0), 4, 0, Reg(0))
        .unwrap();
    // A cleared slot is the normal continuation for pending field drops.
    fixture.drop_value(Value::unit());
    assert!(fixture.state.pending_drops.is_empty());
    *fixture.state.escape_cells[0].get_mut() = Value::from_i64(19);
    fixture
        .state
        .escape_cells
        .push(Box::new(std::cell::UnsafeCell::new(Value::from_i64(37))));
    fixture.state.reset();
    assert_eq!(fixture.state.escape_cells[0].get(), host_address);
    assert!(fixture.state.escape_cells[0].get_mut().is_nil());
    assert!(fixture.state.escape_cells[1].get_mut().is_nil());
    assert_eq!(fixture.state.cbgr_generation_counter, 73);
    assert_eq!(fixture.state.next_fd, 123);
}
