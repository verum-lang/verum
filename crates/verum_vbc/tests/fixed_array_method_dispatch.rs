//! Fixed-array methods preserve their element encoding and borrowed storage.
#![cfg(feature = "codegen")]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};

fn compile(source: &str) -> Result<verum_vbc::VbcModule, verum_vbc::codegen::CodegenError> {
    let memory = selected_stdlib::source_unit("base/memory.vr", "swap", 0);
    let intrinsics = selected_stdlib::source_unit(
        "intrinsics/memory.vr", "slice_len slice_split_at_mut", 1,
    );
    let slice = selected_stdlib::source_unit(
        "collections/slice.vr", "[T].len [T].swap [T].reverse [T].split_at_mut", 2,
    );
    let drop = selected_stdlib::source_unit("base/protocols.vr", "Drop", 3);
    let caller = FastParser::new().parse_module_str(
        &format!("module array_dispatch_test;\n{source}"), FileId::new(5),
    ).expect("inline array grammar");
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    let units = [&memory, &intrinsics, &slice, &drop, &caller];
    codegen.collect_unit_declarations(&units)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict)?;
    codegen.finalize_module()
}

fn execute(source: &str) -> verum_vbc::interpreter::InterpreterResult<verum_vbc::Value> {
    let module = compile(source).expect("inline array VBC");
    let wire = verum_vbc::serialize::serialize_module(&module).expect("inline array wire");
    let loaded = verum_vbc::deserialize::deserialize_module_validated(&wire).expect("inline array roundtrip");
    let run = |module: verum_vbc::VbcModule| {
        let entry = module.find_function_by_name("array_dispatch_test.probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(
            verum_common::Shared::new(module).into_arc(),
        )?;
        vm.run_global_ctors()?;
        vm.execute_function(entry)
    };
    let direct = run(module);
    let restored = run(loaded);
    assert_eq!(
        direct.as_ref().map(|v| v.as_i64()).map_err(ToString::to_string),
        restored.as_ref().map(|v| v.as_i64()).map_err(ToString::to_string),
    );
    restored
}

#[test]
fn static_reads_require_declared_initialization_before_an_array_probe() {
    use verum_vbc::interpreter::{Interpreter, InterpreterError};

    let source = "static mut CALLS: Int = 41; fn probe() -> Int { unsafe { CALLS + 1 } }";
    let module = compile(source).unwrap();
    assert!(!module.global_ctors.is_empty());
    let entry = module
        .find_function_by_name("array_dispatch_test.probe")
        .unwrap();
    let mut uninitialized =
        Interpreter::try_new_validated(verum_common::Shared::new(module).into_arc()).unwrap();
    let error = uninitialized.execute_function(entry).unwrap_err();
    assert!(
        matches!(&error, InterpreterError::InvalidOperand { message }
        if message.contains("program static slot") && message.contains("uninitialized")),
        "{error}"
    );
    assert_eq!(execute(source).unwrap().as_i64(), 42);
}

#[test]
fn a_returned_array_is_evaluated_once_and_borrowed_with_the_chosen_method_access() {
    let source = r#"
        static mut CALLS: Int = 0;
        type Factory is { first: Byte };
        implement Factory {
            fn finish(&self) -> [Byte; 2] {
                unsafe { CALLS = CALLS + 1; };
                [self.first, 17_u8]
            }
        }
        implement [Byte] {
            fn combine(&self) -> Int { self.len() * 10000 + (self[0] as Int) * 100 + (self[1] as Int) }
            fn increment(&mut self) -> Int { self[1] = self[1] + 1_u8; self[1] as Int }
        }
        fn probe() -> Int {
            let factory = Factory { first: 73_u8 };
            let before = factory.finish().combine();
            let next = factory.finish().increment();
            before * 1000 + next * 10 + unsafe { CALLS }
        }
    "#;
    assert_eq!(execute(source).unwrap().as_i64(), 27_317_182);
}

#[test]
fn a_returned_array_projection_cannot_make_a_shared_field_writable() {
    let source = r#"
        type Field is { bytes: [Byte; 2] };
        implement [Byte] { fn alter(&mut self) { self[0] = 1_u8; } }
        fn read(holder: &Field) { holder.bytes.alter(); }
    "#;
    let error = compile(source).unwrap_err();
    assert!(error.to_string().contains("mutable array method requires a writable receiver"), "{error}");
}

#[test]
fn a_borrowed_array_temporary_destroys_each_owned_element_once_after_its_use() {
    let source = r#"
        mount core.base.protocols.Drop;
        static mut DROPPED: Int = 0;
        type affine Ticket is { stamp: Int };
        implement Drop for Ticket {
            fn drop(&mut self) { unsafe { DROPPED = DROPPED * 10 + self.stamp; } }
        }
        fn tickets() -> [Ticket; 2] { [Ticket { stamp: 4 }, Ticket { stamp: 7 }] }
        implement [Ticket] { fn ticket(&self, fail: Bool) -> &Ticket { assert(!fail); &self[0] } }
        fn use_ticket(value: &Ticket) -> Int { value.stamp * 1000 + unsafe { DROPPED } }
        fn inspect(fail: Bool) -> Int { use_ticket(tickets().ticket(fail)) }
        fn probe() -> Int {
            let observed = inspect(false);
            if observed != 4000 || unsafe { DROPPED } != 74 { return -1; }
            unsafe { DROPPED = 0; };
            let refused = try { inspect(true); false } recover |_| { true };
            if refused { observed + unsafe { DROPPED } } else { -2 }
        }
    "#;
    assert_eq!(execute(source).unwrap().as_i64(), 4074);
}

#[test]
fn fixed_array_methods_preserve_packed_element_widths() {
    for ty in ["Int", "Byte", "UInt16", "UInt32", "UInt64"] {
        let values = if ty == "Byte" {
            "11_u8,37_u8,99_u8".to_string()
        } else {
            format!("11 as {ty},37 as {ty},99 as {ty}")
        };
        let source = format!(
            "fn probe()->Int {{let mut values:[{ty};3]=[{values}]; values.swap(0,1); values.reverse(); (values[0] as Int)*1000000+(values[1] as Int)*1000+(values[2] as Int)}}"
        );
        assert_eq!(execute(&source).expect(&source).as_i64(), 99011037, "{ty}");
    }
}

#[test]
fn fixed_array_methods_preserve_float_elements() {
    for ty in ["Float32", "Float"] {
        let source = format!(
            "fn probe()->Int {{let mut values:[{ty};3]=[1.5 as {ty},3.25 as {ty},9.75 as {ty}]; values.swap(0,1); values.reverse(); (values[0]*100.0) as Int+(values[1]*10.0) as Int+values[2] as Int}}"
        );
        assert_eq!(execute(&source).expect(&source).as_i64(), 993, "{ty}");
    }
}

#[test]
fn parenthesized_array_receiver_has_the_same_borrowed_layout() {
    let source = "fn probe()->Int {let mut values:[Int;3]=[11,37,99]; ((values)).swap(0,1); (values).reverse(); values[0]*1000000+values[1]*1000+values[2]}";
    assert_eq!(execute(source).expect("parentheses").as_i64(), 99011037);
}

#[test]
fn mutable_slice_methods_write_through_existing_references() {
    for declaration in ["&mut [Int]", "&mut [Int;3]"] {
        let source = format!(
            "fn change(values:{declaration}) {{values.swap(0,1);values.reverse();}} fn probe()->Int {{let mut values:[Int;3]=[11,37,99]; change(&mut values); values[0]*1000000+values[1]*1000+values[2]}}"
        );
        assert_eq!(execute(&source).expect(&source).as_i64(), 99011037);
    }
}

#[test]
fn explicit_array_borrow_retains_slice_method_identity() {
    for calls in [
        "let borrowed=&mut values; borrowed.swap(0,1); borrowed.reverse();",
        "(&mut values).swap(0,1); (&mut values).reverse();",
    ] {
        let source = format!(
            "fn probe()->Int {{let mut values:[Int;3]=[11,37,99]; {calls} values[0]*1000000+values[1]*1000+values[2]}}"
        );
        assert_eq!(execute(&source).expect(&source).as_i64(), 99011037);
    }
}

#[test]
fn empty_reverse_and_self_swap_preserve_array_storage() {
    for ty in ["Byte", "Int"] {
        let source = format!(
            "fn probe()->Int {{let mut empty:[{ty};0]=[]; empty.reverse(); let mut single:[{ty};1]=[255]; single.swap(0,0); single.reverse(); empty.len()+single.len()*1000+single[0] as Int}}"
        );
        assert_eq!(execute(&source).expect(&source).as_i64(), 1255);
    }
}

#[test]
fn invalid_swap_is_rejected_by_the_declared_slice_body() {
    for index in ["-1", "3"] {
        let source = format!(
            "fn probe()->Int {{let mut values:[Int;3]=[11,37,99]; values.swap(0,{index}); 0}}"
        );
        let error = execute(&source).expect_err("invalid index");
        assert!(
            error.to_string().contains("swap indices out of bounds"),
            "{error}"
        );
    }
}

#[test]
fn nominal_owner_with_same_method_names_keeps_its_own_body() {
    let source = "type Cell is {value:Int}; implement Cell {fn swap(&mut self,a:Int,b:Int) {self.value=a+b;} fn reverse(&mut self) {self.value=self.value*10;}} fn probe()->Int {let mut cell=Cell {value:99};cell.swap(3,4);cell.reverse();cell.value}";
    assert_eq!(execute(source).expect("nominal owner").as_i64(), 70);
}

#[test]
fn shadowing_an_array_name_does_not_transfer_its_storage_identity() {
    let source = "type Cell is {value:Int}; implement Cell {fn swap(&mut self,a:Int,b:Int) {self.value=a+b;}} fn probe()->Int {let mut values:[Int;3]=[11,37,99]; let mut result=0; {let mut values=Cell {value:99};values.swap(3,4); result=values.value;} values.swap(0,1); result*100+values[0]}";
    assert_eq!(execute(source).expect("shadowed receiver").as_i64(), 737);
}

#[test]
fn nested_fixed_arrays_restore_outer_width_and_count() {
    let source = "fn probe()->Int {let mut values:[Int;3]=[11,37,99]; let mut result=0; {let mut values:[Byte;2]=[255_u8,42_u8];values.swap(0,1);result=values[1] as Int;} values.swap(0,1);values.reverse();result+values.len()*1000+values[0]*10000+values[1]*100+values[2]}";
    assert_eq!(execute(source).expect("nested widths").as_i64(), 994392);
}

#[test]
fn reordering_borrows_the_same_data_allocation_and_preserves_length() {
    let source = "fn probe()->Int {let mut values:[Int;3]=[11,37,99];let before=values.as_mut_ptr() as Int;values.swap(0,1);values.reverse();let after=values.as_mut_ptr() as Int;if before==after {values.len()*1000+values[0]} else {-1}}";
    assert_eq!(execute(source).expect("borrowed allocation").as_i64(), 3099);
}

#[test]
fn closure_compilation_restores_the_enclosing_array_layout() {
    let source = "fn probe()->Int {let mut values:[Int;3]=[11,37,99];let work=|| -> Int {let mut child:[Byte;2]=[5_u8,7_u8];child.swap(0,1);child[0] as Int};let result=work();values.swap(0,1);values.reverse();result*1000+values[0]}";
    assert_eq!(
        execute(source).expect("closure layout scope").as_i64(),
        7099
    );
}

#[test]
fn array_element_identity_survives_shadow_and_reference_forwarding() {
    let source = "implement<T> [T] {fn element_width(&self)->Int {T.size}} fn forward(values:&[Int])->Int {values.element_width()} fn probe()->Int {let values:[Int;3]=[11,37,99];let before=values.element_width();let mut middle=0;{let values:[Byte;2]=[5_u8,7_u8];middle=values.element_width();}let borrowed=&values;before*1000+middle*100+values.element_width()*10+forward(borrowed)}";
    assert_eq!(
        execute(source).expect("declared element identity").as_i64(),
        8188
    );
}

#[test]
fn captured_fixed_array_preserves_its_layout_and_element_identity() {
    for (binding, body) in [
        (
            "let",
            "values.element_width()*1000+values.len()*100+values[2]",
        ),
        (
            "let mut",
            "values.swap(0,1);values.reverse();values.element_width()*1000+values.len()*100+values[0]",
        ),
    ] {
        let source = format!(
            "implement<T> [T] {{fn element_width(&self)->Int {{T.size}}}} fn probe()->Int {{{binding} values:[Int;3]=[11,37,99];let work=|| -> Int {{{body}}};work()}}"
        );
        assert_eq!(execute(&source).expect(&source).as_i64(), 8399);
    }
}

#[test]
fn returned_fixed_array_preserves_its_declared_element_identity() {
    for (ty, values, width) in [("Byte", "11_u8,37_u8,99_u8", 1), ("UInt32", "11,37,99", 4)] {
        let source = format!(
            "implement<T> [T] {{fn element_width(&self)->Int {{T.size}}}} fn create()->[{ty};3] {{let values:[{ty};3]=[{values}];values}} fn probe()->Int {{let mut values=create();values.swap(0,1);values.reverse();values.element_width()*1000+values.len()*100+values[0] as Int}}"
        );
        assert_eq!(
            execute(&source).expect(&source).as_i64(),
            width * 1000 + 399
        );
    }
}

#[test]
fn structural_slice_keeps_the_whole_generic_element_witness() {
    let source = "type Cell<T> is {left:T,right:T}; implement<T> [T] {fn element_width(&self)->Int {T.size}} fn forward(values:&[Cell<Int>])->Int {values.element_width()} fn probe()->Int {let values:[Cell<Int>;0]=[];forward(&values[..])}";
    assert_eq!(
        execute(source)
            .expect("whole generic slice element")
            .as_i64(),
        16
    );
}

#[test]
fn returned_slice_receiver_uses_the_existing_borrow_for_a_chained_call() {
    use verum_vbc::Instruction as I;

    let source = r#"
        fn window(values: &mut [Int]) -> &mut [Int] { values }
        fn probe() -> Int {
            let mut values: [Int; 2] = [11, 37];
            window(&mut values[0..2]).swap(0, 1);
            values[0]
        }
    "#;
    let module = compile(source).unwrap();
    let window = module
        .find_function_by_name("array_dispatch_test.window")
        .unwrap();
    let probe = module
        .find_function_by_name("array_dispatch_test.probe")
        .unwrap();
    let function = module.get_function(probe).unwrap();
    let encoded =
        &module.bytecode[function.bytecode_offset as usize..][..function.bytecode_length as usize];
    let body = verum_vbc::bytecode::decode_instructions(encoded).expect("decoded caller");
    let (call, slice) = body
        .iter()
        .enumerate()
        .find_map(|(pc, op)| match op {
            I::Call { dst, func_id, .. } if *func_id == window.0 => Some((pc, *dst)),
            _ => None,
        })
        .expect("the selected slice producer");
    let next = &body[call + 1..];
    assert!(
        !next.iter().any(
            |op| matches!(op, I::RefMut { src, .. } | I::RefLocal { src, .. } if *src == slice)
        )
    );
    assert!(next.iter().any(
        |op| matches!(op, I::CallM { receiver, .. } if *receiver == slice)
            || matches!(op, I::Mov { src, .. } if *src == slice)
    ));
    assert_eq!(execute(source).unwrap().as_i64(), 37);
}

#[test]
fn returned_shared_slice_cannot_supply_a_mutable_method() {
    let source = r#"
        fn window(values: &[Int]) -> &[Int] { values }
        fn probe() {
            let values: [Int; 2] = [11, 37];
            window(&values[0..2]).swap(0, 1);
        }
    "#;
    let error = compile(source).expect_err("a shared slice is not writable");
    assert!(error.to_string().contains("writable"), "{error}");
}
