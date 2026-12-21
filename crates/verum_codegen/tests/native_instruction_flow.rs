//! Reachable native calls retain the same producer checks on every CFG edge.
use std::sync::Arc;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    VbcModule, codegen::VbcCodegen, deserialize::deserialize_module_validated,
    interpreter::Interpreter, serialize::serialize_module,
};
#[path = "support/native_library.rs"]
mod native_library;

fn compile(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::new().compile_module(&ast).unwrap()
}

fn images(source: &str) -> [VbcModule; 2] {
    let module = compile(source);
    let wire =
        attach_bodies(deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap());
    [module, wire]
}

fn attach_bodies(mut module: VbcModule) -> VbcModule {
    for function in &mut module.functions {
        let start = function.bytecode_offset as usize;
        let mut body = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + function.bytecode_length as usize],
        )
        .unwrap();
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut body);
        function.instructions = Some(body);
    }
    module
}

#[test]
fn unreachable_calls_do_not_undo_a_source_ownership_refusal() {
    for discipline in ["affine", "linear"] {
        for mutable in ["", "mut "] {
            for tail in [
                "callback()",
                "if true {callback()} else {0}",
                "loop {break callback();}",
            ] {
                for module in images(&format!(
                    "type {discipline} Token is {{value:Int}}; fn probe()->Int {{let {mutable}token:Token=Token{{value:7}}; let callback=||token.value; {tail}}}"
                )) {
                    let entry = module.find_function_by_name("probe").unwrap();
                    let error = Interpreter::new(Arc::new(module.clone()))
                        .execute_function(entry)
                        .unwrap_err();
                    assert!(
                        matches!(
                            error,
                            verum_vbc::interpreter::InterpreterError::Panic { .. }
                        ),
                        "{error}"
                    );
                    let context = Context::create();
                    let mut lowering = VbcToLlvmLowering::new(
                        &context,
                        LoweringConfig::debug("dead_owned_capture").with_debug_info(false),
                    );
                    lowering.lower_module(&module).unwrap();
                    lowering.module().verify().unwrap();
                    let source_instructions: usize = module
                        .functions
                        .iter()
                        .filter_map(|function| function.instructions.as_ref())
                        .map(|body| body.len())
                        .sum();
                    assert!(
                        lowering.stats().instructions_lowered < source_instructions,
                        "unreachable bytecode must not be counted as lowered instructions"
                    );
                    let ir = lowering
                        .module()
                        .get_function("probe")
                        .unwrap()
                        .print_to_string()
                        .to_string();
                    assert!(ir.contains("call void @verum_panic"), "{ir}");
                    assert!(ir.contains("unreachable"), "{ir}");
                    assert!(!ir.contains("$closure$"), "{ir}");
                }
            }
        }
    }
}

#[test]
fn source_refusal_verifies_with_orphan_sweeping_disabled() {
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "unreachable_calls_do_not_undo_a_source_ownership_refusal",
            "--nocapture",
        ])
        .env("VERUM_SKIP_ORPHAN_SWEEP", "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        verum_common::Text::from_utf8_lossy(&output.stdout),
        verum_common::Text::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn reachable_invalid_callable_is_refused_on_normal_and_recovery_paths() {
    for body in [
        "callback()",
        "if flag {73} else {callback()}",
        "try {panic(\"caught\"); 0} recover |_| {callback()}",
        "let result=try {73} recover |_| {0}; if flag {result} else {callback()}",
        "try {let token=Token{value:7}; let refused=||token.value; refused()} recover |_| {callback()}",
    ] {
        for module in images(&format!(
            "type affine Token is {{value:Int}}; fn probe(callback:fn()->Int, flag:Bool)->Int {{{body}}}"
        )) {
            let context = Context::create();
            let mut lowering = VbcToLlvmLowering::new(
                &context,
                LoweringConfig::debug("reachable_callable_guard").with_debug_info(false),
            );
            let error = lowering.lower_module(&module).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("producer-issued parameter convention"),
                "{error}"
            );
        }
    }
}

#[test]
fn capture_refusal_keeps_its_recovery_handler_reachable() {
    for module in images(
        "type affine Token is {value:Int}; fn probe()->Int {try {let token=Token{value:7}; let refused=||token.value; refused()} recover |_| {73}}",
    ) {
        let entry = module.find_function_by_name("probe").unwrap();
        assert_eq!(
            Interpreter::new(Arc::new(module.clone()))
                .execute_function(entry)
                .unwrap()
                .as_i64(),
            73
        );
        native_library::with_library(&module, &[("probe", "invoke_probe")], |library| {
            // SAFETY: the emitted adapter forwards exactly the source zero-argument Int signature.
            let result = unsafe {
                library
                    .get::<unsafe extern "C" fn() -> i64>(b"invoke_probe")
                    .unwrap()()
            };
            assert_eq!(result, 73);
        });
    }
}

#[test]
fn integer_branch_conditions_observe_every_bit() {
    use verum_vbc::{
        Instruction as I, Value,
        instruction::{BinaryIntOp, Reg},
    };

    let mut module = compile("fn probe(word: Int) -> Int { word }");
    let entry = module.find_function_by_name("probe").unwrap();
    assert_eq!(module.functions.len(), 1);
    let function = &mut module.functions[entry.0 as usize];
    // Each branch contributes a different bit when the input is nonzero.
    let body = [
        I::LoadI { dst: Reg(1), value: 1 },
        I::LoadI { dst: Reg(2), value: 0 },
        I::JmpIf { cond: Reg(0), offset: 2 },
        I::LoadI { dst: Reg(1), value: 0 },
        I::JmpNot { cond: Reg(0), offset: 2 },
        I::LoadI { dst: Reg(2), value: 2 },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(1), b: Reg(2) },
        I::Ret { value: Reg(3) },
    ];
    module.bytecode.clear();
    function.register_count = 4;
    function.bytecode_offset = 0;
    function.bytecode_length =
        verum_vbc::bytecode::encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
    function.instructions = Some(body.into());
    let wire =
        attach_bodies(deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap());
    let cases = [(0, 0), (1, 3), (2, 3), (-4, 3), (1_i64 << 34, 3)];
    for module in [module, wire] {
        let mut vm = Interpreter::try_new_validated(Arc::new(module.clone())).unwrap();
        for (word, expected) in cases {
            let value = vm
                .execute_function_with_args(entry, &[Value::from_i64(word)])
                .unwrap();
            assert_eq!(value.as_i64(), expected, "{word}");
        }
        native_library::with_library(&module, &[("probe", "integer_branch")], |library| {
            // SAFETY: the generated adapter preserves the declaration (Int) -> Int.
            let probe = unsafe {
                library.get::<unsafe extern "C" fn(i64) -> i64>(b"integer_branch")
            }.unwrap();
            for (word, expected) in cases {
                // SAFETY: the library containing this typed entry remains loaded.
                assert_eq!(unsafe { probe(word) }, expected, "{word}");
            }
        });
    }
}

#[test]
fn reused_integer_slots_read_the_width_reaching_each_operation() {
    use verum_vbc::{
        Instruction as I, Reg, Value,
        instruction::{ArithSubOpcode, BinaryIntOp, BitwiseOp},
        module::Constant,
    };
    let mut module = compile("fn probe(flag: Int) -> Int { flag }");
    let entry = module.find_function_by_name("probe").unwrap();
    let high = module.constants.len() as u32;
    module.constants.push(Constant::Int128 { raw: 1 << 100, signed: false });
    let count = module.constants.len() as u32;
    module.constants.push(Constant::Int128 { raw: (1 << 100) + 65, signed: false });
    let zero = module.constants.len() as u32;
    module.constants.push(Constant::Int128 { raw: 0, signed: false });
    let body = [
        I::LoadI { dst: Reg(2), value: 56 },
        I::JmpIf { cond: Reg(0), offset: 3 },
        I::LoadI { dst: Reg(1), value: -2 },
        I::Jmp { offset: 2 },
        I::LoadI { dst: Reg(1), value: -4 },
        // Both word producers reach this shift, although r1 also holds an i128 later.
        I::Bitwise { op: BitwiseOp::Shl, dst: Reg(3), a: Reg(1), b: Reg(2) },
        I::Bitwise { op: BitwiseOp::Ushr, dst: Reg(4), a: Reg(3), b: Reg(2) },
        I::LoadI { dst: Reg(5), value: 1 },
        I::Bitwise { op: BitwiseOp::And, dst: Reg(5), a: Reg(0), b: Reg(5) },
        I::JmpIf { cond: Reg(5), offset: 3 },
        I::LoadI { dst: Reg(1), value: -2 },
        I::Jmp { offset: 2 },
        I::LoadK { dst: Reg(1), const_id: high },
        I::LoadI { dst: Reg(5), value: 2 },
        I::Bitwise { op: BitwiseOp::And, dst: Reg(5), a: Reg(0), b: Reg(5) },
        I::JmpIf { cond: Reg(5), offset: 3 },
        I::LoadI { dst: Reg(6), value: 0 },
        I::Jmp { offset: 2 },
        I::LoadK { dst: Reg(6), const_id: zero },
        // The two flag bits independently select both widths of both operands.
        // Two shifts keep each count valid for a word too.
        I::LoadI { dst: Reg(2), value: 50 },
        I::Mov { dst: Reg(3), src: Reg(1) },
        I::Bitwise { op: BitwiseOp::Or, dst: Reg(3), a: Reg(3), b: Reg(6) },
        I::Bitwise { op: BitwiseOp::Ushr, dst: Reg(1), a: Reg(3), b: Reg(2) },
        I::Bitwise { op: BitwiseOp::Ushr, dst: Reg(1), a: Reg(1), b: Reg(2) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(4), b: Reg(1) },
        // A wide count of 65 shifts a machine word by one.
        I::LoadI { dst: Reg(3), value: 1 },
        I::LoadK { dst: Reg(2), const_id: count },
        I::Bitwise { op: BitwiseOp::Shl, dst: Reg(3), a: Reg(3), b: Reg(2) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(4), b: Reg(3) },
        // A shift of 228 consumes bit 100 from a genuinely wide operand.
        I::LoadK { dst: Reg(1), const_id: high },
        I::LoadI { dst: Reg(2), value: 228 },
        I::Bitwise { op: BitwiseOp::Ushr, dst: Reg(1), a: Reg(1), b: Reg(2) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(4), b: Reg(1) },
        I::ArithExtended { sub_op: ArithSubOpcode::IntTrunc.to_byte(), operands: vec![4, 4, 64] },
        I::Ret { value: Reg(4) },
    ];
    let function = &mut module.functions[entry.0 as usize];
    module.bytecode.clear();
    function.register_count = 7;
    function.bytecode_offset = 0;
    function.bytecode_length =
        verum_vbc::bytecode::encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
    let wire = attach_bodies(deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap());
    let mut vm = Interpreter::try_new_validated(Arc::new(wire.clone())).unwrap();
    let cases = [(0, 257), (1, 256), (2, (1 << 28) - 1 + 255), (3, 256)];
    for (flag, expected) in cases {
        let result = vm.execute_function_with_args(entry, &[Value::from_i64(flag)]).unwrap();
        assert_eq!(result.try_as_i64(), Some(expected));
    }
    native_library::with_library(&wire, &[("probe", "integer_width")], |library| {
        // SAFETY: the exported adapter forwards the declared (Int) -> Int function.
        let probe = unsafe { library.get::<unsafe extern "C" fn(i64) -> i64>(b"integer_width") }.unwrap();
        for (flag, expected) in cases {
            // SAFETY: the typed adapter is called while its library is loaded.
            assert_eq!(unsafe { probe(flag) }, expected);
        }
    });
}

#[test]
fn fused_integer_branches_use_instruction_targets_on_both_edges() {
    use verum_vbc::{Instruction as I, instruction::CompareOp};
    let mut module = compile(
        "fn choose(a:Int,b:Int)->Int {if a<b {73} else {29}} fn probe()->Int {choose(1,2)+choose(3,2)}",
    );
    let selected = module.find_function_by_name("choose").unwrap();
    let old = module.bytecode.clone();
    module.bytecode.clear();
    let mut fused = 0;
    for function in &mut module.functions {
        let start = function.bytecode_offset as usize;
        let mut body = verum_vbc::bytecode::decode_instructions(
            &old[start..start + function.bytecode_length as usize],
        )
        .unwrap();
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut body);
        if function.id == selected {
            for pc in 0..body.len().saturating_sub(1) {
                if let (
                    I::CmpI {
                        op: CompareOp::Lt,
                        dst,
                        a,
                        b,
                    },
                    I::JmpNot { cond, offset },
                ) = (&body[pc], &body[pc + 1])
                    && dst == cond
                {
                    let branch = I::JmpCmp {
                        op: CompareOp::Ge,
                        a: *a,
                        b: *b,
                        offset: offset.checked_add(1).unwrap(),
                    };
                    body[pc] = branch;
                    body[pc + 1] = I::Nop;
                    fused += 1;
                }
            }
        }
        function.bytecode_offset = module.bytecode.len() as u32;
        function.bytecode_length =
            verum_vbc::bytecode::encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
        function.instructions = Some(body);
    }
    assert_eq!(
        fused, 1,
        "replace the actual selected integer comparison and branch"
    );
    let wire =
        attach_bodies(deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap());
    for module in [module, wire] {
        let entry = module.find_function_by_name("probe").unwrap();
        assert_eq!(
            Interpreter::new(Arc::new(module.clone()))
                .execute_function(entry)
                .unwrap()
                .as_i64(),
            102
        );
        native_library::with_library(&module, &[("probe", "invoke_probe")], |library| {
            // SAFETY: the emitted adapter forwards exactly the source zero-argument Int signature.
            let result = unsafe {
                library
                    .get::<unsafe extern "C" fn() -> i64>(b"invoke_probe")
                    .unwrap()()
            };
            assert_eq!(result, 102);
        });
    }
}

#[test]
fn a_named_callable_keeps_its_declaration_through_aliases_and_loop_joins() {
    let source = r#"
        fn step(n: Int) -> Int { n + 1 }
        fn choose(flag: Bool) -> Int {
            let initial = step;
            let callback: fn(Int) -> Int = if flag { initial } else { step };
            let mut n: Int = 0;
            while n < 2 { n = callback(n); }
            callback(n + 70)
        }
        fn probe() -> Int { choose(true) + choose(false) }
    "#;
    for module in images(source) {
        let entry = module.find_function_by_name("probe").unwrap();
        let result = Interpreter::new(Arc::new(module.clone())).execute_function(entry).unwrap();
        assert_eq!(result.as_i64(), 146);
        native_library::with_library(&module, &[("probe", "invoke_probe")], |library| {
            // SAFETY: the native adapter exports the source nullary Int signature.
            let result = unsafe {
                library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()()
            };
            assert_eq!(result, 146);
        });
    }
}

#[test]
fn an_indirect_write_or_conflicting_loop_backedge_invalidates_the_callable() {
    for body in [
        "let slot = &mut callback; *slot = other; callback()",
        "let mut n:Int=0; while n<2 { let used=callback(); callback=other; n=n+used; } n",
    ] {
        let source = format!(
            "fn known()->Int {{1}} fn other()->Int {{2}} fn probe()->Int {{let mut callback:fn()->Int=known; {body}}}"
        );
        for module in images(&source) {
            let context = Context::create();
            let mut lowering = VbcToLlvmLowering::new(
                &context,
                LoweringConfig::debug("conflicting_callable").with_debug_info(false),
            );
            let error = lowering.lower_module(&module).unwrap_err();
            assert!(error.to_string().contains("producer-issued parameter convention"), "{error}");
        }
    }
}

#[test]
fn named_owned_affine_tuple_destructuring_runs_and_drops_once_natively() {
    let source = r#"
        fn left_drops(delta: Int) -> Int {
            static mut LEFT: Int = 0;
            LEFT += delta;
            LEFT
        }
        fn right_drops(delta: Int) -> Int {
            static mut RIGHT: Int = 0;
            RIGHT += delta;
            RIGHT
        }
        type affine Piece is { side: Int, digit: Int };
        implement Drop for Piece {
            fn drop(&mut self) {
                if self.side == 1 { let _ = left_drops(1); } else { let _ = right_drops(1); }
            }
        }
        fn make_pair() -> (Piece, Piece) {
            (Piece { side: 1, digit: 7 }, Piece { side: 2, digit: 3 })
        }
        fn probe() -> Int {
            let l0 = left_drops(0);
            let r0 = right_drops(0);
            let mut sum = 0;
            {
                let entry = make_pair();
                {
                    let (key, value) = entry;
                    sum = key.digit * 10 + value.digit;
                    if left_drops(0) != l0 || right_drops(0) != r0 { return -1; }
                }
                if left_drops(0) != l0 + 1 || right_drops(0) != r0 + 1 { return -2; }
            }
            if left_drops(0) != l0 + 1 || right_drops(0) != r0 + 1 { return -3; }
            {
                let partial = make_pair();
                {
                    let (kept, _) = partial;
                    if kept.digit != 7 || left_drops(0) != l0 + 1 || right_drops(0) != r0 + 1 { return -4; }
                }
                if left_drops(0) != l0 + 2 || right_drops(0) != r0 + 1 { return -5; }
            }
            if left_drops(0) == l0 + 2 && right_drops(0) == r0 + 2 { sum } else { -6 }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut codegen = verum_vbc::codegen::VbcCodegen::with_config(
        verum_vbc::codegen::CodegenConfig::new("tuple_native"),
    );
    let drop_proto = Parser::new(
        "module core.base.protocols; public type Drop is protocol { fn drop(&mut self); };",
    )
    .parse_module()
    .unwrap();
    codegen.collect_unit_declarations(&[&drop_proto, &ast]).unwrap();
    codegen
        .compile_unit_items(&[&drop_proto, &ast], verum_vbc::codegen::ItemFailurePolicy::Strict)
        .unwrap();
    let module = codegen.finalize_module_from_state().unwrap();
    let wire = attach_bodies(
        deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap(),
    );
    for module in [module, wire] {
        let entry = module.find_function_by_name("tuple_native.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(module.clone())).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        native_library::with_library(
            &module,
            &[("tuple_native.probe", "invoke_probe")],
            |library| {
                // SAFETY: the emitted adapter exports the source nullary Int signature.
                let result = unsafe {
                    library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()()
                };
                assert_eq!(result, 73);
            },
        );
    }
}
