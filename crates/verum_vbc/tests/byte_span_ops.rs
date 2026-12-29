#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, RegRange, TypeId,
    bytecode::encode_instruction,
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    instruction::MemSubOpcode,
    interpreter::{CbgrViolationKind, Interpreter, InterpreterError},
    module::ParamDescriptor,
    serialize::serialize_module,
    value::Value,
};

const PROGRAM: &str = r#"
    module application;
    @intrinsic("bytes_find_byte")
    fn scan(haystack: &[Byte], start: Int, len: Int, needle: Byte) -> Int;

    @intrinsic("bytes_cmp")
    fn cmp_span(
        lhs: &[Byte],
        lhs_start: Int,
        lhs_len: Int,
        rhs: &[Byte],
        rhs_start: Int,
        rhs_len: Int,
    ) -> Int;

    fn scan_wrap(haystack: &[Byte], start: Int, len: Int, needle: Byte) -> Int {
        scan(haystack, start, len, needle)
    }

    fn scan_direct(haystack: &[Byte], start: Int, len: Int, needle: Byte) -> Int {
        @intrinsic("bytes_find_byte", haystack, start, len, needle)
    }

    fn scan_first_class(haystack: &[Byte], start: Int, len: Int, needle: Byte) -> Int {
        let f = scan;
        f(haystack, start, len, needle)
    }

    fn cmp_wrap(
        lhs: &[Byte],
        ls: Int,
        ll: Int,
        rhs: &[Byte],
        rs: Int,
        rl: Int,
    ) -> Int {
        cmp_span(lhs, ls, ll, rhs, rs, rl)
    }

    fn cmp_direct(
        lhs: &[Byte],
        ls: Int,
        ll: Int,
        rhs: &[Byte],
        rs: Int,
        rl: Int,
    ) -> Int {
        @intrinsic("bytes_cmp", lhs, ls, ll, rhs, rs, rl)
    }

    fn cmp_first_class(
        lhs: &[Byte],
        ls: Int,
        ll: Int,
        rhs: &[Byte],
        rs: Int,
        rl: Int,
    ) -> Int {
        let f = cmp_span;
        f(lhs, ls, ll, rhs, rs, rl)
    }

    fn bytes_find_byte(a: Int, b: Int) -> Int { a * 10 + b }
    fn bytes_cmp(a: Int, b: Int) -> Int { a - b }
    fn ordinary() -> Int { bytes_find_byte(4, 2) + bytes_cmp(10, 3) }
"#;

fn ref_find(buf: &[u8], start: usize, len: usize, needle: u8) -> i64 {
    match buf[start..start + len].iter().position(|&b| b == needle) {
        Some(rel) => (start + rel) as i64,
        None => -1,
    }
}

fn ref_cmp(a: &[u8], b: &[u8]) -> i64 {
    match a.cmp(b) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

#[test]
fn find_byte_and_cmp_cover_direct_declared_first_class_and_round_trip() {
    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    let source = VbcCodegen::new().compile_module(&ast).unwrap();
    assert!(source.header.version_minor >= verum_vbc::format::BYTES_SPAN_OPS_VERSION);
    let reopened = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();

    for module in [source, reopened] {
        let ordinary = module.find_function_by_name("application.ordinary").unwrap();
        let find_entries = [
            "application.scan",
            "application.scan_wrap",
            "application.scan_direct",
            "application.scan_first_class",
        ]
        .map(|name| module.find_function_by_name(name).unwrap());
        let cmp_entries = [
            "application.cmp_span",
            "application.cmp_wrap",
            "application.cmp_direct",
            "application.cmp_first_class",
        ]
        .map(|name| module.find_function_by_name(name).unwrap());

        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        // Ordinary user functions with the same bare names are never intercepted.
        assert_eq!(vm.execute_function(ordinary).unwrap().try_as_i64(), Some(49));

        // Edge inputs: empty, single NUL, adjacent/trailing delimiters, UTF-8 + high bytes.
        let samples: &[&[u8]] = &[
            b"",
            b"\0",
            b",,a,,b,",
            "é\0z雪\u{007f}".as_bytes(),
            &[0x00, 0x7f, 0x80, 0xff, 0x00, 0x80],
        ];
        for &buf in samples {
            let obj = vm.state.heap.alloc_byte_literal(buf).unwrap();
            let val = Value::from_ptr(obj.as_ptr());
            for entry in find_entries {
                // Full span & empty edge spans (start == len, len == 0)
                let ranges = [
                    (0, buf.len()),
                    (0, 0),
                    (buf.len(), 0),
                    (buf.len().min(1), buf.len().saturating_sub(1)),
                    (buf.len().min(2), buf.len().saturating_sub(3)),
                ];
                for (start, len) in ranges {
                    for needle in [0u8, b',', b'a', 0x7f, 0x80, 0xc3, 0xa9, 0xe9, 0xff] {
                        let got = vm
                            .execute_function_with_args(
                                entry,
                                &[
                                    val,
                                    Value::from_i64(start as i64),
                                    Value::from_i64(len as i64),
                                    Value::from_i64(i64::from(needle)),
                                ],
                            )
                            .unwrap();
                        assert_eq!(
                            got.try_as_i64(),
                            Some(ref_find(buf, start, len, needle)),
                            "buf={buf:?} range={start}..+{} needle={needle:#x}",
                            len
                        );
                    }
                }
            }
        }

        // Lexicographic unsigned byte comparison, including overlapping same-buffer slices.
        let overlap_buf = b"ab\0\x7f\x80\xffab\0\x7f\x80\xff";
        let overlap_obj = vm.state.heap.alloc_byte_literal(overlap_buf).unwrap();
        let overlap_val = Value::from_ptr(overlap_obj.as_ptr());
        let other_buf = b"ab\0\x80";
        let other_obj = vm.state.heap.alloc_byte_literal(other_buf).unwrap();
        let other_val = Value::from_ptr(other_obj.as_ptr());

        for entry in cmp_entries {
            let cases: &[(Value, &[u8], usize, usize, Value, &[u8], usize, usize)] = &[
                // Equal empty subranges at end
                (overlap_val, overlap_buf, overlap_buf.len(), 0, other_val, other_buf, other_buf.len(), 0),
                // Empty < non-empty
                (overlap_val, overlap_buf, 0, 0, other_val, other_buf, 0, 1),
                // Overlapping equal spans in same buffer
                (overlap_val, overlap_buf, 0, 6, overlap_val, overlap_buf, 6, 6),
                // Overlapping unequal spans in same buffer
                (overlap_val, overlap_buf, 0, 5, overlap_val, overlap_buf, 1, 5),
                // Unsigned high-byte ordering: 0x7f < 0x80 and 0x80 < 0xff
                (overlap_val, overlap_buf, 3, 1, overlap_val, overlap_buf, 4, 1),
                (overlap_val, overlap_buf, 4, 1, overlap_val, overlap_buf, 5, 1),
                (overlap_val, overlap_buf, 5, 1, overlap_val, overlap_buf, 3, 1),
                // Embedded NUL does NOT terminate comparison
                (overlap_val, overlap_buf, 0, 4, other_val, other_buf, 0, 4),
                // Prefix tie-break by length
                (overlap_val, overlap_buf, 0, 3, other_val, other_buf, 0, 4),
                (other_val, other_buf, 0, 4, overlap_val, overlap_buf, 0, 3),
            ];
            for &(lv, lb, ls, ll, rv, rb, rs, rl) in cases {
                let got = vm
                    .execute_function_with_args(
                        entry,
                        &[
                            lv,
                            Value::from_i64(ls as i64),
                            Value::from_i64(ll as i64),
                            rv,
                            Value::from_i64(rs as i64),
                            Value::from_i64(rl as i64),
                        ],
                    )
                    .unwrap();
                assert_eq!(
                    got.try_as_i64(),
                    Some(ref_cmp(&lb[ls..ls + ll], &rb[rs..rs + rl])),
                    "ls={ls} ll={ll} rs={rs} rl={rl}"
                );
            }
        }
    }
}

#[test]
fn invalid_bounds_overflows_carriers_needles_and_truncated_backing_fail_closed() {
    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let scan = module.find_function_by_name("application.scan_wrap").unwrap();
    let cmp = module.find_function_by_name("application.cmp_wrap").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();

    let obj = vm.state.heap.alloc_byte_literal(&[10, 20, 30]).unwrap();
    let valid = Value::from_ptr(obj.as_ptr());
    let data = obj.data_ptr().wrapping_add(16);
    let sub_ok = vm
        .state
        .heap
        .alloc_byte_slice(data.wrapping_add(1), 2)
        .unwrap();
    let sub_trunc = vm
        .state
        .heap
        .alloc_byte_slice(data.wrapping_add(1), 3)
        .unwrap();
    let ok_view = Value::from_ptr(sub_ok.as_ptr());
    let bad_view = Value::from_ptr(sub_trunc.as_ptr());

    // Sanity check on valid subslice `[20, 30]`.
    assert_eq!(
        vm.execute_function_with_args(
            scan,
            &[ok_view, Value::from_i64(0), Value::from_i64(2), Value::from_i64(30)]
        )
        .unwrap()
        .try_as_i64(),
        Some(1)
    );

    // Invalid scan inputs MUST fail closed.
    for args in [
        // Negative start / len
        [valid, Value::from_i64(-1), Value::from_i64(1), Value::from_i64(10)],
        [valid, Value::from_i64(0), Value::from_i64(-1), Value::from_i64(10)],
        // Out of bounds / start + len overflow
        [valid, Value::from_i64(2), Value::from_i64(2), Value::from_i64(10)],
        [valid, Value::from_i64(4), Value::from_i64(0), Value::from_i64(10)],
        [valid, Value::from_i64(i64::MAX), Value::from_i64(1), Value::from_i64(10)],
        // Out-of-range needle
        [valid, Value::from_i64(0), Value::from_i64(3), Value::from_i64(-1)],
        [valid, Value::from_i64(0), Value::from_i64(3), Value::from_i64(256)],
        [valid, Value::from_i64(0), Value::from_i64(3), Value::from_bool(true)],
        // Wrong carriers & truncated backing
        [Value::unit(), Value::from_i64(0), Value::from_i64(0), Value::from_i64(0)],
        [Value::from_i64(42), Value::from_i64(0), Value::from_i64(0), Value::from_i64(0)],
        [bad_view, Value::from_i64(0), Value::from_i64(3), Value::from_i64(20)],
    ] {
        assert!(vm.execute_function_with_args(scan, &args).is_err(), "{args:?}");
    }

    // Invalid cmp inputs (either side invalid) MUST fail closed.
    for args in [
        [valid, Value::from_i64(-1), Value::from_i64(1), valid, Value::from_i64(0), Value::from_i64(1)],
        [valid, Value::from_i64(0), Value::from_i64(1), valid, Value::from_i64(0), Value::from_i64(4)],
        [valid, Value::from_i64(0), Value::from_i64(0), valid, Value::from_i64(i64::MAX), Value::from_i64(1)],
        [valid, Value::from_i64(0), Value::from_i64(1), bad_view, Value::from_i64(0), Value::from_i64(3)],
        [bad_view, Value::from_i64(0), Value::from_i64(3), valid, Value::from_i64(0), Value::from_i64(1)],
        [Value::unit(), Value::from_i64(0), Value::from_i64(0), valid, Value::from_i64(0), Value::from_i64(0)],
    ] {
        assert!(vm.execute_function_with_args(cmp, &args).is_err(), "{args:?}");
    }
}

#[test]
fn wrong_intrinsic_declarations_fail_at_compile_time() {
    for bad in [
        r#"@intrinsic("bytes_find_byte") fn f(a: &[Int], s: Int, l: Int, n: Byte) -> Int;"#,
        r#"@intrinsic("bytes_find_byte") fn f(a: &mut [Byte], s: Int, l: Int, n: Byte) -> Int;"#,
        r#"@intrinsic("bytes_find_byte") fn f(a: &[Byte], s: Int, l: Int, n: Int) -> Int;"#,
        r#"@intrinsic("bytes_find_byte") fn f(a: &[Byte], s: Int, l: Int, n: Byte) -> Bool;"#,
        r#"@intrinsic("bytes_find_byte") fn f(a: &[Byte], n: Byte) -> Int;"#,
        r#"@intrinsic("bytes_cmp") fn g(a: &[Byte], ls: Int, ll: Int, b: &[Int], rs: Int, rl: Int) -> Int;"#,
        r#"@intrinsic("bytes_cmp") fn g(a: &mut [Byte], ls: Int, ll: Int, b: &[Byte], rs: Int, rl: Int) -> Int;"#,
        r#"@intrinsic("bytes_cmp") fn g(a: &[Byte], ls: Int, ll: Int, b: &[Byte], rs: Int, rl: Int) -> Bool;"#,
        r#"@intrinsic("bytes_cmp") fn g(a: &[Byte], b: &[Byte]) -> Int;"#,
    ] {
        let error = VbcCodegen::new()
            .compile_module(&Parser::new(bad).parse_module().unwrap())
            .unwrap_err();
        assert!(
            error.span.is_some() && error.to_string().contains("requires ("),
            "{bad} => {error}"
        );
    }
}

#[test]
fn register_envelope_version_gate_and_aliasing_are_checked() {
    let ast = Parser::new(PROGRAM).parse_module().unwrap();

    // Pre-2.160 module version must reject BytesFindByte / BytesCmp.
    let mut old = VbcCodegen::new().compile_module(&ast).unwrap();
    old.header.version_minor = verum_vbc::format::BYTES_SPAN_OPS_VERSION - 1;
    let scan = old.find_function_by_name("application.scan").unwrap();
    let mut vm_old = Interpreter::new(old.into());
    let obj = vm_old.state.heap.alloc_byte_literal(b"abc").unwrap();
    assert!(
        vm_old
            .execute_function_with_args(
                scan,
                &[
                    Value::from_ptr(obj.as_ptr()),
                    Value::from_i64(0),
                    Value::from_i64(3),
                    Value::from_i64(b'b' as i64),
                ],
            )
            .is_err()
    );

    // Wide register destination (300 = 0x81, 0x2c), aliasing dst==haystack (0),
    // and malformed encodings.
    for (operands, expect_ok) in [
        (&[0u8, 0, 1, 2, 3][..], true),        // dst aliases haystack
        (&[3u8, 0, 1, 2, 3][..], true),        // dst aliases needle
        (&[0x81, 0x2c, 0, 1, 2, 3][..], true), // wide dst = r300
        (&[0x80, 0, 0, 1, 2, 3][..], false),   // non-canonical wide reg 0
        (&[0x81, 0x2d, 0, 1, 2, 3][..], false),// r301 >= reg_count(301)
        (&[0, 0, 1, 2][..], false),            // truncated (4 regs)
        (&[0, 0, 1, 2, 3, 0][..], false),      // trailing garbage
    ] {
        let mut module = VbcCodegen::new().compile_module(&ast).unwrap();
        let entry = module.find_function_by_name("application.scan").unwrap();
        let start = module.bytecode.len();
        let op = I::MemExtended {
            sub_op: MemSubOpcode::BytesFindByte.to_byte(),
            operands: operands.to_vec(),
        };
        let ret_reg = if operands[0] == 0x81 { 300 } else { operands[0] as u16 };
        let ret = I::Ret { value: Reg(ret_reg) };
        for instr in [op, ret] {
            encode_instruction(&instr, &mut module.bytecode);
        }
        let f = &mut module.functions[entry.0 as usize];
        f.bytecode_offset = start as u32;
        f.bytecode_length = (module.bytecode.len() - start) as u32;
        f.register_count = 301;
        f.instructions = None;
        let mut vm = Interpreter::new(module.into());
        let obj = vm.state.heap.alloc_byte_literal(b"abc").unwrap();
        let res = vm.execute_function_with_args(
            entry,
            &[
                Value::from_ptr(obj.as_ptr()),
                Value::from_i64(0),
                Value::from_i64(3),
                Value::from_i64(b'c' as i64),
            ],
        );
        if expect_ok {
            assert_eq!(res.unwrap().try_as_i64(), Some(2), "{operands:?}");
        } else {
            assert!(res.is_err(), "{operands:?}");
        }
    }
}

#[test]
fn list_slices_stride1_and_stride8_and_cbgr_revocation_are_enforced() {
    let ast = Parser::new(PROGRAM).parse_module().unwrap();
    let mut module = VbcCodegen::new().compile_module(&ast).unwrap();
    let scan = module.find_function_by_name("application.scan").unwrap();
    let cmp = module.find_function_by_name("application.cmp_span").unwrap();
    let shared = module.intern_string("as_slice");

    let mut add_fn = |name: &str, arity: usize, body: &[I]| {
        let name = module.intern_string(name);
        let start = module.bytecode.len();
        for op in body {
            encode_instruction(op, &mut module.bytecode);
        }
        module.add_function(FunctionDescriptor {
            id: FunctionId(module.functions.len() as u32),
            name,
            params: (0..arity).map(|_| ParamDescriptor::default()).collect(),
            register_count: 3,
            bytecode_offset: start as u32,
            bytecode_length: (module.bytecode.len() - start) as u32,
            ..Default::default()
        })
    };
    let view = add_fn(
        "view",
        1,
        &[
            I::CallM {
                dst: Reg(2),
                receiver: Reg(0),
                method_id: shared.0,
                args: RegRange::new(Reg(0), 0),
            },
            I::Ret { value: Reg(2) },
        ],
    );
    let grow = add_fn(
        "grow",
        2,
        &[
            I::ListPush {
                list: Reg(0),
                val: Reg(1),
            },
            I::Ret { value: Reg(0) },
        ],
    );

    for kind in [TypeId::LIST, TypeId::BYTE_LIST] {
        let mut vm = Interpreter::new(module.clone().into());
        let bytes = [0x01u8, 0x80, 0xff];
        let width = kind.list_storage_stride().unwrap() as usize;
        let backing = vm
            .state
            .heap
            .alloc_with_init(kind, bytes.len() * width, |data| {
                if width == 1 {
                    data.copy_from_slice(&bytes);
                } else {
                    for (slot, n) in data.chunks_exact_mut(width).zip(bytes) {
                        slot.copy_from_slice(
                            &Value::from_i64(i64::from(n)).to_bits().to_ne_bytes(),
                        );
                    }
                }
            })
            .unwrap();
        let len = Value::from_i64(bytes.len() as i64);
        let fields = [len, len, Value::from_ptr(backing.as_ptr())];
        let owner = vm
            .state
            .heap
            .alloc_with_init(kind, std::mem::size_of_val(&fields), |data| {
                for (slot, field) in data.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                    slot.copy_from_slice(&field.to_bits().to_ne_bytes());
                }
            })
            .unwrap();
        let list = Value::from_ptr(owner.as_ptr());
        let slice = vm.execute_function_with_args(view, &[list]).unwrap();

        // Both find_byte and cmp work across stride-1 and stride-8 slices.
        assert_eq!(
            vm.execute_function_with_args(
                scan,
                &[slice, Value::from_i64(0), Value::from_i64(3), Value::from_i64(0x80)]
            )
            .unwrap()
            .try_as_i64(),
            Some(1)
        );
        let lit = vm.state.heap.alloc_byte_literal(&[0x01, 0x7f, 0xff]).unwrap();
        assert_eq!(
            vm.execute_function_with_args(
                cmp,
                &[
                    slice,
                    Value::from_i64(0),
                    Value::from_i64(3),
                    Value::from_ptr(lit.as_ptr()),
                    Value::from_i64(0),
                    Value::from_i64(3),
                ]
            )
            .unwrap()
            .try_as_i64(),
            Some(1) // 0x80 > 0x7f unsigned
        );

        // Mutating/reallocating the owner invalidates the borrowed slice via CBGR.
        vm.execute_function_with_args(grow, &[list, Value::from_i64(42)])
            .unwrap();
        assert!(matches!(
            vm.execute_function_with_args(
                scan,
                &[slice, Value::from_i64(0), Value::from_i64(3), Value::from_i64(0x80)]
            ),
            Err(InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ..
            })
        ));
        assert!(matches!(
            vm.execute_function_with_args(
                cmp,
                &[
                    slice,
                    Value::from_i64(0),
                    Value::from_i64(3),
                    Value::from_ptr(lit.as_ptr()),
                    Value::from_i64(0),
                    Value::from_i64(3),
                ]
            ),
            Err(InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ..
            })
        ));
    }
}
