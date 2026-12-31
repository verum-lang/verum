//! Only a sealed producer, consumer and completed owning destructor may
//! retire the managed backing. All bytecode runs on both dispatch paths.
use verum_common::{List, Maybe};
#[path = "detached_list_storage/indexed.rs"]
mod indexed;
#[path = "detached_list_storage/last_reader.rs"]
mod last_reader;
#[path = "detached_list_storage/loans.rs"]
mod loans;
#[path = "detached_list_storage/revoke.rs"]
mod revoke;
#[path = "detached_list_storage/previous.rs"]
mod previous;
#[path = "detached_list_storage/multiple.rs"]
mod multiple;
use verum_vbc::{
    bytecode::encode_instructions_with_fixup,
    instruction::{
        CbgrSubOpcode, CompareOp, Instruction as I, MemSubOpcode, Reg, RegRange, TextSubOpcode,
    },
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{
        CbgrTier, Mutability, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeParamId,
        TypeRef,
    },
};

#[derive(Clone, Copy, Debug)]
enum Wide {
    Private,
    DirectCall,
    ArgumentAlias,
    GenericCall,
    EmptyWitnesses,
    GenericAlias,
    GenericWrapper,
    Extents,
    ScalarMath,
    ColdMath(u8, u8),
    ColdText(TextSubOpcode, u8, u8),
    PriorLoan,
    ColdExport,
    HiddenWitness,
    HandlerLoan,
    UnreachableRead,
    ReadAfterDrop,
    ImplicitAfterDrop,
    OverBudget,
}

impl Wide {
    fn calls_observer(self) -> bool {
        matches!(
            self,
            Self::DirectCall
                | Self::ScalarMath
                | Self::ColdMath(..)
                | Self::ArgumentAlias
                | Self::GenericCall
                | Self::EmptyWitnesses
                | Self::GenericAlias
                | Self::GenericWrapper
        )
    }

    fn passes_alias(self) -> bool {
        matches!(self, Self::ArgumentAlias | Self::GenericAlias)
    }

    fn carries_witnesses(self) -> bool {
        matches!(
            self,
            Self::GenericCall | Self::GenericAlias | Self::GenericWrapper
        )
    }
}

#[derive(Clone, Copy, Debug)]
enum Prologue {
    Private,
    Loan,
    BranchBack,
    FallthroughBack,
}

#[derive(Clone, Copy, Debug)]
enum Entry {
    Private,
    DirectFrame,
    CachedFrame,
    DirectAlias,
    DirectIntercept,
    ReadReference,
    ReadOpaque,
    IndirectOwner,
    LateIndirect,
    WitnessedUnary,
    HiddenUnary,
    SkippedUnary,
    DisjointRecord,
    RecordCaught,
    RecordFault,
    NestedDrop,
    NestedBorrow,
    NestedCaught,
    NestedFault,
    PriorLoan,
    ColdExport,
    SkippedWitness,
    HiddenArgument,
}

const SIBLING_RECORD: TypeId = TypeId(7002);

impl Entry {
    fn has_record(self) -> bool {
        matches!(self, Self::DisjointRecord | Self::RecordCaught | Self::RecordFault)
    }
}

#[derive(Clone, Copy, Debug)]
enum Mode {
    Indexed(indexed::Case),
    Last(last_reader::Case),
    Wide(Wide),
    Outlined(Prologue),
    Entry(Entry),
    Private,
    Export,
    Borrow,
    Project,
    InspectInGlue,
    InspectStorage,
    InvalidStorage([u8; 3]),
    MutateAfterResize,
    NoResize,
    ThrowAfterResize,
}

fn append(m: &mut VbcModule, mut f: FunctionDescriptor, ops: &[I]) {
    f.has_source_body = true;
    f.register_count = f.register_count.max(8);
    f.id = FunctionId(m.functions.len() as u32);
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
    m.add_function(f);
}

fn fixture(mode: Mode, verified: bool) -> Interpreter {
    build(mode, verified, None)
}

fn build(mode: Mode, verified: bool, byte_reader: Maybe<loans::Case>) -> Interpreter {
    let mut m = VbcModule::new("core.collections.list".into());
    let owner = TypeRef::Instantiated {
        base: TypeId(7001),
        args: vec![TypeRef::Concrete(TypeId::INT)],
    };
    let mut descriptor = TypeDescriptor {
        name: m.intern_string("List"),
        id: TypeId(7001),
        kind: TypeKind::Record,
        drop_fn: Some(2),
        ..Default::default()
    };
    descriptor.type_params.push(TypeParamDescriptor {
        id: TypeParamId(0),
        ..Default::default()
    });
    if byte_reader.is_some() {
        descriptor.origin_module = Some(m.intern_string("core.collections.list"));
    }
    m.types.push(descriptor);
    let mut caller = FunctionDescriptor::new(m.intern_string("consume"));
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = List::from(vec![
        I::Call {
            func_id: 1,
            dst: Reg(1),
            args: RegRange::new(Reg(0), 0),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(4),
        },
    ]);
    match mode {
        Mode::Export => ops.push(I::GetF {
            obj: Reg(2),
            field_idx: 2,
            dst: Reg(6),
        }),
        Mode::Borrow => ops.push(I::Ref {
            src: Reg(2),
            dst: Reg(6),
        }),
        Mode::Project => ops.push(I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefListElement as u8,
            operands: [6, 2, 4, 1].into_iter().collect(),
        }),
        _ => {}
    }
    let mut binding = Reg(3);
    if let Mode::Entry(case) = mode {
        caller.register_count = 9;
        // A completed call before the producer, followed by disjoint
        // text reads and a second list with its own nested destructor.
        ops.insert(
            0,
            I::LoadI {
                dst: Reg(6),
                value: 42,
            },
        );
        ops.insert(
            1,
            I::CallM {
                dst: Reg(7),
                receiver: Reg(6),
                method_id: m.intern_string("abs").0,
                args: RegRange::new(Reg(0), 0),
            },
        );
        if matches!(case, Entry::PriorLoan) {
            ops.insert(
                0,
                I::Ref {
                    src: binding,
                    dst: Reg(7),
                },
            );
        }
        if matches!(case, Entry::ReadReference | Entry::IndirectOwner) {
            if matches!(case, Entry::IndirectOwner) {
                // Keep the illegal address on a cold path.
                ops.push(I::Jmp { offset: 4 });
            }
            ops.extend([
                I::Ref {
                    dst: Reg(7),
                    src: if matches!(case, Entry::IndirectOwner) {
                        binding
                    } else {
                        Reg(5)
                    },
                },
                I::ChkRef { ref_reg: Reg(7) },
                I::Deref { dst: Reg(6), ref_reg: Reg(7) },
            ]);
        }
        if matches!(case, Entry::ReadOpaque) {
            // The interpreter can dereference an immediate as an identity.
            // This establishes no register address for the ownership proof.
            ops.push(I::Deref { dst: Reg(6), ref_reg: Reg(5) });
        }
        ops.push(I::TextExtended {
            sub_op: TextSubOpcode::IntToText as u8,
            operands: vec![6, 5],
        });
        if matches!(case, Entry::WitnessedUnary | Entry::HiddenUnary | Entry::SkippedUnary) {
            if matches!(case, Entry::SkippedUnary) {
                // A later successful unary call cannot pay the debt of
                // a distinct, bypassed site on the same receiver.
                ops.push(I::Jmp { offset: 3 });
            }
            ops.extend([
                I::SetCallWitness {
                    type_args: vec![TypeRef::Concrete(TypeId::INT)],
                },
                I::CallM {
                    dst: Reg(7),
                    receiver: Reg(6),
                    method_id: m.intern_string("trim").0,
                    args: RegRange::new(
                        if matches!(case, Entry::HiddenUnary) { binding } else { Reg(0) },
                        0,
                    ),
                },
            ]);
        }
        ops.extend([
            I::CallM {
                dst: Reg(7),
                receiver: Reg(6),
                method_id: m.intern_string("trim").0,
                args: RegRange::new(Reg(0), 0),
            },
            I::CallM {
                dst: Reg(8),
                receiver: Reg(6),
                method_id: m.intern_string("starts_with").0,
                args: RegRange::new(Reg(7), u8::from(!matches!(case, Entry::HiddenArgument))),
            },
            I::NewList {
                dst: Reg(6),
                capacity_hint: 4,
            },
            I::RefLocal {
                dst: Reg(7),
                src: Reg(6),
            },
        ]);
        if matches!(
            case,
            Entry::NestedDrop | Entry::NestedBorrow | Entry::NestedCaught | Entry::NestedFault
        ) {
            // A distinct callee drops its own storage before returning.
            // The second variant gives the callee access to our owner.
            let argument = if matches!(case, Entry::NestedBorrow) {
                binding
            } else {
                Reg(5)
            };
            ops.push(I::CallG {
                func_id: 4,
                dst: Reg(8),
                type_args: Default::default(),
                args: RegRange::new(argument, 1),
            });
        }
        if matches!(
            case,
            Entry::DirectFrame | Entry::CachedFrame | Entry::DirectAlias | Entry::DirectIntercept
        ) {
            ops.push(I::Call {
                func_id: 4,
                dst: Reg(8),
                args: match case {
                    Entry::DirectAlias => RegRange::new(binding, 1),
                    Entry::DirectIntercept => RegRange::new(Reg(0), 0),
                    _ => RegRange::new(Reg(5), 1),
                },
            });
        }
        if matches!(case, Entry::ColdExport) {
            ops.extend([
                I::Jmp { offset: 2 },
                I::GetF {
                    obj: Reg(2),
                    field_idx: 2,
                    dst: Reg(8),
                },
            ]);
        }
        if matches!(case, Entry::SkippedWitness) {
            ops.extend([
                I::LoadFalse { dst: Reg(8) },
                I::JmpIf {
                    cond: Reg(8),
                    offset: 2,
                },
            ]);
        }
        ops.extend([
            I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::INT)],
            },
            I::CallM {
                method_id: m.intern_string("push").0,
                dst: Reg(8),
                receiver: Reg(7),
                args: RegRange::new(Reg(5), 1),
            },
            I::DropTyped {
                src: Reg(6),
                type_ref: owner.clone(),
            },
        ]);
        if case.has_record() {
            // r7 addressed the sibling list in r6. Use a distinct slot for
            // the record and never expose the returned list to its Drop.
            ops.push(I::New {
                dst: Reg(8),
                type_id: SIBLING_RECORD.0,
                field_count: 0,
            });
            if matches!(case, Entry::RecordCaught) {
                ops.push(I::TryBegin { handler_offset: 4 });
            }
            ops.push(I::DropTyped {
                src: Reg(8),
                type_ref: TypeRef::Concrete(SIBLING_RECORD),
            });
            if matches!(case, Entry::RecordCaught) {
                ops.extend([
                    I::TryEnd,
                    I::Jmp { offset: 2 },
                    // Returning this exact payload proves we took the handler
                    // before reaching the original owner's normal Drop.
                    I::GetException { dst: Reg(5) },
                ]);
            }
        }
    }
    if let Mode::Wide(case) = mode {
        caller.register_count = 160;
        binding = Reg(130);
        if matches!(case, Wide::PriorLoan) {
            ops.insert(
                0,
                I::Ref {
                    dst: Reg(7),
                    src: binding,
                },
            );
        }
        ops.push(I::Mov {
            dst: binding,
            src: Reg(3),
        });
        ops.push(I::Len {
            dst: Reg(6),
            arr: binding,
            type_hint: 1,
        });
        // The unrelated computation uses the high registers. A plain
        // unary intrinsic must consume just the declared receiver.
        let count = if matches!(case, Wide::OverBudget) {
            2100
        } else {
            1100
        };
        for i in 0..count {
            ops.push(I::LoadI {
                dst: Reg(140),
                value: i,
            });
        }
        if matches!(case, Wide::HiddenWitness) {
            // Even an untaken staging site can change dispatch. No
            // dynamic miss on the real path can catch this counterexample.
            ops.push(I::Jmp { offset: 3 });
            ops.push(I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::INT)],
            });
            ops.push(I::CallM {
                dst: Reg(141),
                receiver: Reg(140),
                method_id: m.intern_string("abs").0,
                args: RegRange::new(Reg(0), 0),
            });
        }
        if matches!(case, Wide::ScalarMath | Wide::ColdMath(..)) {
            let log = |dst, src| I::MathExtended {
                sub_op: verum_vbc::instruction::MathSubOpcode::LogF64 as u8,
                operands: vec![dst, src],
            };
            ops.push(I::LoadK {
                dst: Reg(6),
                const_id: m.add_constant(verum_vbc::module::Constant::Float(2.0)).0,
            });
            m.header.constant_pool_count = m.constants.len() as u32;
            ops.push(log(7, 6));
            ops.push(I::LoadI {
                dst: Reg(141),
                value: 2,
            });
            if let Wide::ColdMath(dst, src) = case {
                ops.extend([I::Jmp { offset: 2 }, log(dst, src)]);
            }
        } else {
            ops.push(I::CallM {
                dst: Reg(141),
                receiver: Reg(140),
                method_id: m.intern_string("abs").0,
                args: RegRange::new(Reg(0), 0),
            });
        }
        if matches!(case, Wide::Extents | Wide::ColdText(..)) {
            use TextSubOpcode::*;
            let text = |op: TextSubOpcode, dst, src| I::TextExtended {
                sub_op: op as u8,
                operands: vec![dst, src],
            };
            // The inlined "42" does not allocate. A cold query still has
            // to prove both operands, and a view is not a scalar extent.
            ops.extend([
                text(IntToText, 6, 5),
                text(ByteLen, 7, 6),
                text(IsEmpty, 7, 6),
                text(Capacity, 7, 6),
            ]);
            if let Wide::ColdText(op, dst, src) = case {
                ops.extend([I::Jmp { offset: 2 }, text(op, dst, src)]);
            }
        }
        if case.calls_observer() {
            ops.push(I::LoadI {
                dst: Reg(129),
                value: 5,
            });
            let args = RegRange::new(
                if case.passes_alias() {
                    Reg(129)
                } else {
                    Reg(140)
                },
                2,
            );
            ops.push(if matches!(
                case,
                Wide::DirectCall | Wide::ArgumentAlias | Wide::ScalarMath | Wide::ColdMath(..)
            ) {
                I::Call {
                    dst: Reg(142),
                    func_id: 4,
                    args,
                }
            } else {
                I::CallG {
                    dst: Reg(142),
                    func_id: 4,
                    type_args: if case.carries_witnesses() {
                        vec![TypeRef::Concrete(TypeId::INT)]
                    } else {
                        Default::default()
                    },
                    args,
                }
            });
        }
        if matches!(case, Wide::Private | Wide::HandlerLoan) {
            ops.push(I::TryBegin { handler_offset: 3 });
            ops.push(I::TryEnd);
            if matches!(case, Wide::HandlerLoan) {
                // A handler doing ordinary work must take the exception
                // explicitly, then throw it again. RethrowException is
                // reserved for a straight-line cleanup-only handler.
                ops.extend([
                    I::Jmp { offset: 4 },
                    I::GetException { dst: Reg(6) },
                    I::Ref {
                        dst: Reg(7),
                        src: binding,
                    },
                    I::Throw { error: Reg(6) },
                ]);
            } else {
                ops.extend([
                    I::Jmp { offset: 3 },
                    I::DropTyped {
                        src: binding,
                        type_ref: owner.clone(),
                    },
                    I::RethrowException,
                ]);
            }
        }
        if matches!(case, Wide::ColdExport) {
            ops.push(I::Jmp { offset: 2 });
            ops.push(I::GetF {
                dst: Reg(6),
                obj: binding,
                field_idx: 2,
            });
        }
    }
    if matches!(mode, Mode::Outlined(Prologue::BranchBack)) {
        // The data path never takes this edge. Its target is the first
        // initializer immediately after the cleanup and return.
        ops.extend([
            I::LoadFalse { dst: Reg(7) },
            I::JmpIf {
                cond: Reg(7),
                offset: 3,
            },
        ]);
    }
    ops.push(I::DropTyped {
        src: binding,
        type_ref: owner.clone(),
    });
    if matches!(mode, Mode::Entry(Entry::LateIndirect)) {
        ops.push(I::Deref { dst: Reg(6), ref_reg: Reg(5) });
    }
    if let Mode::Wide(
        case @ (Wide::ReadAfterDrop | Wide::ImplicitAfterDrop | Wide::UnreachableRead),
    ) = mode
    {
        // A control edge depends on the actual element (42). Only a jump
        // without a fallthrough removes the read from the entire graph.
        ops.push(I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(7),
            a: Reg(4),
            b: Reg(5),
        });
        ops.push(if matches!(case, Wide::UnreachableRead) {
            I::Jmp { offset: 2 }
        } else {
            I::JmpIf {
                cond: Reg(7),
                offset: 2,
            }
        });
        ops.push(if matches!(case, Wide::ImplicitAfterDrop) {
            // The range is formally empty, but the fallback may read its
            // first register. There is no live grant left to revoke.
            I::CallM {
                dst: Reg(6),
                receiver: Reg(140),
                method_id: m.intern_string("contains").0,
                args: RegRange::new(Reg(1), 0),
            }
        } else {
            I::Len {
                dst: Reg(6),
                arr: Reg(1),
                type_hint: 1,
            }
        });
    }
    ops.push(I::Ret {
        value: if matches!(mode, Mode::Export) {
            Reg(6)
        } else {
            Reg(5)
        },
    });
    if let Mode::Outlined(prologue) = mode {
        if matches!(prologue, Prologue::FallthroughBack) {
            ops.push(I::Nop);
        }
        // Entry jumps over the body. The prologue returns directly to
        // the producing Call, and must never run after its publication.
        ops.insert(
            0,
            I::Jmp {
                offset: ops.len() as i32 + 1,
            },
        );
        if matches!(prologue, Prologue::Loan) {
            // Clear the live reference so only the static proof can
            // rule out an address hidden before the call.
            ops.extend([
                I::Ref {
                    dst: Reg(7),
                    src: binding,
                },
                I::LoadUnit { dst: Reg(7) },
            ]);
        }
        ops.push(I::LoadUnit { dst: binding });
        ops.push(I::Jmp {
            offset: 1 - ops.len() as i32,
        });
    }
    if let Some(case) = byte_reader {
        loans::install(&mut m, caller, &owner, case);
    } else if let Mode::Last(case) = mode {
        last_reader::install(&mut m, caller, &owner, case);
    } else if let Mode::Indexed(case) = mode {
        indexed::install(&mut m, caller, &owner, case);
    } else {
        append(&mut m, caller, &ops);
        let mut make = FunctionDescriptor::new(m.intern_string("produce"));
        make.return_type = owner.clone();
        let method_id = m.intern_string("push").0;
        append(
            &mut m,
            make,
            &[
                I::NewList {
                    dst: Reg(0),
                    capacity_hint: 4,
                },
                I::Mov {
                    dst: Reg(1),
                    src: Reg(0),
                },
                I::LoadI {
                    dst: Reg(3),
                    value: 42,
                },
                I::RefLocal {
                    dst: Reg(2),
                    src: Reg(1),
                },
                I::CallM {
                    method_id,
                    dst: Reg(4),
                    receiver: Reg(2),
                    args: RegRange::new(Reg(3), 1),
                },
                I::Ret { value: Reg(1) },
            ],
        );
    }
    let mut glue = FunctionDescriptor::new(m.intern_string("retire"));
    let receiver = TypeRef::Reference {
        inner: Box::new(owner.clone()),
        mutability: Mutability::Mutable,
        tier: CbgrTier::Tier0,
    };
    glue.params.push(ParamDescriptor {
        name: m.intern_string("self"),
        type_ref: receiver.clone(),
        ..Default::default()
    });
    glue.semantic_params = Some(vec![Some(receiver)].into());
    let mut ops = List::new();
    if matches!(mode, Mode::InspectInGlue) {
        ops.push(I::GetF {
            obj: Reg(0),
            field_idx: 2,
            dst: Reg(5),
        });
    }
    ops.push(I::LoadI {
        dst: Reg(1),
        value: 0,
    });
    ops.push(I::SetF {
        obj: Reg(0),
        field_idx: 0,
        value: Reg(1),
    });
    if !matches!(mode, Mode::NoResize | Mode::Last(last_reader::Case::NoResize)) {
        ops.push(I::CallG {
            dst: Reg(2),
            func_id: 3,
            type_args: vec![],
            args: RegRange::new(Reg(0), 2),
        });
    }
    if matches!(
        mode,
        Mode::MutateAfterResize | Mode::Last(last_reader::Case::MutateAfterResize)
    ) {
        // The resize did commit, but the final state of the owner is
        // inconsistent. A normal RetV cannot certify that transaction.
        ops.push(I::LoadI {
            dst: Reg(1),
            value: 1,
        });
        ops.push(I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(1),
        });
    }
    ops.push(if matches!(
        mode,
        Mode::ThrowAfterResize | Mode::Entry(Entry::NestedFault) | Mode::Last(last_reader::Case::ThrowAfterResize)
    ) {
        I::Throw { error: Reg(1) }
    } else {
        I::RetV
    });
    append(&mut m, glue, &ops);
    let mut leaf = FunctionDescriptor::new(m.intern_string("shrink"));
    leaf.return_type = TypeRef::Concrete(TypeId::BOOL);
    for (name, ty) in [
        ("list", owner.clone()),
        ("capacity", TypeRef::Concrete(TypeId::INT)),
    ] {
        leaf.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: ty,
            ..Default::default()
        });
    }
    let mut body = List::new();
    if matches!(mode, Mode::InspectStorage) {
        body.push(I::Mov {
            dst: Reg(3),
            src: Reg(0),
        });
        body.push(I::GetF {
            obj: Reg(3),
            field_idx: 2,
            dst: Reg(4),
        });
    }
    if let Mode::InvalidStorage(operands) = mode {
        // The normal resize still runs. A second possible storage edge
        // on a cold branch must prove its own owner and exact operands.
        body.push(I::Jmp { offset: 2 });
        body.push(I::MemExtended {
            sub_op: MemSubOpcode::ListStorageRead as u8,
            operands: operands.into_iter().collect(),
        });
    }
    body.push(I::MemExtended {
        sub_op: MemSubOpcode::ListStorageResize as u8,
        operands: [2, 0, 1].into_iter().collect(),
    });
    body.push(I::Ret { value: Reg(2) });
    append(&mut m, leaf, &body);
    if let Some(case) = byte_reader {
        loans::reader(&mut m, &owner, case);
    }
    if let Mode::Last(last_reader::Case::UncachedDirect)
    | Mode::Indexed(_)
    | Mode::Entry(Entry::DirectFrame | Entry::CachedFrame | Entry::DirectAlias) = mode
    {
        // An unused type parameter keeps the actual frame out of the
        // monomorphic direct-call cache. The range still has one input.
        let mut helper = FunctionDescriptor::new(m.intern_string("observe_argument"));
        if !matches!(mode, Mode::Entry(Entry::CachedFrame)) {
            helper.is_generic = true;
            helper.type_params.push(TypeParamDescriptor {
                id: TypeParamId(0),
                name: m.intern_string("T"),
                ..Default::default()
            });
        }
        helper.params.push(ParamDescriptor {
            name: m.intern_string("n"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        helper.return_type = TypeRef::Concrete(TypeId::INT);
        append(&mut m, helper, &[I::Nop, I::Ret { value: Reg(0) }]);
    } else if let Mode::Last(last_reader::Case::Constant) | Mode::Entry(Entry::DirectIntercept) = mode {
        // Only the executed zero-input constant producer can succeed here.
        let mut helper = FunctionDescriptor::new(m.intern_string("Text.new"));
        helper.return_type = TypeRef::Concrete(TypeId::TEXT);
        append(&mut m, helper, &[I::LoadI { dst: Reg(0), value: 7 }, I::Throw { error: Reg(0) }]);
    }
    if let Mode::Wide(case) = mode {
        assert!(m.functions[0].bytecode_length > 4096);
        if case.calls_observer() {
            // Two arguments bypass this particular unary intercept. The
            // proof still cannot grant a wrapper a closed-frame contract.
            let name = if matches!(case, Wide::GenericWrapper) {
                "Heap.into_raw"
            } else {
                "observe_arguments"
            };
            let mut observer = FunctionDescriptor::new(m.intern_string(name));
            observer.return_type = TypeRef::Concrete(TypeId::INT);
            if case.carries_witnesses() {
                observer.is_generic = true;
                observer.type_params.push(TypeParamDescriptor {
                    id: TypeParamId(0),
                    name: m.intern_string("T"),
                    ..Default::default()
                });
            }
            for name in ["first", "second"] {
                observer.params.push(ParamDescriptor {
                    name: m.intern_string(name),
                    type_ref: if name == "second" && case.passes_alias() {
                        owner.clone()
                    } else {
                        TypeRef::Concrete(TypeId::INT)
                    },
                    ..Default::default()
                });
            }
            append(&mut m, observer, &[I::Ret { value: Reg(0) }]);
        }
    }
    if let Mode::Entry(
        case @ (Entry::NestedDrop | Entry::NestedBorrow | Entry::NestedCaught | Entry::NestedFault),
    ) = mode {
        let mut helper = FunctionDescriptor::new(m.intern_string("release_local"));
        helper.return_type = TypeRef::Concrete(TypeId::INT);
        helper.params.push(ParamDescriptor {
            name: m.intern_string("input"),
            type_ref: if matches!(case, Entry::NestedBorrow) {
                owner.clone()
            } else {
                TypeRef::Concrete(TypeId::INT)
            },
            ..Default::default()
        });
        let mut helper_ops = List::from(vec![
            I::NewList {
                dst: Reg(1),
                capacity_hint: 4,
            },
            I::DropTyped {
                src: Reg(1),
                type_ref: owner.clone(),
            },
        ]);
        if matches!(case, Entry::NestedCaught) {
            // A successful child destructor is followed by an unwind
            // in the enclosing callee. It returns normally to the owner.
            // Consuming the exception must not resurrect its permission.
            helper_ops.extend([
                I::TryBegin { handler_offset: 2 },
                I::Throw { error: Reg(0) },
                I::GetException { dst: Reg(2) },
            ]);
        } else {
            helper_ops.push(I::LoadI {
                dst: Reg(2),
                value: 4,
            });
        }
        helper_ops.push(I::Ret { value: Reg(2) });
        append(&mut m, helper, &helper_ops);
    }
    if let Mode::Entry(case) = mode
        && case.has_record()
    {
        let name = m.intern_string("Sibling");
        m.types.push(TypeDescriptor {
            name,
            id: SIBLING_RECORD,
            kind: TypeKind::Record,
            drop_fn: Some(m.functions.len() as u32),
            ..Default::default()
        });
        let mut drop = FunctionDescriptor::new(m.intern_string("release_sibling"));
        let receiver = TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(SIBLING_RECORD)),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier0,
        };
        drop.params.push(ParamDescriptor {
            name: m.intern_string("self"),
            type_ref: receiver.clone(),
            ..Default::default()
        });
        drop.semantic_params = Some(vec![Some(receiver)].into());
        let body = if matches!(case, Entry::DisjointRecord) {
            [I::LoadUnit { dst: Reg(1) }, I::Ret { value: Reg(1) }]
        } else {
            [I::LoadI { dst: Reg(1), value: 73 }, I::Throw { error: Reg(1) }]
        };
        append(&mut m, drop, &body);
    }
    if let Mode::Last(last_reader::Case::Forward { physical }) = mode {
        last_reader::install_forward(&mut m, physical);
    }
    if let Mode::Last(last_reader::Case::Numeric) = mode {
        last_reader::install_numeric(&mut m);
    }
    if let Mode::Last(last_reader::Case::NumericMethod { generic }) = mode {
        last_reader::install_numeric_method(&mut m, generic);
    }
    if let Mode::Last(last_reader::Case::NumericContext) = mode {
        last_reader::install_numeric_method(&mut m, false);
        m.functions[4].contexts.push(verum_vbc::types::ContextRef(0));
    }
    m.header.function_table_count = m.functions.len() as u32;
    m.header.type_table_count = m.types.len() as u32;
    let mut vm = if verified {
        InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap()
    } else {
        Interpreter::try_new_validated(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

#[test]
fn closed_entry_retains_only_sealed_operands_across_sibling_cleanup() {
    for case in [
        Entry::Private,
        Entry::ReadReference,
        Entry::ReadOpaque,
        Entry::DirectFrame,
        Entry::CachedFrame,
        Entry::DirectAlias,
        Entry::DirectIntercept,
        Entry::IndirectOwner,
        Entry::LateIndirect,
        Entry::WitnessedUnary,
        Entry::HiddenUnary,
        Entry::SkippedUnary,
        Entry::NestedDrop,
        Entry::NestedBorrow,
        Entry::NestedCaught,
        Entry::PriorLoan,
        Entry::ColdExport,
        Entry::SkippedWitness,
    ] {
        let observations = [false, true].map(|verified| {
            let mut vm = fixture(Mode::Entry(case), verified);
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(42), "{case:?}");
            let after = vm.state.heap.stats();
            (
                vm.state.global_instruction_count,
                after.total_allocs - before.total_allocs,
                after.total_frees - before.total_frees,
            )
        });
        let [(steps, allocs, frees), actual] = observations;
        let extra = u64::from(matches!(
            case,
            Entry::Private
                | Entry::NestedDrop
                | Entry::ReadReference
                | Entry::WitnessedUnary
                | Entry::DirectFrame
                | Entry::CachedFrame
        ));
        assert_eq!(actual, (steps, allocs, frees + extra), "{case:?}");
    }
}

#[test]
fn undeclared_prefix_operand_cannot_be_consumed_or_prove_last_use() {
    use verum_vbc::interpreter::InterpreterError;

    // The fixture keeps a valid string in args.start, but declares zero
    // arguments. Neither dispatch path may read it or release the backing.
    let observed = [false, true].map(|verified| {
        let mut vm = fixture(Mode::Entry(Entry::HiddenArgument), verified);
        let before = vm.state.heap.stats().clone();
        let error = vm.execute_function(FunctionId(0)).unwrap_err();
        assert!(
            matches!(&error, InterpreterError::Panic { message }
                if message.contains("method 'starts_with' not found")),
            "{error:?}",
        );
        let after = vm.state.heap.stats();
        (
            vm.state.global_instruction_count,
            after.total_allocs - before.total_allocs,
            after.total_frees - before.total_frees,
        )
    });
    assert_eq!(observed[0], observed[1]);
}

#[test]
fn disjoint_record_drop_restores_only_a_normal_return_on_each_entry() {
    let run = |vm: &mut Interpreter, expected| {
        let before = vm.state.heap.stats().clone();
        let start = vm.state.global_instruction_count;
        let result = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(result.try_as_i64(), Some(expected));
        assert_eq!(vm.state.call_stack.depth(), 0);
        let after = vm.state.heap.stats();
        (
            vm.state.global_instruction_count - start,
            after.total_allocs - before.total_allocs,
            after.total_frees - before.total_frees,
        )
    };
    for verified in [false, true] {
        let mut baseline = fixture(Mode::Entry(Entry::Private), false);
        let mut normal = fixture(Mode::Entry(Entry::DisjointRecord), verified);
        let mut caught = fixture(Mode::Entry(Entry::RecordCaught), verified);
        for attempt in 0..3 {
            let (steps, allocs, frees) = run(&mut baseline, 42);
            // New, DropTyped and two instructions in the record's own Drop.
            // Only the verified normal return also retires the first backing.
            assert_eq!(
                run(&mut normal, 42),
                (steps + 4, allocs + 1, frees + 1 + u64::from(verified)),
                "normal verified={verified} attempt={attempt}"
            );
            // TryBegin and GetException are the two additional executed
            // instructions. Catching the payload cannot restore a grant.
            assert_eq!(
                run(&mut caught, 73),
                (steps + 6, allocs + 1, frees + 1),
                "caught verified={verified} attempt={attempt}"
            );
        }
    }
}

#[test]
fn escaping_record_drop_consumes_only_the_sibling_and_preserves_the_live_list() {
    use verum_vbc::interpreter::{InterpreterError, OBJECT_HEADER_SIZE};

    let [ordinary, checked] = [false, true].map(|verified| {
        let mut vm = fixture(Mode::Entry(Entry::RecordFault), verified);
        let before = vm.state.heap.stats().clone();
        let error = vm.execute_function(FunctionId(0)).unwrap_err();
        assert!(
            matches!(&error, InterpreterError::Panic { message } if message == "unhandled exception: 73"),
            "{error:?}"
        );
        assert_eq!(vm.state.call_stack.depth(), 1);
        assert_eq!(vm.state.call_stack.current().unwrap().function, FunctionId(0));
        assert!(vm.state.get_reg(Reg(8)).is_unit());
        let owner = vm.state.get_reg(Reg(3));
        assert_eq!(owner.to_bits(), vm.state.get_reg(Reg(1)).to_bits());
        let object = |value: verum_vbc::Value| {
            vm.state.heap.get_object(value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE)).unwrap()
        };
        let word = |bytes: &[u8]| verum_vbc::Value::from_bits(u64::from_ne_bytes(bytes.try_into().unwrap()));
        let buffer = word(&object(owner).data_slice()[16..24]);
        assert_eq!(word(&object(buffer).data_slice()[..8]).try_as_i64(), Some(42));
        let after = vm.state.heap.stats();
        // The earlier sibling List header and the failed record were
        // released. Its exception escaped before the returned List's Drop.
        assert_eq!(after.total_frees - before.total_frees, 2);
        (vm.state.global_instruction_count, after.total_allocs - before.total_allocs)
    });
    assert_eq!(checked, ordinary);
}

#[test]
fn nested_failure_does_not_authorize_the_suspended_backing() {
    use verum_vbc::interpreter::InterpreterError;

    let [ordinary, checked] = [false, true].map(|verified| {
        let mut vm = fixture(Mode::Entry(Entry::NestedFault), verified);
        let before = vm.state.heap.stats().clone();
        let error = vm.execute_function(FunctionId(0)).unwrap_err();
        assert!(
            matches!(&error, InterpreterError::Panic { message } if message.contains("unhandled exception")),
            "{error:?}"
        );
        // The synchronous destructor raised after its resize, and the
        // helper has consumed its slot. The root frame is still suspended.
        let frame = vm.state.call_stack.current().unwrap();
        assert_eq!(frame.function, FunctionId(4));
        assert_eq!(vm.state.call_stack.depth(), 2);
        assert!(vm.state.get_reg(Reg(1)).is_unit());
        let after = vm.state.heap.stats();
        assert!(after.total_frees > before.total_frees);
        (
            error.to_string(),
            vm.state.global_instruction_count,
            after.total_allocs - before.total_allocs,
            after.total_frees - before.total_frees,
        )
    });
    assert_eq!(checked, ordinary);
}

#[test]
fn cancelling_before_the_final_nested_return_never_publishes_a_retirement() {
    use verum_vbc::interpreter::InterpreterError;

    let mut complete = fixture(Mode::Entry(Entry::NestedDrop), false);
    let initial = complete.state.global_instruction_count;
    let result = complete.execute_function(FunctionId(0)).unwrap();
    assert_eq!(result.try_as_i64(), Some(42));
    let steps = complete.state.global_instruction_count - initial;
    assert!((3..128).contains(&steps));
    let mut blocked_at = None;
    let mut consecutive = 0;
    let mut nested_budget_cuts = 0;
    // The last outer Ret runs after the owning drop. Every earlier
    // cut must have exactly the ordinary number of physical frees.
    for budget in 1..steps - 1 {
        let [ordinary, checked] = [false, true].map(|verified| {
            let mut vm = fixture(Mode::Entry(Entry::NestedDrop), verified);
            let before = vm.state.heap.stats().clone();
            let max = vm.state.global_instruction_count + budget;
            vm.state.config.max_instructions = max;
            let error = vm.execute_function(FunctionId(0)).unwrap_err();
            assert!(
                matches!(
                    error,
                    InterpreterError::InstructionLimitExceeded { count, limit }
                    if limit == max && count == max + 1
                ),
                "budget={budget}, verified={verified}, error={error:?}"
            );
            let frame = vm.state.call_stack.current().unwrap();
            let suspended = (frame.function == FunctionId(4)
                && vm.state.call_stack.depth() == 2
                && vm.state.get_reg(Reg(1)).is_unit()
                && frame.pc != 0)
                .then_some(frame.pc);
            let after = vm.state.heap.stats();
            (
                suspended,
                frame.function,
                frame.pc,
                vm.state.global_instruction_count,
                after.total_allocs - before.total_allocs,
                after.total_frees - before.total_frees,
            )
        });
        assert_eq!(checked, ordinary, "budget={budget}");
        // The helper contains no loop. Consecutive budget failures
        // with the same resume PC and an already retired local slot
        // therefore require instructions inside the nested dispatch.
        if ordinary.0.is_some() {
            consecutive = if blocked_at == ordinary.0 { consecutive + 1 } else { 1 };
            nested_budget_cuts = nested_budget_cuts.max(consecutive);
        }
        blocked_at = ordinary.0;
    }
    assert!(nested_budget_cuts >= 3);
}

#[test]
fn closed_entry_is_revalidated_between_invocations_on_the_same_image() {
    check_reentry(Entry::Private);
    check_reentry(Entry::CachedFrame);
    check_reentry(Entry::DirectFrame);
}

fn check_reentry(case: Entry) {
    let mut vm = fixture(Mode::Entry(case), true);
    let mut args = [verum_vbc::Value::unit(); 7];
    // The first instruction overwrites this host seed. Looking for aliases
    // only when the producer returns would miss the earlier reference.
    args[6] = verum_vbc::Value::cbgr_regref(3, 0, false);
    let mut fresh = None;
    for seeded in [false, true, false] {
        let before = vm.state.heap.stats().clone();
        let steps = vm.state.global_instruction_count;
        let result = vm
            .execute_function_with_args(FunctionId(0), if seeded { &args } else { &[] })
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(42));
        let after = vm.state.heap.stats();
        let observed = (
            vm.state.global_instruction_count - steps,
            after.total_allocs - before.total_allocs,
            after.total_frees - before.total_frees,
        );
        let (steps, allocs, frees) = *fresh.get_or_insert(observed);
        assert_eq!(
            observed,
            (steps, allocs, if seeded { frees - 1 } else { frees })
        );
    }
}

#[test]
fn actual_detachment_survives_one_nested_drop_and_no_other_escape() {
    for mode in [
        Mode::Private,
        Mode::Outlined(Prologue::Private),
        Mode::Outlined(Prologue::Loan),
        Mode::Outlined(Prologue::BranchBack),
        Mode::Outlined(Prologue::FallthroughBack),
        Mode::Export,
        Mode::Borrow,
        Mode::Project,
        Mode::InspectInGlue,
        Mode::InspectStorage,
        Mode::InvalidStorage([0, 0, 1]), // overwrites owner
        Mode::InvalidStorage([2, 1, 1]), // reads unrelated storage
        Mode::InvalidStorage([2, 0, 0]), // uses owner as index
        Mode::MutateAfterResize,
        Mode::NoResize,
        Mode::ThrowAfterResize,
    ] {
        let mut counts = List::new();
        for verified in [false, true] {
            let mut vm = fixture(mode, verified);
            let before = vm.state.heap.stats().clone();
            let result = vm.execute_function(FunctionId(0));
            if matches!(mode, Mode::ThrowAfterResize) {
                assert!(result.is_err());
            } else {
                let value = result.unwrap().try_as_i64().unwrap();
                if matches!(mode, Mode::Export) {
                    let buf = vm.state.heap.get_object(value as *mut u8).unwrap();
                    assert_eq!(
                        verum_vbc::Value::from_bits(u64::from_ne_bytes(
                            buf.data_slice()[..8].try_into().unwrap()
                        ))
                        .try_as_i64(),
                        Some(42)
                    );
                } else {
                    assert_eq!(value, 42);
                }
            }
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 2, "{mode:?}");
            assert_eq!(
                after.total_frees - before.total_frees,
                if verified && matches!(mode, Mode::Private | Mode::Outlined(Prologue::Private)) {
                    2
                } else {
                    1
                },
                "{mode:?} verified={verified}"
            );
            counts.push(vm.state.global_instruction_count);
        }
        assert_eq!(counts[0], counts[1]);
    }
}

#[test]
fn wide_consumer_proves_the_complete_alias_set_and_fails_closed() {
    for case in [
        Wide::Private,
        Wide::DirectCall,
        Wide::ArgumentAlias,
        Wide::GenericCall,
        Wide::EmptyWitnesses,
        Wide::GenericAlias,
        Wide::GenericWrapper,
        Wide::Extents,
        Wide::ScalarMath,
        Wide::ColdMath(7, 2),
        Wide::ColdMath(2, 6),
        Wide::ColdText(TextSubOpcode::ByteLen, 7, 2),
        Wide::ColdText(TextSubOpcode::ByteLen, 2, 6),
        Wide::ColdText(TextSubOpcode::AsBytes, 7, 6),
        Wide::PriorLoan,
        Wide::ColdExport,
        Wide::HiddenWitness,
        Wide::HandlerLoan,
        Wide::UnreachableRead,
        Wide::ReadAfterDrop,
        Wide::ImplicitAfterDrop,
        Wide::OverBudget,
    ] {
        let mut counts = List::new();
        for verified in [false, true] {
            let mut vm = fixture(Mode::Wide(case), verified);
            for attempt in 0..3 {
                let before = vm.state.heap.stats().clone();
                let result = vm.execute_function(FunctionId(0)).unwrap();
                assert_eq!(result.try_as_i64(), Some(42));
                let stats = vm.state.heap.stats();
                // The first unresolved direct call revokes permission.
                // A cached ordinary frame may only inspect its own inputs.
                let detached = verified
                    && (matches!(
                        case,
                        Wide::Private
                            | Wide::UnreachableRead
                            | Wide::GenericCall
                            | Wide::EmptyWitnesses
                            | Wide::Extents
                            | Wide::ScalarMath
                    ) || attempt > 0 && matches!(case, Wide::DirectCall));
                assert_eq!(stats.total_allocs - before.total_allocs, 2, "{case:?}");
                assert_eq!(
                    stats.total_frees - before.total_frees,
                    if detached { 2 } else { 1 },
                    "{case:?} verified={verified} attempt={attempt}"
                );
            }
            counts.push(vm.state.global_instruction_count);
        }
        assert_eq!(counts[0], counts[1], "{case:?}");
    }
}

#[test]
fn structural_split_drop_distinguishes_private_and_exported_backings() {
    use verum_vbc::module::Constant;
    for export in [false, true] {
        let mut m = VbcModule::new("split_entry".into());
        let mut f = FunctionDescriptor::new(m.intern_string("run"));
        f.return_type = TypeRef::Concrete(TypeId::INT);
        let text = m.intern_string("a/b");
        let sep = m.intern_string("/");
        let text = m.add_constant(Constant::String(text));
        let sep = m.add_constant(Constant::String(sep));
        append(
            &mut m,
            f,
            &[
                I::LoadK {
                    dst: Reg(1),
                    const_id: text.0,
                },
                I::LoadK {
                    dst: Reg(2),
                    const_id: sep.0,
                },
                I::TextExtended {
                    sub_op: TextSubOpcode::Split as u8,
                    operands: vec![5, 1, 2],
                },
                I::Mov {
                    dst: Reg(6),
                    src: Reg(5),
                },
                if export {
                    I::GetF {
                        dst: Reg(3),
                        obj: Reg(6),
                        field_idx: 2,
                    }
                } else {
                    I::Len {
                        dst: Reg(3),
                        arr: Reg(6),
                        type_hint: 1,
                    }
                },
                I::DropTyped {
                    src: Reg(6),
                    type_ref: TypeRef::Instantiated {
                        base: TypeId::LIST,
                        args: vec![TypeRef::Concrete(TypeId::TEXT)],
                    },
                },
                I::Ret { value: Reg(3) },
            ],
        );
        m.header.function_table_count = m.functions.len() as u32;
        let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        vm.run_global_ctors().unwrap();
        let mut saved = List::new();
        for _ in 0..3 {
            let count = vm.state.heap.object_count();
            let result = vm.execute_function(FunctionId(0)).unwrap();
            if export {
                let ptr = result.as_i64() as *mut u8;
                let backing = vm.state.heap.get_object(ptr).expect("exported backing");
                saved.push((ptr, backing.generation(), backing.epoch()));
                for &(addr, generation, epoch) in &saved {
                    let live = vm.state.heap.get_object(addr).expect("still live");
                    assert_eq!((live.generation(), live.epoch()), (generation, epoch));
                }
            } else {
                assert_eq!(result.as_i64(), 2);
            }
            assert_eq!(vm.state.heap.object_count(), count + usize::from(export));
        }
    }
}

#[test]
fn repeated_verified_entries_reclaim_only_the_current_buffer() {
    let mut vm = fixture(Mode::Private, true);
    let bytes = vm.state.heap.allocated();
    let before = vm.state.heap.stats().clone();
    for entry in 1..=256 {
        let result = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(result.try_as_i64(), Some(42));
        let stats = vm.state.heap.stats();
        assert_eq!(stats.total_allocs - before.total_allocs, entry * 2);
        assert_eq!(stats.total_frees - before.total_frees, entry * 2);
        assert_eq!(vm.state.heap.allocated(), bytes);
    }
}

#[test]
fn debug_dispatch_cannot_certify_a_private_returned_list() {
    for resume_in_table in [false, true] {
        observe_returned_list(resume_in_table);
    }
}

fn observe_returned_list(resume_in_table: bool) {
    use verum_vbc::interpreter::{
        DebugControl, DebugRunOutcome, OBJECT_HEADER_SIZE, dispatch_loop_debug, dispatch_loop_table,
    };

    let mut vm = fixture(Mode::Private, true);
    let state = &mut vm.state;
    state
        .call_stack
        .push_frame(FunctionId(0), 8, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(8);
    let before = state.heap.stats().clone();
    let mut observed = None;
    let result = dispatch_loop_debug(state, |state, function, pc| {
        if function == FunctionId(0) && pc != 0 && observed.is_none() {
            let value = state.get_reg(Reg(1));
            let owner = state
                .heap
                .get_object(value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
                .unwrap();
            let pointer = verum_vbc::Value::from_bits(u64::from_ne_bytes(
                owner.data_slice()[16..24].try_into().unwrap(),
            ));
            observed = Some(pointer.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE));
            if resume_in_table {
                return DebugControl::Stop;
            }
        }
        DebugControl::Continue
    })
    .unwrap();
    // Returning to normal dispatch must not grant authority retroactively.
    let value = match (resume_in_table, result) {
        (
            true,
            DebugRunOutcome::Stopped {
                function: FunctionId(0),
                ..
            },
        ) => dispatch_loop_table(state).unwrap(),
        (false, DebugRunOutcome::Terminated(value)) => value,
        _ => panic!("unexpected debugger stop"),
    };
    assert_eq!(value.try_as_i64(), Some(42));
    let storage = state.heap.get_object(observed.unwrap()).unwrap();
    assert_eq!(
        verum_vbc::Value::from_bits(u64::from_ne_bytes(
            storage.data_slice()[..8].try_into().unwrap(),
        ))
        .try_as_i64(),
        Some(42)
    );
    let after = state.heap.stats();
    assert_eq!(after.total_allocs - before.total_allocs, 2);
    assert_eq!(after.total_frees - before.total_frees, 1);
}

#[test]
fn cancellation_after_resize_before_either_return_cannot_commit_storage() {
    use std::sync::{Arc, atomic::AtomicBool};
    use verum_vbc::interpreter::InterpreterError;
    // 1 call, 6 constructor instructions, 4 caller reads, owning Drop,
    // 3 destructor instructions and the actual resize. Poll on the next
    // instruction or the one after it, before the leaf or Glue returns.
    for poll in [17, 18] {
        for verified in [false, true] {
            let mut vm = fixture(Mode::Private, verified);
            let before = vm.state.heap.stats().clone();
            vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
            vm.state.global_instruction_count = 256 - poll;
            let result = vm.execute_function(FunctionId(0));
            assert!(
                matches!(
                    result,
                    Err(InterpreterError::InstructionLimitExceeded {
                        count: 256,
                        limit: 0
                    })
                ),
                "{poll} {verified} {result:?}"
            );
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 2);
            assert_eq!(after.total_frees - before.total_frees, 1);
        }
    }
}
