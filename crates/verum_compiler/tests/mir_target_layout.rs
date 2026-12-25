//! The public analysis pass accepts an explicit machine, independently
//! of the CLI's ordinary VBC lowering.
use verum_compiler::{
    CompilerOptions, Session,
    phases::{
        CompilationPhase, ExecutionTier, LanguageProfile, OptimizationLevel, PhaseContext,
        PhaseData, PhaseInput, VerifyMode,
        mir_lowering::{
            LoweringContext, MirConstant, MirLoweringPhase, MirModule, MirStatement, MirType,
            Operand, Place, PlaceProjection, Rvalue,
        },
    },
};
use verum_fast_parser::Parser;
use verum_vbc::{module::CType, target_layout::TargetLayout};

fn parse(source: &str) -> verum_ast::Module {
    Parser::new(source)
        .parse_module()
        .unwrap_or_else(|err| panic!("{source}: {err:?}"))
}

fn output<'a>(module: &'a MirModule, name: &str) -> &'a Rvalue {
    let f = module
        .functions
        .iter()
        .find(|f| f.name.as_str() == name)
        .unwrap();
    f.blocks
        .iter()
        .flat_map(|b| b.statements.iter())
        .find_map(|statement| match statement {
            MirStatement::Assign(dest, value) if *dest == Place::return_place() => Some(value),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no return assignment in {name}: {f:?}"))
}

fn check(mut ctx: LoweringContext, layout: TargetLayout) {
    let module = ctx
        .lower_module(&parse(
            r#"
        type Word is USize;
        type Sequence is [Word;3];
        type Address is &unsafe Byte;
        type Managed is &Byte;
        type Callback is fn(Byte) -> Byte;
        fn direct_width() -> Int { USize.BITS }
        fn unit_size() -> Int { ().size }
        fn fixed_min() -> Int { Int.MIN }
        fn alias_width() -> Int { Word.bits }
        fn word_alignment() -> Int { Word.alignment }
        fn fixed_alignment() -> Int { UInt64.alignment }
        fn words() -> Int { Sequence.stride }
        fn address_size() -> Int { Address.size }
        fn managed_size() -> Int { Managed.size }
        fn callback_size() -> Int { Callback.size }
        fn signed_min() -> ISize { ISize.MIN }
        fn signed_max() -> ISize { ISize.max }
        fn unsigned_max() -> USize { USize.MAX }
        fn fixed_limit() -> UInt64 { UInt64.max }
        fn repeated() -> [Int; Word.size] { [0; USize.size] }
    "#,
        ))
        .unwrap();
    let bits = layout.pointer_bits();
    let max = i64::MAX >> (64 - bits);
    let bytes = i64::from(layout.data_pointer().size());
    for (name, expected) in [
        ("direct_width", i64::from(bits)),
        ("unit_size", 0),
        ("fixed_min", i64::MIN),
        ("alias_width", i64::from(bits)),
        (
            "word_alignment",
            i64::from(layout.data_pointer().alignment()),
        ),
        (
            "fixed_alignment",
            i64::from(layout.foreign_scalar(CType::U64).unwrap().1),
        ),
        ("words", 3 * bytes),
        ("address_size", bytes),
        ("managed_size", 16),
        ("callback_size", i64::from(layout.program_pointer().size())),
        ("signed_min", -max - 1),
        ("signed_max", max),
    ] {
        let result = output(&module, name);
        assert!(
            matches!(result,Rvalue::Use(Operand::Constant(MirConstant::Int(actual))) if *actual==expected),
            "{name}: {result:?}, expected {expected} for {layout:?}"
        );
    }
    for (name, expected) in [
        ("unsigned_max", u64::MAX >> (64 - bits)),
        ("fixed_limit", u64::MAX),
    ] {
        let result = output(&module, name);
        assert!(
            matches!(result,Rvalue::Use(Operand::Constant(MirConstant::UInt(actual))) if *actual==expected),
            "{name}: {result:?}, expected {expected} for {layout:?}"
        );
    }
    let count = usize::from(layout.data_pointer().size());
    let repeated = module
        .functions
        .iter()
        .find(|f| f.name.as_str() == "repeated")
        .unwrap();
    assert!(matches!(&repeated.signature.return_type,MirType::Array(_,n) if *n==count));
    assert!(matches!(output(&module,"repeated"),Rvalue::Repeat(_,n) if *n==count));
}

fn native_input() -> PhaseInput {
    PhaseInput {
        data: PhaseData::AstModules(verum_common::List::from_single(parse(
            "fn width() -> Int { USize.bits }",
        ))),
        context: PhaseContext {
            profile: LanguageProfile::Application,
            target_tier: ExecutionTier::Aot,
            verify_mode: VerifyMode::None,
            opt_level: OptimizationLevel::O0,
        },
    }
}

#[test]
fn portable_mir_and_missing_native_target_are_distinct() {
    check(LoweringContext::new(), TargetLayout::VBC);
    let error = MirLoweringPhase::new()
        .execute(native_input())
        .err()
        .unwrap();
    assert!(
        error[0].message().contains("verified target layout"),
        "{error:?}"
    );
    let session = Session::new(CompilerOptions::default().with_target("mystery64-unknown-linux"));
    let err = LoweringContext::for_session(&session).err().unwrap();
    assert!(
        err.message().contains("unresolved target layout"),
        "{err:?}"
    );
}

#[cfg(feature = "aot")]
#[test]
fn public_phase_retains_the_session_machine_across_execute() {
    for (triple, cpu, bits) in [
        ("avr-unknown-none", Some("atmega328p"), 16),
        ("msp430-none-elf", None, 16),
        ("thumbv7em-none-eabi", Some("cortex-m4"), 32),
        ("wasm32-unknown-unknown", None, 32),
        ("riscv64-unknown-elf", None, 64),
    ] {
        let mut options = CompilerOptions::default().with_target(triple);
        options.target_cpu = cpu.map(Into::into);
        let session = Session::new(options);
        let machine = session.declaration_layout().unwrap().unwrap();
        assert_eq!(i64::from(machine.pointer_bits()), bits);
        check(LoweringContext::for_session(&session).unwrap(), machine);
        let phase = MirLoweringPhase::for_session(&session).unwrap();
        let PhaseData::Mir(modules) = phase.execute(native_input()).unwrap().data else {
            panic!("expected MIR")
        };
        assert!(
            matches!(output(&modules[0],"width"),Rvalue::Use(Operand::Constant(MirConstant::Int(actual))) if *actual==bits),
            "{triple}"
        );
    }
}

#[cfg(not(feature = "aot"))]
#[test]
fn bootstrap_cannot_infer_alignment_from_target_spelling() {
    let default = Session::new(CompilerOptions::default());
    check(
        LoweringContext::for_session(&default).unwrap(),
        TargetLayout::VBC,
    );
    let session = Session::new(CompilerOptions::default().with_target("thumbv7em-none-eabi"));
    let err = MirLoweringPhase::for_session(&session).err().unwrap();
    assert!(err.message().contains("requires a verified machine layout"));
}

#[test]
fn source_aliases_do_not_leak_and_live_values_win_over_names() {
    let mut ctx = LoweringContext::new();
    let module = ctx
        .lower_module(&parse(
            r#"
        type Word is USize;
        type Cell is { tag: Int, size: Int };
        fn read_field(USize: Cell) -> Int { USize.size }
    "#,
        ))
        .unwrap();
    let Rvalue::Use(Operand::Copy(place)) = output(&module, "read_field") else {
        panic!("folded local as a declaration")
    };
    assert_eq!(place.projections.as_slice(), &[PlaceProjection::Field(1)]);
    let err = ctx
        .lower_module(&parse("fn width() -> Int { Word.bits }"))
        .unwrap_err();
    assert!(err.message().contains("Word"), "{err:?}");
}

#[test]
fn unknown_layout_invalid_extent_and_unrepresentable_bound_have_no_imaginary_value() {
    for source in [
        "fn width() -> Int { Missing.size }",
        "fn width<USize>() -> Int { USize.bits }",
        "fn upper() -> UInt128 { UInt128.max }",
        "fn invalid() -> [Int; -1] { [1; 0] }",
        "type Cell is { size: Int }; fn invalid(USize: Cell) -> [Int; 1] { [1; USize.size] }",
        "fn invalid() -> [Int; 0] { [1; -1] }",
        "type Huge is [UInt64; 9223372036854775807]; fn width() -> Int { Huge.size }",
    ] {
        let error = LoweringContext::new()
            .lower_module(&parse(source))
            .unwrap_err();
        assert!(
            error.message().contains("MIR declaration query failed"),
            "{source}: {error:?}"
        );
    }
}
