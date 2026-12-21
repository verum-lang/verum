//! Imported binary operators preserve their selected nominal owner across source and wire.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use verum_ast::{FileId, cfg::TargetConfig};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile_units(sources: &[&str]) -> VbcModule {
    let parser = FastParser::new();
    let parsed: List<_> = sources
        .iter()
        .enumerate()
        .map(|(index, source)| {
            parser
                .parse_module_str(source, FileId::new(index as u32 + 1))
                .expect("valid Verum fixture")
        })
        .collect();
    let refs: List<_> = parsed.iter().collect();
    let config = CodegenConfig::new("").with_target(TargetConfig::macos_aarch64());
    let mut codegen = VbcCodegen::with_config(config);
    codegen.initialize();
    codegen.collect_unit_declarations(&refs).expect("declarations");
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&refs, ItemFailurePolicy::Strict)
        .expect("compiled units");
    let mut module = codegen.finalize_module().expect("finalized VBC");
    module.resolve_protocol_dispatch();
    module
}

fn call_m_selectors(module: &VbcModule, fn_name: &str) -> List<Text> {
    let func = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name) == Some(fn_name))
        .unwrap_or_else(|| panic!("missing function {fn_name}"));
    let body = &module.bytecode
        [func.bytecode_offset as usize..(func.bytecode_offset + func.bytecode_length) as usize];
    let instructions = decode_instructions(body).expect("decoded instructions");
    let mut selectors = List::new();
    for instr in instructions {
        if let Instruction::CallM { method_id, .. } = instr {
            let name = module
                .get_string(verum_vbc::StringId(method_id))
                .unwrap_or("<missing>");
            selectors.push(Text::from(name));
        }
    }
    selectors
}

fn has_set_call_witness(module: &VbcModule, fn_name: &str) -> bool {
    let func = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name) == Some(fn_name))
        .unwrap_or_else(|| panic!("missing function {fn_name}"));
    let body = &module.bytecode
        [func.bytecode_offset as usize..(func.bytecode_offset + func.bytecode_length) as usize];
    decode_instructions(body)
        .expect("decoded instructions")
        .iter()
        .any(|instr| matches!(instr, Instruction::SetCallWitness { .. }))
}

fn check_both(module: VbcModule, fn_name: &str, expected: i64) {
    let wire = serialize_module(&module).expect("serialize");
    let decoded = deserialize_module_validated(&wire).expect("validate wire");
    for (layer, image) in [("source", module), ("wire", decoded)] {
        let entry = image
            .find_function_by_name(fn_name)
            .unwrap_or_else(|| panic!("{layer}: missing {fn_name}"));
        let mut vm = Interpreter::try_new_validated(image.into()).expect("valid image");
        vm.run_global_ctors().expect("global ctors");
        let value = vm
            .execute_function(entry)
            .unwrap_or_else(|err| panic!("{layer}: {err}"));
        assert_eq!(value.try_as_i64(), Some(expected), "{layer}");
    }
}

#[test]
fn imported_stdlib_device_and_gpu_backend_emit_canonical_eq_selectors() {
    let manifest = "\
base/protocols.vr PartialEq PartialEq#eq Eq
math/tensor.vr Device PartialEq@Device.eq
math/gpu.vr GPUBackend PartialEq@GPUBackend.eq
";
    let client = r#"
        module client.check;
        mount core.math.tensor.Device;
        mount core.math.tensor.Device.{CPU, GPU};
        mount core.math.gpu.GPUBackend;

        fn probe() -> Int {
            if !(Device.CPU == Device.CPU) { return 1; }
            if Device.CPU == Device.GPU(0) { return 2; }
            if Device.GPU(0) == Device.CPU { return 3; }
            if !(Device.GPU(4) == Device.GPU(4)) { return 4; }
            if Device.GPU(4) == Device.GPU(7) { return 5; }
            if !(CPU == CPU) { return 6; }
            if !(GPU(4) == GPU(4)) { return 7; }
            if GPU(4) == GPU(9) { return 8; }
            if !(GPUBackend.Metal == GPUBackend.Metal) { return 9; }
            if GPUBackend.Metal == GPUBackend.CUDA { return 10; }
            73
        }
    "#;
    let module = joined_task::module_with_source_clients(manifest, &[], &[], &[client]);
    let selectors = call_m_selectors(&module, "client.check.probe");
    assert!(
        selectors
            .iter()
            .any(|s| s.as_str() == "core.math.tensor.Device.eq"),
        "expected canonical core.math.tensor.Device.eq in {selectors:?}"
    );
    assert!(
        selectors
            .iter()
            .any(|s| s.as_str() == "core.math.gpu.GPUBackend.eq"),
        "expected canonical core.math.gpu.GPUBackend.eq in {selectors:?}"
    );
    assert!(
        !selectors
            .iter()
            .any(|s| s.as_str() == "Device.eq" || s.as_str() == "GPUBackend.eq"),
        "must not emit unqualified short operator selector: {selectors:?}"
    );
    check_both(module, "client.check.probe", 73);
}

#[test]
fn same_leaf_owners_and_unimplemented_homonym_never_collide() {
    let protocols = r#"
        module proto;
        public type PartialEq is protocol {
            fn eq(&self, other: &Self) -> Bool;
        };
    "#;
    let alpha = r#"
        module alpha;
        mount proto.PartialEq;
        public type Device is | CPU | GPU(Int);
        implement PartialEq for Device {
            fn eq(&self, other: &Self) -> Bool {
                match (self, other) {
                    (Device.CPU, Device.CPU) => true,
                    (Device.GPU(a), Device.GPU(b)) => *a == *b,
                    _ => false,
                }
            }
        }
    "#;
    let beta = r#"
        module beta;
        mount proto.PartialEq;
        public type Device is | CPU | GPU(Int);
        implement PartialEq for Device {
            fn eq(&self, other: &Self) -> Bool {
                // Intentionally distinct semantics (matches modulo 2) to prove dispatch identity.
                match (self, other) {
                    (Device.CPU, Device.CPU) => false,
                    (Device.GPU(a), Device.GPU(b)) => (*a % 2) == (*b % 2),
                    _ => false,
                }
            }
        }
    "#;
    let other = r#"
        module other;
        public type Device is | CPU | GPU(Int);
    "#;
    let client = r#"
        module client;
        mount alpha.Device as AlphaDevice;
        mount beta.Device as BetaDevice;
        mount other.Device as OtherDevice;

        fn probe_colliding() -> Int {
            if !(AlphaDevice.CPU == AlphaDevice.CPU) { return 1; }
            if AlphaDevice.GPU(1) == AlphaDevice.GPU(3) { return 2; }
            if BetaDevice.CPU == BetaDevice.CPU { return 3; }
            if !(BetaDevice.GPU(1) == BetaDevice.GPU(3)) { return 4; }
            if BetaDevice.GPU(1) == BetaDevice.GPU(2) { return 5; }
            73
        }

        fn probe_unimplemented() -> Bool {
            OtherDevice.CPU == OtherDevice.CPU
        }
    "#;
    let module = compile_units(&[protocols, alpha, beta, other, client]);
    let colliding = call_m_selectors(&module, "client.probe_colliding");
    assert!(
        colliding.iter().any(|s| s.as_str() == "alpha.Device.eq")
            && colliding.iter().any(|s| s.as_str() == "beta.Device.eq"),
        "expected both canonical owners in {colliding:?}"
    );
    assert!(
        !colliding.iter().any(|s| s.as_str() == "Device.eq"),
        "short Device.eq must never be emitted: {colliding:?}"
    );
    let unimplemented = call_m_selectors(&module, "client.probe_unimplemented");
    assert!(
        unimplemented.is_empty(),
        "unimplemented other.Device must not hijack alpha/beta Device.eq: {unimplemented:?}"
    );
    check_both(module, "client.probe_colliding", 73);
}

#[test]
fn imported_generic_ord_and_sibling_overloads_preserve_canonical_selectors() {
    let protocols = r#"
        module proto;
        public type Ordering is | Less | Equal | Greater;
        public type PartialEq is protocol {
            fn eq(&self, other: &Self) -> Bool;
        };
        public type Ord is protocol {
            fn cmp(&self, other: &Self) -> Ordering;
        };
        public type Sub<Rhs> is protocol {
            type Output;
            fn sub(self, rhs: Rhs) -> Self.Output;
        };
    "#;
    let owners = r#"
        module owners;
        mount proto.{Ordering, PartialEq, Ord, Sub};

        public type Boxed<T> is | Empty | Held(T);
        implement<T: PartialEq> PartialEq for Boxed<T> {
            fn eq(&self, other: &Self) -> Bool {
                match (self, other) {
                    (Boxed.Empty, Boxed.Empty) => true,
                    (Boxed.Held(a), Boxed.Held(b)) => *a == *b,
                    _ => false,
                }
            }
        }

        public type Rank is | Low | Mid | High;
        implement Ord for Rank {
            fn cmp(&self, other: &Self) -> Ordering {
                let l = match self { Rank.Low => 0, Rank.Mid => 1, Rank.High => 2 };
                let r = match other { Rank.Low => 0, Rank.Mid => 1, Rank.High => 2 };
                if l < r { Ordering.Less } else if l > r { Ordering.Greater } else { Ordering.Equal }
            }
        }

        public type Step is { delta: Int };
        public type Point is { value: Int };
        implement Sub<Step> for Point {
            type Output = Point;
            fn sub(self, rhs: Step) -> Point { Point { value: self.value - rhs.delta } }
        }
        implement Sub<Point> for Point {
            type Output = Step;
            fn sub(self, rhs: Point) -> Step { Step { delta: self.value - rhs.value } }
        }
    "#;
    let client = r#"
        module client;
        mount owners.{Boxed, Rank, Step, Point};
        mount owners.Boxed.Held;

        fn probe() -> Int {
            if !(Boxed.Held(7) == Boxed.Held(7)) { return 1; }
            if Boxed.Held(7) == Boxed.Held(8) { return 2; }
            if !(Held(9) == Held(9)) { return 3; }
            if !(Rank.Low < Rank.Mid) { return 4; }
            if !(Rank.Mid <= Rank.High) { return 5; }
            if Rank.High < Rank.Low { return 6; }
            let shifted = Point { value: 100 } - Step { delta: 27 };
            let span = Point { value: 90 } - Point { value: 17 };
            if shifted.value != 73 { return 7; }
            if span.delta != 73 { return 8; }
            73
        }
    "#;
    let module = compile_units(&[protocols, owners, client]);
    let selectors = call_m_selectors(&module, "client.probe");
    assert!(
        selectors.iter().any(|s| s.as_str() == "owners.Boxed.eq"),
        "expected owners.Boxed.eq in {selectors:?}"
    );
    assert!(
        selectors.iter().any(|s| s.as_str() == "owners.Rank.cmp"),
        "expected owners.Rank.cmp in {selectors:?}"
    );
    assert!(
        selectors.iter().any(|s| s.as_str() == "owners.Point.sub")
            && selectors.iter().any(|s| s.as_str() == "owners.Point.sub#impl2"),
        "expected sibling owners.Point.sub and #impl2 in {selectors:?}"
    );
    assert!(
        !selectors
            .iter()
            .any(|s| matches!(s.as_str(), "Boxed.eq" | "Rank.cmp" | "Point.sub" | "Point.sub#impl2")),
        "short selector leaked: {selectors:?}"
    );
    assert!(
        has_set_call_witness(&module, "client.probe"),
        "expected SetCallWitness for generic owners.Boxed.eq"
    );
    check_both(module, "client.probe", 73);
}
