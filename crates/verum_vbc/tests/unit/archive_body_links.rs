//! T6605. Bound how much of the *instruction stream* a checked application
//! could borrow from the selected archive. Source and frame shape only select
//! candidates. Only exact reconstruction counts, and nothing here authorizes a
//! call, aliases descriptors or removes any declaration from the linked image.

use crate::{
    bytecode_remap::{IdRemap, rewrite_instruction_ids},
    module::{ConstId, FunctionId},
    types::{ProtocolId, StringId, TypeId},
};
use std::cell::RefCell;

use crate::{
    FunctionDescriptor, VbcModule,
    archive::read_archive_from_file,
    bytecode::{decode_relocatable, encode_instructions_with_fixup},
    compression::decompress,
    encoding::varint_size,
    format::CompressionAlgorithm,
    interpreter::InterpreterImage,
    module::declaration_origin,
};
use verum_common::{List, Map, Maybe, Text};

#[derive(PartialEq, Eq, Hash)]
struct Candidate {
    version: u16,
    digest: [u8; 32],
    scope: Maybe<[u8; 32]>,
    owner: Text,
    name: Text,
    registers: u16,
    arguments: usize,
    parameters: usize,
    owned: bool,
    captures: Maybe<u16>,
    convention: crate::module::CallingConvention,
}

fn candidate(m: &VbcModule, f: &FunctionDescriptor) -> Maybe<Candidate> {
    let source = f.source_definition?;
    Some(Candidate {
        version: source.version,
        digest: source.digest,
        scope: source.implementation_scope,
        owner: declaration_origin(&m.name, f.origin_module, |s| m.get_string(s))
            .ok()?
            .into(),
        name: m.get_string(f.name)?.into(),
        registers: f.register_count,
        arguments: f.params.len(),
        parameters: f.type_params.len(),
        owned: f.owned_value_parameters,
        captures: f.closure_capture_count,
        convention: f.calling_convention,
    })
}

fn body<'a>(m: &'a VbcModule, f: &FunctionDescriptor) -> &'a [u8] {
    let start = f.bytecode_offset as usize;
    &m.bytecode[start..start + f.bytecode_length as usize]
}

// A body can move between pools without changing an opcode. Infer each
// provider's ID translation from corresponding operand visits in the *two*
// already validated programs. Keep first-seen constraints across bodies.
// An online linker must emit this information while it still owns both ID
// spaces. This offline check cannot establish type compatibility by itself.
#[derive(Default)]
struct Slots(RefCell<List<(u8, u32)>>);
#[derive(Default)]
struct Namespace(Map<(u8, u32), u32>);

// Use the linker's operand visitor for both recording and replay. Equal
// numbers in different pools have no relationship to one another.
macro_rules! pools {
    ($(($tag:expr, $method:ident, $ty:ident)),*) => {
        impl IdRemap for Slots {
            $(fn $method(&self, src: $ty) -> $ty {
                self.0.borrow_mut().push(($tag,src.0));
                src
            })*
        }
        impl IdRemap for Namespace {
            $(fn $method(&self, src: $ty) -> $ty {
                $ty(self.0.get(&($tag,src.0)).copied().unwrap_or(src.0))
            })*
        }
    }
}
pools!(
    (0, map_function, FunctionId),
    (1, map_string, StringId),
    (2, map_const, ConstId),
    (3, map_protocol, ProtocolId),
    (4, map_type_id, TypeId)
);

fn visit(op: &mut crate::Instruction, remap: &dyn IdRemap) -> bool {
    if crate::bytecode_remap::rewrite_named_operands(op, |s| Some(remap.map_string(StringId(s)).0))
        .is_err()
    {
        return false;
    }
    rewrite_instruction_ids(op, remap);
    true
}

impl Namespace {
    fn replay(&mut self, source: &[u8], linked: &[u8]) -> bool {
        let Ok(mut ops) = decode_relocatable(source) else {
            return false;
        };
        let Ok(mut target) = decode_relocatable(linked) else {
            return false;
        };
        if ops.len() != target.len() {
            return false;
        }
        let from = Slots::default();
        let to = Slots::default();
        for (a, b) in ops.iter_mut().zip(&mut target) {
            if std::mem::discriminant(a) != std::mem::discriminant(b) {
                return false;
            }
            if !visit(a, &from) || !visit(b, &to) {
                return false;
            }
        }
        let from = from.0.into_inner();
        let to = to.0.into_inner();
        if from.len() != to.len() {
            return false;
        }
        let mut local = Namespace::default();
        for (key, (kind, value)) in from.into_iter().zip(to) {
            if key.0 != kind
                || self.0.get(&key).is_some_and(|&old| old != value)
                || local.0.insert(key, value).is_some_and(|old| old != value)
            {
                return false;
            }
        }
        // Validate every operand, the changed widths and all control targets
        // before publishing even one new constraint to the next function.
        for op in &mut ops {
            if !visit(op, &local) {
                return false;
            }
        }
        let mut output = List::new().into();
        encode_instructions_with_fixup(&ops, &mut output);
        if output != linked {
            return false;
        }
        self.0.extend(local.0);
        true
    }

    // One varint count and (pool, source, destination) per changed
    // binding. Identity constraints matter during construction only.
    fn stream_bytes(&self, entry: usize) -> usize {
        let mut count = 0;
        let mut bytes = 0;
        for (&(_, src), &dest) in &self.0 {
            if src != dest {
                count += 1;
                bytes += 1 + varint_size(src as u64) + varint_size(dest as u64);
            }
        }
        if count == 0 {
            0
        } else {
            varint_size(entry as u64) + varint_size(count) + bytes
        }
    }
}

#[test]
fn remapping_a_guard_moves_the_boundary_but_cannot_change_the_tested_register() {
    use crate::instruction::{Instruction as I, Reg};
    let wire = |id, reg| {
        let mut bytes = List::new().into();
        encode_instructions_with_fixup(
            &[
                I::Jmp { offset: 2 },
                I::Guard {
                    reg: Reg(reg),
                    expected_type: id,
                    deopt_offset: 1,
                },
                I::RetV,
            ],
            &mut bytes,
        );
        bytes
    };
    let from = wire(1, 0);
    let to = wire(32000, 0);
    assert_ne!(from.len(), to.len());
    let mut identity = Namespace::default();
    assert!(identity.replay(&from, &from));
    assert!(!identity.replay(&from, &to));
    assert_eq!(identity.stream_bytes(0), 0);
    let mut plan = Namespace::default();
    assert!(!plan.replay(&from, &wire(55, 3)));
    assert!(plan.0.is_empty());
    assert!(plan.replay(&from, &to));
    assert_eq!(plan.map_type_id(TypeId(1)).0, 32000);
    assert_eq!(plan.stream_bytes(0), 7);
    assert_eq!(plan.map_const(ConstId(1)).0, 1);
    assert!(!plan.replay(&from, &wire(77, 0)));
    assert!(plan.replay(&from, &to));
}

struct Provider {
    entry: usize,
    slot: usize,
    code: List<u8>,
}

#[derive(Default, Debug)]
struct Counts {
    functions: usize,
    bytes: usize,
    candidates: usize,
    candidate_bytes: usize,
    identical: usize,
    identical_bytes: usize,
    overlaid: usize,
    overlaid_bytes: usize,
    map_bytes: usize,
    reference_bytes: usize,
}

#[test]
#[ignore = "set VERUM_TEST_ARCHIVE and VERUM_TEST_PROJECT_IMAGES (path list of cog.vbc files)"]
fn audit_application_bodies() {
    let archive = read_archive_from_file(std::env::var_os("VERUM_TEST_ARCHIVE").unwrap()).unwrap();
    let mut providers: Map<Candidate, Maybe<Provider>> = Map::new();
    for i in 0..archive.module_count() {
        let m = archive.load_module_by_index(i).unwrap();
        for (slot, f) in m.functions.iter().enumerate() {
            if f.bytecode_length != 0
                && let Some(key) = candidate(&m, f)
            {
                providers
                    .entry(key)
                    .and_modify(|hit| *hit = None)
                    .or_insert_with(|| {
                        Some(Provider {
                            entry: i,
                            slot,
                            code: body(&m, f).into(),
                        })
                    });
            }
        }
    }
    let paths = std::env::var_os("VERUM_TEST_PROJECT_IMAGES").unwrap();
    assert!(!paths.is_empty());
    for (index, path) in std::env::split_paths(&paths).enumerate() {
        let packed = std::fs::read(path).unwrap();
        // The disk cache stores small programs verbatim. VEX1 cannot
        // collide with an admissible LZ4 decoded size under this probe limit.
        let header = *packed.first_chunk().unwrap();
        let decoded;
        let data = if header == crate::source_signature_codec::CACHE_MAGIC {
            packed.as_slice()
        } else {
            let size = u32::from_le_bytes(header);
            assert!(size <= 512 * 1024 * 1024);
            decoded = decompress(&packed, CompressionAlgorithm::Lz4, size).unwrap();
            assert_eq!(decoded.len(), size as usize);
            decoded.as_slice()
        };
        let size = data.len();
        let image = InterpreterImage::decode_cache(data).unwrap();
        let m = image.module();
        let mut counts = Counts::default();
        let mut maps: Map<usize, Namespace> = Map::new();
        // Count bytes only once. A producer that begins sharing ranges
        // must explicitly revise the accounting before using this probe.
        let mut ranges: List<_> = m
            .functions
            .iter()
            .filter(|f| f.bytecode_length != 0)
            .map(|f| (f.bytecode_offset as usize, f.bytecode_length as usize))
            .collect();
        ranges.as_mut_slice().sort_unstable();
        assert!(
            ranges
                .as_slice()
                .windows(2)
                .all(|w| w[0].0 + w[0].1 <= w[1].0)
        );
        for (slot, f) in m.functions.iter().enumerate() {
            if f.bytecode_length == 0 {
                continue;
            }
            let linked = body(m, f);
            counts.functions += 1;
            counts.bytes += linked.len();
            let Some(key) = candidate(m, f) else { continue };
            let Some(Some(raw)) = providers.get(&key) else {
                continue;
            };
            counts.candidates += 1;
            counts.candidate_bytes += linked.len();
            // Record unchanged operands too. Another body in this member
            // may not give the very same local ID a different meaning.
            if !maps.entry(raw.entry).or_default().replay(&raw.code, linked) {
                continue;
            }
            if raw.code.as_slice() == linked {
                counts.identical += 1;
                counts.identical_bytes += linked.len();
            } else {
                counts.overlaid += 1;
                counts.overlaid_bytes += linked.len();
            }
            counts.reference_bytes += varint_size(slot as u64)
                + varint_size(raw.entry as u64)
                + varint_size(raw.slot as u64);
        }
        counts.map_bytes = maps
            .iter()
            .map(|(entry, plan)| plan.stream_bytes(*entry))
            .sum();
        assert!(counts.functions > 0);
        eprintln!(
            "image={index} decoded={size} packed={} {counts:?}",
            packed.len()
        );
    }
}
