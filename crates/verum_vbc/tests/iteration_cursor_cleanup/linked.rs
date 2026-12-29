use super::*;

/// Reconstruct just the decoded view of a pinned executable, without
/// admitting a new image or modifying the input. Run once per fixture.
#[test]
#[ignore = "requires a pinned compressed executable in VERUM_CURSOR_IMAGE"]
fn linked_cursor_archive() {
    use crate::{
        bytecode::decode_relocatable, compression::decompress, format::CompressionAlgorithm,
        interpreter::InterpreterImage,
    };
    let bytes = std::fs::read(std::env::var_os("VERUM_CURSOR_IMAGE").unwrap()).unwrap();
    let size = u32::from_le_bytes(*bytes.first_chunk::<4>().unwrap());
    assert!((8..=64 * 1024 * 1024).contains(&size));
    let raw = decompress(&bytes, CompressionAlgorithm::Lz4, size).unwrap();
    let image = InterpreterImage::decode_cache(&raw).unwrap();
    let mut module = image.module().clone();
    drop(image);
    let module = std::sync::Arc::make_mut(&mut module);
    let mut candidates = verum_common::List::new();
    for f in &mut module.functions {
        let start = f.bytecode_offset as usize;
        let end = start + f.bytecode_length as usize;
        if start == end || end - start > 16384 {
            continue;
        }
        let code = decode_relocatable(&module.bytecode[start..end]).unwrap();
        if let Some(candidate) = Candidate::find(&code) {
            candidates.push((f.id, candidate));
        }
        f.instructions = Some(code);
    }
    let mut approved = 0usize;
    for (id, candidate) in &candidates {
        let Some((site, end)) = candidate.prove(module, *id, Some) else {
            continue;
        };
        let caller = module.get_function(*id).unwrap();
        let name = module.get_string(caller.name);
        eprintln!(
            "cursor {id:?} {name:?} entry={} cleanup={} factory={:?} conversion={:?} step={:?}",
            site.entry,
            end - 3,
            site.factory,
            site.conversion,
            site.step
        );
        approved += 1;
    }
    eprintln!(
        "cursor candidates={} authorized={approved}",
        candidates.len()
    );
}
