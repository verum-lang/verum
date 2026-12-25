//! Optional shared byte ranges within a compressed archive. Every normal
//! frame is independent. A page may borrow bytes only from a normal frame.
//! References are never followed recursively.
use super::{VbcArchive, decompress_data, member_hash};
use std::io::{self, ErrorKind};
use std::ops::Range;
use std::sync::{Mutex, OnceLock};
use verum_common::List;

struct DecodedBase {
    content_hash: u64,
    bytes: List<u8>,
}

struct DecodedPage {
    anchor: usize,
    rows: Vec<(usize, Range<usize>)>,
    patches: Vec<u8>,
}

/// Only successful decodes are published. On an error the next caller must
/// be able to retry, even when the first request was an invalid follower.
struct DecodeSlot<T> {
    value: OnceLock<Box<T>>,
    loading: Mutex<()>,
}

type DecodeSlots<T> = OnceLock<Box<[DecodeSlot<T>]>>;

/// Size the tables from the actual immutable frames, never an index from
/// the wire. Hits borrow directly and independent misses decode in parallel.
fn decode_once<T>(
    slots: &DecodeSlots<T>,
    frame_count: usize,
    index: usize,
    decode: impl FnOnce() -> io::Result<T>,
) -> io::Result<&T> {
    let slots = slots.get_or_init(|| {
        (0..frame_count)
            .map(|_| DecodeSlot {
                value: OnceLock::new(),
                loading: Mutex::new(()),
            })
            .collect()
    });
    let slot = slots
        .get(index)
        .ok_or_else(|| bad("missing archive payload"))?;
    if let Some(value) = slot.value.get() {
        return Ok(value);
    }
    // The lock protects only the attempt. A failed or panicking initializer
    // cannot leave a partially constructed value in the OnceLock.
    let _guard = slot.loading.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(value) = slot.value.get() {
        return Ok(value);
    }
    let value = Box::new(decode()?);
    Ok(slot.value.get_or_init(|| value))
}

/// A page can load a base, never the reverse. Distinct tables preserve
/// that lock order even if a malformed page names itself as its anchor.
#[derive(Default)]
pub(super) struct PageCache {
    bases: DecodeSlots<DecodedBase>,
    pages: DecodeSlots<DecodedPage>,
}

impl std::fmt::Debug for PageCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PageCache").finish_non_exhaustive()
    }
}

impl Clone for PageCache {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl PageCache {
    pub(super) fn clear(&mut self) {
        *self = Self::default();
    }
}

const FRAME: u8 = 0;
const PAGE: u8 = 1;
const FOLLOWER: u8 = 2;
const MIB: usize = 1 << 20;
const MAX_PAGE: usize = 8 * MIB;
const MAX_BASE: usize = 16 * MIB;
const MAX_MEMBER: usize = 128 * MIB;
const MAX_ROWS: usize = 256;
const MIN_MATCH: usize = 16;
const HASH_BITS: usize = 22;
const LEVEL: i32 = 19;
// Member sizes are capped at 128 MiB. VBCA 1.2 reserves the high bit of a
// literal length for a reversible byte predictor, local to that run.
const DELTA: usize = 1 << 31;
const STRIDE: usize = 8;

fn bad(msg: &'static str) -> io::Error {
    io::Error::new(ErrorKind::InvalidData, msg)
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> io::Result<&'a [u8]> {
    let (a, b) = input
        .split_at_checked(n)
        .ok_or_else(|| bad("truncated archive page"))?;
    *input = b;
    Ok(a)
}
fn u32_field(input: &mut &[u8]) -> io::Result<usize> {
    Ok(u32::from_le_bytes(take(input, 4)?.try_into().unwrap()) as usize)
}
fn put_field(output: &mut List<u8>, n: usize) {
    output.extend_from_slice(&(n as u32).to_le_bytes())
}
fn put_varint(out: &mut List<u8>, mut n: usize) {
    while n > 127 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}
fn varint(input: &mut &[u8]) -> io::Result<usize> {
    let mut value = 0;
    for shift in (0..35).step_by(7) {
        let byte = take(input, 1)?[0];
        if shift == 28 && byte > 15 {
            break;
        }
        value |= ((byte & 127) as usize) << shift;
        if byte < 128 {
            if shift > 0 && byte == 0 {
                break;
            }
            return Ok(value);
        }
    }
    Err(bad("invalid archive page integer"))
}
fn hash8(input: &[u8]) -> usize {
    let a = u64::from_le_bytes(input[..8].try_into().unwrap());
    (a.wrapping_mul(11400714819323198485u64) >> (64 - HASH_BITS)) as usize
}

// Adjacent (FunctionId, StringId) pairs often have the same relative
// offsets across members, but different absolute IDs. Only predict long,
// correlated runs. Neither encoder nor decoder needs to parse a VBC table.
fn put_literal(out: &mut List<u8>, bytes: &[u8]) {
    if bytes.len() >= 512 {
        let pairs = bytes[STRIDE..].iter().zip(bytes);
        let equal = pairs.clone().filter(|(a, b)| a == b).count();
        if equal * 5 > bytes.len() * 2 {
            put_varint(out, bytes.len() | DELTA);
            out.extend_from_slice(&bytes[..STRIDE]);
            out.extend(pairs.map(|(&a, &b)| a.wrapping_sub(b)));
            return;
        }
    }
    put_varint(out, bytes.len());
    out.extend_from_slice(bytes);
}

// Each run holds literal bytes, followed by one range of the base. A
// final literal run (possibly empty) always terminates the stream.
fn encode(base: &[u8], lookup: &[u32], data: &[u8]) -> List<u8> {
    let mut out = List::new();
    let mut at = 0;
    let mut pos = 0;
    while pos + 8 <= data.len() {
        let mut start = lookup[hash8(&data[pos..])] as usize;
        if start >= base.len() || data[pos..pos + 8] != base[start..start + 8] {
            pos += 1;
            continue;
        }
        let mut end = pos + 8;
        let mut right = start + 8;
        while end + 8 <= data.len()
            && right + 8 <= base.len()
            && data[end..end + 8] == base[right..right + 8]
        {
            end += 8;
            right += 8;
        }
        while end < data.len() && right < base.len() && data[end] == base[right] {
            end += 1;
            right += 1;
        }
        let mut anchor = pos;
        while anchor > at && start > 0 && data[anchor - 1] == base[start - 1] {
            anchor -= 1;
            start -= 1;
        }
        if right - start < MIN_MATCH {
            pos += 1;
            continue;
        }
        put_literal(&mut out, &data[at..anchor]);
        put_varint(&mut out, start);
        put_varint(&mut out, right - start);
        at = end;
        pos = end;
    }
    put_literal(&mut out, &data[at..]);
    out
}

fn apply(base: &[u8], mut patch: &[u8], size: usize, minor: u16) -> io::Result<List<u8>> {
    if size == 0 || size > MAX_MEMBER {
        return Err(bad("invalid member size"));
    }
    let mut output = List::with_capacity(size.min(MAX_PAGE));
    loop {
        let field = varint(&mut patch)?;
        let delta = field & DELTA != 0;
        let literal = field & !DELTA;
        if delta && (minor < 2 || literal <= STRIDE) {
            return Err(bad("invalid delta literal"));
        }
        if literal > size - output.len() {
            return Err(bad("literal exceeds output"));
        }
        let start = output.len();
        output.extend_from_slice(take(&mut patch, literal)?);
        if delta {
            let run = &mut output.as_mut_slice()[start..];
            for i in STRIDE..run.len() {
                run[i] = run[i].wrapping_add(run[i - STRIDE]);
            }
        }
        if patch.is_empty() {
            if output.len() != size {
                return Err(bad("incomplete member"));
            }
            return Ok(output);
        }
        let start = varint(&mut patch)?;
        let n = varint(&mut patch)?;
        if n < MIN_MATCH || n > size - output.len() || start > base.len() || n > base.len() - start
        {
            return Err(bad("invalid base range"));
        }
        output.extend_from_slice(&base[start..start + n]);
    }
}

fn frame_size(mut data: &[u8]) -> io::Result<usize> {
    let n = u32_field(&mut data)?;
    Ok(if n == u32::MAX as usize {
        data.len()
    } else {
        n
    })
}
fn checked_frame(archive: &VbcArchive, id: usize, data: &[u8]) -> io::Result<List<u8>> {
    let entry = archive
        .index
        .get(id)
        .ok_or_else(|| bad("missing frame index"))?;
    let decoded = decompress_data(data)?;
    if member_hash(&decoded) != entry.content_hash {
        return Err(bad("incorrect archive frame fingerprint"));
    }
    Ok(decoded.into())
}

#[derive(Default)]
struct Group {
    bytes: List<u8>,
    rows: List<(usize, usize)>,
}

struct PendingPage {
    slot: usize,
    base: usize,
    rows: List<(usize, usize)>,
    bytes: List<u8>,
}

impl PendingPage {
    fn compress(self) -> io::Result<(usize, List<u8>)> {
        let mut page = List::new();
        page.push(PAGE);
        put_field(&mut page, self.base);
        put_field(&mut page, self.rows.len());
        for &(size, end) in &self.rows {
            put_field(&mut page, size);
            put_field(&mut page, end);
        }
        let packed = zstd::bulk::compress(&self.bytes, LEVEL)?;
        page.extend_from_slice(&packed);
        let fingerprint = blake3::hash(&page);
        page.extend_from_slice(fingerprint.as_bytes());
        Ok((self.slot, page))
    }
}

impl Group {
    fn flush_deferred(
        &mut self,
        frames: &mut List<List<u8>>,
        pending: &mut Vec<PendingPage>,
        base: usize,
    ) {
        if self.rows.is_empty() {
            return;
        }
        let id = frames.len();
        let row_count = self.rows.len();
        frames.push(List::new());
        for _ in 1..row_count {
            let mut reference = List::new();
            reference.push(FOLLOWER);
            put_field(&mut reference, id);
            frames.push(reference);
        }
        pending.push(PendingPage {
            slot: id,
            base,
            rows: std::mem::take(&mut self.rows),
            bytes: std::mem::take(&mut self.bytes),
        });
    }
}

pub(super) fn pack(a: &VbcArchive) -> io::Result<Option<List<List<u8>>>> {
    if a.index.len() != a.module_data.len() || !a.is_compressed() {
        return Err(bad("expected compressed archive frames"));
    }
    let mut sizes = List::new();
    for (i, frame) in a.module_data.iter().enumerate() {
        let n = frame_size(frame)?;
        // Leave unusually large or empty members in the independent format.
        if !(1..=MAX_MEMBER).contains(&n) || frame.len() as u64 >= super::MAX_MODULE_DATA_BYTES {
            return Ok(None);
        }
        sizes.push((n, i));
    }
    if sizes.len() < 2 {
        return Ok(None);
    }
    sizes.sort_unstable();
    let (size, anchor) = sizes[sizes.len() / 2];
    if !(MIN_MATCH..=MAX_BASE).contains(&size) {
        return Ok(None);
    }
    let base = checked_frame(a, anchor, &a.module_data[anchor])?;
    let mut lookup = List::from_elem(u32::MAX, 1 << HASH_BITS);
    for i in (0..base.len() - 7).step_by(2) {
        lookup[hash8(&base.as_slice()[i..])] = i as u32;
    }
    let mut frames = List::with_capacity(sizes.len());
    let mut group = Group::default();
    let mut pending = Vec::new();
    for (i, frame) in a.module_data.iter().enumerate() {
        if i == anchor {
            group.flush_deferred(&mut frames, &mut pending, anchor);
            let mut single = List::with_capacity(frame.len() + 1);
            single.push(FRAME);
            single.extend_from_slice(frame);
            frames.push(single);
            continue;
        }
        let bytes = checked_frame(a, i, frame)?;
        let patch = encode(&base, &lookup, &bytes);
        if group.bytes.len() + patch.len() > MAX_PAGE || group.rows.len() == MAX_ROWS {
            group.flush_deferred(&mut frames, &mut pending, anchor);
        }
        if patch.len() > MAX_MEMBER {
            let mut single = List::with_capacity(frame.len() + 1);
            single.push(FRAME);
            single.extend_from_slice(frame);
            frames.push(single);
            continue;
        }
        group.bytes.extend_from_slice(&patch);
        group.rows.push((bytes.len(), group.bytes.len()));
    }
    group.flush_deferred(&mut frames, &mut pending, anchor);
    // Compress independent zstd level-19 pages in parallel while writing each
    // page back to its deterministic frame slot.
    let worker_count = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(pending.len())
        .min(8);
    if worker_count <= 1 {
        for page in pending {
            let (slot, packed) = page.compress()?;
            frames[slot] = packed;
        }
    } else {
        let queue = std::sync::Mutex::new(pending);
        let compressed: Vec<io::Result<Vec<(usize, List<u8>)>>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(worker_count);
            for _ in 0..worker_count {
                let queue_ref = &queue;
                handles.push(scope.spawn(move || {
                    let mut out = Vec::new();
                    loop {
                        let next = queue_ref
                            .lock()
                            .ok()
                            .and_then(|mut q| q.pop());
                        let Some(page) = next else {
                            break;
                        };
                        match page.compress() {
                            Ok(done) => out.push(done),
                            Err(err) => return Err(err),
                        }
                    }
                    Ok(out)
                }));
            }
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err(bad("archive page compression worker panicked")))
                })
                .collect()
        });
        for batch in compressed {
            for (slot, packed) in batch? {
                frames[slot] = packed;
            }
        }
    }
    let before = a.module_data.iter().map(|d| d.len()).sum::<usize>();
    let after = frames.iter().map(|d| d.len()).sum::<usize>();
    Ok((after < before).then_some(frames))
}

fn entry(a: &VbcArchive, index: usize) -> io::Result<(u8, &[u8])> {
    let (&tag, bytes) = a
        .get_module_data(index)
        .and_then(|b| b.split_first())
        .ok_or_else(|| bad("missing archive payload"))?;
    Ok((tag, bytes))
}
fn leader(a: &VbcArchive, index: usize) -> io::Result<usize> {
    let (tag, mut bytes) = entry(a, index)?;
    if tag != FOLLOWER || bytes.len() != 4 {
        return Err(bad("malformed page reference"));
    }
    let id = u32_field(&mut bytes)?;
    if id >= index || index - id >= MAX_ROWS {
        return Err(bad("invalid page owner"));
    }
    Ok(id)
}

/// Cache hits avoid decompression. Payload mutation invalidates all
/// decoded data, but the public index can change independently.
fn verified_base(a: &VbcArchive, anchor: usize) -> io::Result<&DecodedBase> {
    let expected = a
        .index
        .get(anchor)
        .ok_or_else(|| bad("missing frame index"))?
        .content_hash;
    let base = decode_once(
        &a.module_data.cache.bases,
        a.module_data.len(),
        anchor,
        || {
            let (FRAME, frame) = entry(a, anchor)? else {
                return Err(bad("invalid archive base"));
            };
            if !(MIN_MATCH..=MAX_BASE).contains(&frame_size(frame)?) {
                return Err(bad("archive base exceeds budget"));
            }
            Ok(DecodedBase {
                content_hash: expected,
                bytes: checked_frame(a, anchor, frame)?,
            })
        },
    )?;
    if base.content_hash != expected {
        return Err(bad("incorrect archive frame fingerprint"));
    }
    Ok(base)
}

pub(super) fn decode(a: &VbcArchive, index: usize) -> io::Result<List<u8>> {
    let (tag, bytes) = entry(a, index)?;
    let page = match tag {
        FRAME => {
            if !(1..=MAX_MEMBER).contains(&frame_size(bytes)?) {
                return Err(bad("archive frame exceeds budget"));
            }
            return decompress_data(bytes).map(Into::into);
        }
        PAGE => index,
        FOLLOWER => leader(a, index)?,
        _ => return Err(bad("invalid page tag")),
    };
    let decoded = decode_once(
        &a.module_data.cache.pages,
        a.module_data.len(),
        page,
        || decode_page(a, page, index),
    )?;
    let (size, range) = decoded
        .rows
        .get(index - page)
        .cloned()
        .ok_or_else(|| bad("invalid page membership"))?;
    let base = verified_base(a, decoded.anchor)?;
    apply(
        &base.bytes,
        &decoded.patches[range],
        size,
        a.header.version_minor,
    )
}

fn decode_page(a: &VbcArchive, page: usize, index: usize) -> io::Result<DecodedPage> {
    let (PAGE, bytes) = entry(a, page)? else {
        return Err(bad("expected page owner"));
    };
    if bytes.len() < 40 {
        return Err(bad("truncated page header"));
    }
    let (mut payload, fingerprint) = bytes.split_at(bytes.len() - 32);
    let mut digest = blake3::Hasher::new();
    digest.update(&[PAGE]);
    digest.update(payload);
    if digest.finalize().as_bytes() != fingerprint {
        return Err(bad("incorrect archive page fingerprint"));
    }
    let anchor = u32_field(&mut payload)?;
    let count = u32_field(&mut payload)?;
    if count == 0 || count > MAX_ROWS || count > a.module_data.len() - page || index - page >= count
    {
        return Err(bad("invalid page membership"));
    }
    let mut end = 0;
    let mut rows = Vec::with_capacity(count);
    for i in page..page + count {
        if i > page && leader(a, i)? != page {
            return Err(bad("page membership disagrees with reference"));
        }
        let size = u32_field(&mut payload)?;
        let next = u32_field(&mut payload)?;
        if size == 0
            || size > MAX_MEMBER
            || next <= end
            || next > if count == 1 { MAX_MEMBER } else { MAX_PAGE }
        {
            return Err(bad("invalid patch bounds"));
        }
        rows.push((size, end..next));
        end = next;
    }
    // Check the declared anchor before allocating space for patch expansion.
    verified_base(a, anchor)?;
    let patches = zstd::bulk::decompress(payload, end)?;
    if patches.len() != end {
        return Err(bad("invalid page size"));
    }
    Ok(DecodedPage {
        anchor,
        rows,
        patches,
    })
}

#[cfg(test)]
#[path = "../../tests/unit/archive_decode_slots.rs"]
mod tests;
