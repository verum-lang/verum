//! The archive's call-graph index, in a form that is READ rather than
//! DERIVED at compiler start-up (T0753).
//!
//! # Why this file exists
//!
//! `SymbolGraph` answers four questions about the baked standard
//! library — which entry defines a qualified name, which qualified
//! names share a leaf, which share a first segment, and what each
//! function calls.  None of those answers depend on the program being
//! compiled, yet the graph was rebuilt on every process start by
//! decoding all 590 archive entries and disassembling every function
//! body.  Measured on a program whose whole text is
//! `fn main() { print("hello") }`: 350–810 ms, which was 87 % of that
//! program's archive-load phase, and the bulk of a ~700 MB peak.
//!
//! The bake already writes two sidecars next to `runtime.vbca`; this
//! is the third.  The rule it serves is the standing one: nothing
//! derivable at bake time may be re-derived at load time.
//!
//! # Format
//!
//! One byte block, all integers little-endian `u32`, every section
//! `u32`-aligned.  Strings live in a single blob addressed by an
//! offset table, and every other section stores string INDICES — so a
//! name that appears as a descriptor, as a callee of forty functions
//! and as a leaf key is stored once.
//!
//! ```text
//!   header (see HEADER_LEN)
//!   str_off    u32[n_strings + 1]   offsets into str_blob
//!   str_blob   bytes                concatenated UTF-8, no separators
//!   func_mod   u32[n_funcs]         defining entry for string IDs 0..n_funcs
//!   edge_row   u32[n_funcs]         word offset into edge_data
//!   edge_data  u32[...]             shared rows [length, callee IDs...]
//!   leaf_key   u32[n_leaf]          string idx, SORTED
//!   leaf_off   u32[n_leaf + 1]      CSR range into leaf_val
//!   leaf_val   u32[...]             function index
//!   pref_key   u32[n_pref]          string idx, SORTED
//!   pref_off   u32[n_pref + 1]
//!   pref_val   u32[...]
//!   entry_name u32[n_entries]       string idx, in ARCHIVE ORDER
//!   entry_sort u32[n_entries]       entry indices, SORTED by name
//! ```
//!
//! The sorted function table is the prefix of the string pool. A target
//! below n_funcs is already a resolved function ID. Other strings retain
//! their spelling for marker, leaf and module resolution. Descriptors and
//! aliases share a row only when the ordered lists (including repeats)
//! are equal. Names, modules and scanner-provided indexes remain distinct.
//!
//! # One representation, two sources
//!
//! [`BakedSymbolGraph`] is also what the FALLBACK path produces: when
//! no sidecar is embedded (a compiler built without a bake, or an
//! archive loaded from a file), the graph is scanned from the archive
//! and then encoded into these same bytes.  Two producers, one reader
//! — so the sidecar path can never drift away from the path that
//! still has to work without it.

use std::borrow::Cow;

/// Section offsets and counts, in `u32` slots.
const MAGIC: &[u8; 4] = b"VSG1";

/// Layout and reachability contract. Older graphs must be rebuilt.
pub const FORMAT_VERSION: u32 = 6;

const H_MAGIC: usize = 0;
const H_VERSION: usize = 1;
const H_N_STRINGS: usize = 2;
const H_N_FUNCS: usize = 3;
const H_N_ENTRIES: usize = 4;
const H_N_LEAF: usize = 5;
const H_N_PREF: usize = 6;
const H_OFF_STR_OFF: usize = 7;
const H_OFF_STR_BLOB: usize = 8;
const H_N_EDGE_WORDS: usize = 9;
const H_OFF_FUNC_MOD: usize = 10;
const H_OFF_EDGE_ROW: usize = 11;
const H_OFF_EDGE_DATA: usize = 12;
const H_OFF_LEAF_KEY: usize = 13;
const H_OFF_LEAF_OFF: usize = 14;
const H_OFF_LEAF_VAL: usize = 15;
const H_OFF_PREF_KEY: usize = 16;
const H_OFF_PREF_OFF: usize = 17;
const H_OFF_PREF_VAL: usize = 18;
const H_OFF_ENTRY_NAME: usize = 19;
const H_OFF_ENTRY_SORT: usize = 20;
const H_TOTAL_LEN: usize = 21;
/// Number of `u32` slots in the header.
const HEADER_SLOTS: usize = 22;
const HEADER_LEN: usize = HEADER_SLOTS * 4;

/// One function as the encoder sees it: its qualified descriptor name,
/// the archive entry that defines it, and the callee names its body
/// emits.
pub struct EncodedFunction {
    pub name: String,
    pub module: u32,
    pub callees: Vec<String>,
}

/// Serialise the graph.  `entries` is the archive's entry-name list in
/// ARCHIVE ORDER — entry indices are positions in it, and the loader
/// uses them to address `archive.index`, so the order is part of the
/// contract, not a detail.
///
/// `funcs` must already carry the caller's first-wins discipline: a
/// name repeated across entries keeps its first `module`, matching
/// `register_function`'s rule.  The encoder does not re-decide it; it
/// keeps the FIRST occurrence of a duplicated name and drops later
/// ones, which is the same rule expressed once more so a careless
/// caller cannot produce two rows for one name.
///
/// `leaf_index` and `prefix_index` arrive READY rather than being
/// derived here, and that is deliberate: the scanner indexes a
/// function under its descriptor spelling but NOT under the canonical
/// re-spelling it also registers, so deriving the two indexes from the
/// function list would widen every leaf fanout by the alias set.  The
/// encoder must not have an opinion about which names are indexable —
/// only the scanner knows.
pub fn encode<'a>(
    entries: &'a [String],
    funcs: &'a [EncodedFunction],
    leaf_index: &'a [(String, Vec<String>)],
    prefix_index: &'a [(String, Vec<String>)],
) -> Vec<u8> {
    use verum_common::{List, Map};

    // Intern only after fixing the traversal order. Sorting the emitted
    // index alone still exposes the scanner's randomized map iteration
    // through the string offsets. The encoder can borrow every spelling
    // from these inputs until the final byte buffer is complete.
    let mut strings = List::new();
    let mut string_idx = Map::new();
    let mut intern = |s: &'a str| {
        *string_idx.get_or_insert_with(s, || {
            let id = strings.len() as u32;
            strings.push(s);
            id
        })
    };

    // Stable sort preserves the first owner at duplicate declarations.
    // Discarded declarations do not contribute even unused callee strings.
    let mut declarations: List<_> = funcs.iter().collect();
    declarations.sort_by(|a, b| a.name.cmp(&b.name));
    declarations.dedup_by(|a, b| a.name == b.name);
    let mut pos_by_name = Map::with_capacity(declarations.len());
    // No other strings may precede these. Even a module and a function
    // with the same spelling must share the function ID.
    for f in &declarations {
        pos_by_name.insert(f.name.as_str(), intern(&f.name));
    }
    let entry_name_idx: List<u32> = entries.iter().map(|s| intern(s)).collect();
    let mut edge_rows = List::with_capacity(declarations.len());
    let mut edge_data = List::new();
    {
        // Assign row offsets by first occurrence, never by hash iteration.
        let mut offsets = Map::new();
        for f in &declarations {
            let row = offsets.get_or_insert_with(f.callees.as_slice(), || {
                let position = edge_data.len() as u32;
                edge_data.push(f.callees.len() as u32);
                for name in &f.callees {
                    edge_data.push(intern(name));
                }
                position
            });
            edge_rows.push(*row);
        }
    }

    // Sort keys only. Values for a key retain the scanner's order,
    // including fragments contributed by repeated rows for that key.
    let mut build_index = |source: &'a [(String, Vec<String>)]| {
        let mut rows: List<_> = source.iter().collect();
        rows.sort_by(|a, b| a.0.cmp(&b.0));
        let mut index = List::with_capacity(rows.len());
        for group in rows.as_slice().chunk_by(|a, b| a.0 == b.0) {
            let key = intern(&group[0].0);
            let targets: List<u32> = group
                .iter()
                .flat_map(|(_, names)| names)
                .filter_map(|name| pos_by_name.get(&name.as_str()).copied())
                .collect();
            index.push((key, targets));
        }
        index
    };
    let leaf = build_index(leaf_index);
    let prefix = build_index(prefix_index);

    let mut entry_sort: Vec<u32> = (0..entries.len() as u32).collect();
    entry_sort.sort_by(|a, b| entries[*a as usize].cmp(&entries[*b as usize]));

    // ── layout ──────────────────────────────────────────────────────
    let n_strings = strings.len();
    let n_funcs = declarations.len();
    let n_entries = entries.len();
    let n_leaf = leaf.len();
    let n_pref = prefix.len();
    let blob_len: usize = strings.iter().map(|s| s.len()).sum();

    let index_words = |rows: &[(u32, List<u32>)]| {
        2 * rows.len() + 1 + rows.iter().map(|(_, targets)| targets.len()).sum::<usize>()
    };
    let words = n_strings
        + 1
        + 2 * n_funcs
        + edge_data.len()
        + index_words(&leaf)
        + index_words(&prefix)
        + 2 * n_entries;
    let mut out: Vec<u8> =
        Vec::with_capacity(HEADER_LEN + blob_len.next_multiple_of(4) + 4 * words);
    out.resize(HEADER_LEN, 0);

    let mut header = [0u32; HEADER_SLOTS];
    header[H_MAGIC] = u32::from_le_bytes(*MAGIC);
    header[H_VERSION] = FORMAT_VERSION;
    header[H_N_STRINGS] = n_strings as u32;
    header[H_N_FUNCS] = n_funcs as u32;
    header[H_N_ENTRIES] = n_entries as u32;
    header[H_N_LEAF] = n_leaf as u32;
    header[H_N_PREF] = n_pref as u32;

    fn push_u32s(out: &mut Vec<u8>, vals: impl Iterator<Item = u32>) -> u32 {
        let at = out.len() as u32;
        for v in vals {
            out.extend_from_slice(&v.to_le_bytes());
        }
        at
    }

    // str_off + str_blob
    let mut acc: u32 = 0;
    let mut str_offsets: Vec<u32> = Vec::with_capacity(n_strings + 1);
    for s in &strings {
        str_offsets.push(acc);
        acc += s.len() as u32;
    }
    str_offsets.push(acc);
    header[H_OFF_STR_OFF] = push_u32s(&mut out, str_offsets.into_iter());
    header[H_OFF_STR_BLOB] = out.len() as u32;
    for s in &strings {
        out.extend_from_slice(s.as_bytes());
    }
    while out.len() % 4 != 0 {
        out.push(0);
    }

    header[H_N_EDGE_WORDS] = edge_data.len() as u32;
    header[H_OFF_FUNC_MOD] = push_u32s(&mut out, declarations.iter().map(|f| f.module));
    header[H_OFF_EDGE_ROW] = push_u32s(&mut out, edge_rows.into_iter());
    header[H_OFF_EDGE_DATA] = push_u32s(&mut out, edge_data.into_iter());

    let write_index = |index: &[(u32, List<u32>)], out: &mut Vec<u8>| {
        let keys = push_u32s(out, index.iter().map(|(key, _)| *key));
        let mut start = 0u32;
        let offsets = push_u32s(
            out,
            std::iter::once(0).chain(index.iter().map(|(_, targets)| {
                start += targets.len() as u32;
                start
            })),
        );
        let values = push_u32s(
            out,
            index
                .iter()
                .flat_map(|(_, targets)| targets.iter().copied()),
        );
        (keys, offsets, values)
    };
    let (lk, lo, lv) = write_index(&leaf, &mut out);
    header[H_OFF_LEAF_KEY] = lk;
    header[H_OFF_LEAF_OFF] = lo;
    header[H_OFF_LEAF_VAL] = lv;
    let (pk, po, pv) = write_index(&prefix, &mut out);
    header[H_OFF_PREF_KEY] = pk;
    header[H_OFF_PREF_OFF] = po;
    header[H_OFF_PREF_VAL] = pv;

    header[H_OFF_ENTRY_NAME] = push_u32s(&mut out, entry_name_idx.into_iter());
    header[H_OFF_ENTRY_SORT] = push_u32s(&mut out, entry_sort.into_iter());
    header[H_TOTAL_LEN] = out.len() as u32;

    for (i, v) in header.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
    }
    out
}

/// A symbol graph backed by encoded bytes — either the embedded
/// sidecar (`&'static [u8]`, no copy, paged in by the OS as it is
/// touched) or a freshly encoded fallback (owned).
pub struct BakedSymbolGraph {
    bytes: Cow<'static, [u8]>,
}

impl BakedSymbolGraph {
    /// Wrap trusted embedded bytes. The header checks section bounds,
    /// not individual record contents.  Returns `None` when they are not a
    /// graph this build can read — a missing sidecar, a truncated file,
    /// or one written by a different format version.  Every caller has
    /// a working fallback, so a rejected sidecar costs time, never
    /// correctness.
    pub fn from_bytes(bytes: Cow<'static, [u8]>) -> Option<Self> {
        if bytes.len() < HEADER_LEN {
            return None;
        }
        let g = Self { bytes };
        if g.slot(H_MAGIC) != u32::from_le_bytes(*MAGIC)
            || g.slot(H_VERSION) != FORMAT_VERSION
            || g.slot(H_TOTAL_LEN) as usize != g.bytes.len()
            || !g.valid_layout()
        {
            return None;
        }
        Some(g)
    }

    // Only inspect the header. Do not page in the entire graph on startup.
    fn valid_layout(&self) -> bool {
        let h = |key| u64::from(self.slot(key));
        let n = h(H_N_FUNCS);
        let rows = h(H_N_EDGE_WORDS);
        let index = |key, count, end| {
            h(key) + 4 * h(count) == h(key + 1)
                && h(key + 1) + 4 * (1 + h(count)) == h(key + 2)
                && h(key + 2) <= h(end)
        };
        n <= h(H_N_STRINGS)
            && (n == 0) == (rows == 0)
            && h(H_OFF_STR_OFF) == HEADER_LEN as u64
            && h(H_OFF_STR_OFF) + 4 * (h(H_N_STRINGS) + 1) == h(H_OFF_STR_BLOB)
            && h(H_OFF_STR_BLOB) <= h(H_OFF_FUNC_MOD)
            && h(H_OFF_FUNC_MOD) + 4 * n == h(H_OFF_EDGE_ROW)
            && h(H_OFF_EDGE_ROW) + 4 * n == h(H_OFF_EDGE_DATA)
            && h(H_OFF_EDGE_DATA) + 4 * rows == h(H_OFF_LEAF_KEY)
            && index(H_OFF_LEAF_KEY, H_N_LEAF, H_OFF_PREF_KEY)
            && index(H_OFF_PREF_KEY, H_N_PREF, H_OFF_ENTRY_NAME)
            && h(H_OFF_ENTRY_NAME) + 4 * h(H_N_ENTRIES) == h(H_OFF_ENTRY_SORT)
            && h(H_OFF_ENTRY_SORT) + 4 * h(H_N_ENTRIES) == h(H_TOTAL_LEN)
            && (H_OFF_FUNC_MOD..=H_TOTAL_LEN).all(|i| h(i) % 4 == 0)
    }

    /// Encode and wrap in one step — the fallback path's constructor.
    pub fn from_parts(
        entries: &[String],
        funcs: &[EncodedFunction],
        leaf_index: &[(String, Vec<String>)],
        prefix_index: &[(String, Vec<String>)],
    ) -> Self {
        Self {
            bytes: Cow::Owned(encode(entries, funcs, leaf_index, prefix_index)),
        }
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    fn slot(&self, i: usize) -> u32 {
        let at = i * 4;
        u32::from_le_bytes([
            self.bytes[at],
            self.bytes[at + 1],
            self.bytes[at + 2],
            self.bytes[at + 3],
        ])
    }

    fn u32_at(&self, byte_off: u32, i: u32) -> u32 {
        let at = byte_off as usize + i as usize * 4;
        u32::from_le_bytes([
            self.bytes[at],
            self.bytes[at + 1],
            self.bytes[at + 2],
            self.bytes[at + 3],
        ])
    }

    /// The `i`-th interned string.
    fn s(&self, i: u32) -> &str {
        let off_tab = self.slot(H_OFF_STR_OFF);
        let blob = self.slot(H_OFF_STR_BLOB) as usize;
        let start = blob + self.u32_at(off_tab, i) as usize;
        let end = blob + self.u32_at(off_tab, i + 1) as usize;
        std::str::from_utf8(&self.bytes[start..end]).unwrap_or("")
    }

    pub fn function_count(&self) -> usize {
        self.slot(H_N_FUNCS) as usize
    }

    pub fn entry_count(&self) -> usize {
        self.slot(H_N_ENTRIES) as usize
    }

    fn find_sorted(&self, keys_off: u32, n: u32, needle: &str) -> Option<u32> {
        self.find_by(n, needle, |i| self.u32_at(keys_off, i))
    }

    fn find_by(&self, n: u32, needle: &str, key: impl Fn(u32) -> u32) -> Option<u32> {
        let (mut lo, mut hi) = (0u32, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let s = self.s(key(mid));
            match s.cmp(needle) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    /// Position of `name` in the sorted function table.
    pub fn function_index(&self, name: &str) -> Option<u32> {
        self.find_by(self.slot(H_N_FUNCS), name, |i| i)
    }

    pub fn function_name(&self, idx: u32) -> &str {
        assert!(idx < self.slot(H_N_FUNCS));
        self.s(idx)
    }

    /// Archive entry index that defines `name`, first-wins.
    pub fn module_of(&self, name: &str) -> Option<u32> {
        let i = self.function_index(name)?;
        Some(self.u32_at(self.slot(H_OFF_FUNC_MOD), i))
    }

    pub fn module_of_index(&self, idx: u32) -> u32 {
        self.u32_at(self.slot(H_OFF_FUNC_MOD), idx)
    }

    /// Callee names emitted by the body of function `idx`.
    pub fn callees(&self, idx: u32) -> impl Iterator<Item = &str> + '_ {
        self.callee_targets(idx).map(|(name, _)| name)
    }

    /// The same ordered edges as `callees`, with bake-time exact resolution.
    /// The caller still handles markers before considering exact matches.
    pub fn callee_targets(&self, idx: u32) -> impl Iterator<Item = (&str, Option<u32>)> + '_ {
        let row = self.u32_at(self.slot(H_OFF_EDGE_ROW), idx);
        let data = self.slot(H_OFF_EDGE_DATA);
        let count = self.u32_at(data, row);
        let n = self.slot(H_N_FUNCS);
        (0..count).map(move |i| {
            let target = self.u32_at(data, row + 1 + i);
            (self.s(target), (target < n).then_some(target))
        })
    }

    fn index_lookup(
        &self,
        keys_off: u32,
        n: u32,
        offs_off: u32,
        vals_off: u32,
        key: &str,
    ) -> Option<impl Iterator<Item = u32> + '_> {
        let k = self.find_sorted(keys_off, n, key)?;
        let start = self.u32_at(offs_off, k);
        let end = self.u32_at(offs_off, k + 1);
        Some((start..end).map(move |i| self.u32_at(vals_off, i)))
    }

    /// Function indices whose qualified name ends in `.<leaf>`.
    pub fn leaf_matches(&self, leaf: &str) -> Option<impl Iterator<Item = u32> + '_> {
        self.index_lookup(
            self.slot(H_OFF_LEAF_KEY),
            self.slot(H_N_LEAF),
            self.slot(H_OFF_LEAF_OFF),
            self.slot(H_OFF_LEAF_VAL),
            leaf,
        )
    }

    /// How many qualified names share this leaf — the number the
    /// fanout cap is compared against, answered without materialising
    /// the list.
    pub fn leaf_match_count(&self, leaf: &str) -> usize {
        let keys = self.slot(H_OFF_LEAF_KEY);
        let Some(k) = self.find_sorted(keys, self.slot(H_N_LEAF), leaf) else {
            return 0;
        };
        let offs = self.slot(H_OFF_LEAF_OFF);
        (self.u32_at(offs, k + 1) - self.u32_at(offs, k)) as usize
    }

    /// Function indices whose qualified name starts with `<prefix>.`.
    pub fn prefix_matches(&self, prefix: &str) -> Option<impl Iterator<Item = u32> + '_> {
        self.index_lookup(
            self.slot(H_OFF_PREF_KEY),
            self.slot(H_N_PREF),
            self.slot(H_OFF_PREF_OFF),
            self.slot(H_OFF_PREF_VAL),
            prefix,
        )
    }

    /// True when SOME archive symbol is spelled exactly `name`, either
    /// as a leaf of a qualified name or as a whole descriptor name.
    pub fn carries_simple_name(&self, name: &str) -> bool {
        self.find_sorted(self.slot(H_OFF_LEAF_KEY), self.slot(H_N_LEAF), name)
            .is_some()
            || self.function_index(name).is_some()
    }

    pub fn entry_name(&self, idx: u32) -> &str {
        self.s(self.u32_at(self.slot(H_OFF_ENTRY_NAME), idx))
    }

    /// Archive entry index for an entry NAME (`core.text`).
    pub fn entry_index(&self, name: &str) -> Option<u32> {
        let sort = self.slot(H_OFF_ENTRY_SORT);
        let n = self.slot(H_N_ENTRIES);
        let (mut lo, mut hi) = (0u32, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let e = self.u32_at(sort, mid);
            match self.entry_name(e).cmp(name) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => return Some(e),
            }
        }
        None
    }

    /// Longest-dot-prefix home-module resolution for a qualified name
    /// with no function descriptor (variant constructor, FFI extern,
    /// re-export spelling).  `a.b.c.D` tries `a.b.c`, then `a.b`, then
    /// `a`.  Bounded by segment count — no fanout.
    pub fn home_module_of(&self, name: &str) -> Option<u32> {
        let mut prefix = name;
        while let Some(pos) = prefix.rfind('.') {
            prefix = &prefix[..pos];
            if let Some(idx) = self.entry_index(prefix) {
                return Some(idx);
            }
        }
        None
    }
}
