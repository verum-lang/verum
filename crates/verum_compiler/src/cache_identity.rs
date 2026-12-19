//! Content identity shared by executable compilation caches.
//!
//! Executables must remain immutable while running. A version, file length or
//! timestamp cannot distinguish incompatible compilers. Missing or changing
//! executable bytes therefore cannot authorize reuse of a compiled artifact.
//!
//! Fast path (T5582 / M3A): Mach-O (`LC_UUID`) and ELF (`PT_NOTE` /
//! `NT_GNU_BUILD_ID`) executables carry linker-generated content digests in
//! their headers. Reading the build ID plus file length avoids hashing ~200 MB
//! of binary on every CLI invocation while preserving strict content identity.
//! Any non-Mach-O/ELF file, stripped/zero build-ID binary, or malformed header
//! rewinds to offset 0 and hashes the entire file with BLAKE3.

use std::{
    fs::File,
    io::{self, Read, Seek, SeekFrom},
    path::Path,
    sync::OnceLock,
};

const MAX_MACHO_LOAD_CMDS_BYTES: usize = 1 << 20; // 1 MiB cap
const MAX_FAT_ARCHES: usize = 16;
const MAX_ELF_PHNUM: usize = 256;
const MAX_ELF_NOTE_BYTES: usize = 64 * 1024;

/// Digest the current executable once per process, retaining failures as well
/// as successes. Consumers choose whether an unavailable cache is fatal; they
/// must not replace a missing identity with a weaker key.
pub fn executable() -> io::Result<&'static blake3::Hash> {
    static IDENTITY: OnceLock<io::Result<blake3::Hash>> = OnceLock::new();
    IDENTITY
        .get_or_init(|| file(&std::env::current_exe()?))
        .as_ref()
        .map_err(|error| io::Error::new(error.kind(), error.to_string()))
}

/// Hash a nonempty regular tool file, refusing observed changes during reading.
/// Copying identical bytes preserves the identity regardless of timestamps.
pub fn file(path: &Path) -> io::Result<blake3::Hash> {
    let mut file = File::open(path)?;
    let before = file.metadata()?;
    if !before.is_file() || before.len() == 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "compiler is not a nonempty regular file",
        ));
    }
    let digest = if let Some((tag, build_id)) = try_read_binary_build_id(&mut file, before.len())? {
        let mut hash = blake3::Hasher::new();
        hash.update(b"verum-cache-id-v1\0");
        hash.update(tag.as_bytes());
        hash.update(&[0]);
        hash.update(&before.len().to_le_bytes());
        hash.update(&build_id);
        hash.finalize()
    } else {
        file.seek(SeekFrom::Start(0))?;
        let mut hash = blake3::Hasher::new();
        hash.update_reader(&mut file)?;
        hash.finalize()
    };
    let after = file.metadata()?;
    if before.len() != after.len() || before.modified()? != after.modified()? {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "compiler changed while computing its identity",
        ));
    }
    Ok(digest)
}

fn read_exact_at(file: &mut File, offset: u64, buf: &mut [u8]) -> io::Result<bool> {
    file.seek(SeekFrom::Start(offset))?;
    match file.read_exact(buf) {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Ok(false),
        Err(e) => Err(e),
    }
}

fn is_all_zero(bytes: &[u8]) -> bool {
    bytes.iter().all(|&b| b == 0)
}

fn read_macho_slice_uuid(
    file: &mut File,
    slice_offset: u64,
    slice_len: u64,
) -> io::Result<Option<[u8; 16]>> {
    if slice_len < 28 {
        return Ok(None);
    }
    let mut hdr = [0u8; 32];
    let probe_len = slice_len.min(32) as usize;
    if !read_exact_at(file, slice_offset, &mut hdr[..probe_len])? {
        return Ok(None);
    }
    let magic = u32::from_le_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]);
    let header_len: u64 = match magic {
        0xfeed_facf if probe_len >= 32 => 32, // MH_MAGIC_64 (LE)
        0xfeed_face => 28,                    // MH_MAGIC (LE)
        _ => return Ok(None),
    };
    let ncmds = u32::from_le_bytes([hdr[16], hdr[17], hdr[18], hdr[19]]) as usize;
    let sizeofcmds = u32::from_le_bytes([hdr[20], hdr[21], hdr[22], hdr[23]]) as usize;
    if sizeofcmds == 0
        || sizeofcmds > MAX_MACHO_LOAD_CMDS_BYTES
        || header_len.saturating_add(sizeofcmds as u64) > slice_len
    {
        return Ok(None);
    }
    let mut cmds = vec![0u8; sizeofcmds];
    if !read_exact_at(file, slice_offset + header_len, &mut cmds)? {
        return Ok(None);
    }
    let mut pos = 0usize;
    for _ in 0..ncmds {
        if pos + 8 > cmds.len() {
            return Ok(None);
        }
        let cmd = u32::from_le_bytes([cmds[pos], cmds[pos + 1], cmds[pos + 2], cmds[pos + 3]]);
        let cmdsize =
            u32::from_le_bytes([cmds[pos + 4], cmds[pos + 5], cmds[pos + 6], cmds[pos + 7]])
                as usize;
        if cmdsize < 8 || cmdsize % 4 != 0 || pos + cmdsize > cmds.len() {
            return Ok(None);
        }
        if cmd == 0x1b {
            // LC_UUID
            if cmdsize != 24 {
                return Ok(None);
            }
            let mut uuid = [0u8; 16];
            uuid.copy_from_slice(&cmds[pos + 8..pos + 24]);
            if is_all_zero(&uuid) {
                return Ok(None);
            }
            return Ok(Some(uuid));
        }
        pos += cmdsize;
    }
    Ok(None)
}

fn read_fat_macho_uuids(
    file: &mut File,
    file_len: u64,
    is_64: bool,
) -> io::Result<Option<Vec<u8>>> {
    let mut hdr = [0u8; 8];
    if !read_exact_at(file, 0, &mut hdr)? {
        return Ok(None);
    }
    let nfat = u32::from_be_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]) as usize;
    if nfat == 0 || nfat > MAX_FAT_ARCHES {
        return Ok(None);
    }
    let entry_size = if is_64 { 32usize } else { 20usize };
    let table_len = nfat.saturating_mul(entry_size);
    if 8u64.saturating_add(table_len as u64) > file_len {
        return Ok(None);
    }
    let mut table = vec![0u8; table_len];
    if !read_exact_at(file, 8, &mut table)? {
        return Ok(None);
    }
    let mut combined = Vec::with_capacity(nfat * 16);
    for i in 0..nfat {
        let base = i * entry_size;
        let (off, size) = if is_64 {
            let off = u64::from_be_bytes(table[base + 8..base + 16].try_into().unwrap());
            let size = u64::from_be_bytes(table[base + 16..base + 24].try_into().unwrap());
            (off, size)
        } else {
            let off = u32::from_be_bytes(table[base + 8..base + 12].try_into().unwrap()) as u64;
            let size = u32::from_be_bytes(table[base + 12..base + 16].try_into().unwrap()) as u64;
            (off, size)
        };
        if off.saturating_add(size) > file_len {
            return Ok(None);
        }
        let Some(uuid) = read_macho_slice_uuid(file, off, size)? else {
            return Ok(None);
        };
        combined.extend_from_slice(&uuid);
    }
    Ok(Some(combined))
}

fn read_elf_build_id(file: &mut File, file_len: u64) -> io::Result<Option<Vec<u8>>> {
    if file_len < 52 {
        return Ok(None);
    }
    let mut ehdr = [0u8; 64];
    let read_len = file_len.min(64) as usize;
    if !read_exact_at(file, 0, &mut ehdr[..read_len])? {
        return Ok(None);
    }
    let class = ehdr[4];
    let data_enc = ehdr[5];
    let is_64 = match class {
        1 => false,
        2 if read_len >= 64 => true,
        _ => return Ok(None),
    };
    let le = match data_enc {
        1 => true,
        2 => false,
        _ => return Ok(None),
    };
    let r_u16 = |b: &[u8]| {
        if le {
            u16::from_le_bytes([b[0], b[1]])
        } else {
            u16::from_be_bytes([b[0], b[1]])
        }
    };
    let r_u32 = |b: &[u8]| {
        if le {
            u32::from_le_bytes([b[0], b[1], b[2], b[3]])
        } else {
            u32::from_be_bytes([b[0], b[1], b[2], b[3]])
        }
    };
    let r_u64 = |b: &[u8]| {
        if le {
            u64::from_le_bytes(b[..8].try_into().unwrap())
        } else {
            u64::from_be_bytes(b[..8].try_into().unwrap())
        }
    };

    let (e_phoff, e_phentsize, e_phnum) = if is_64 {
        (
            r_u64(&ehdr[32..40]),
            r_u16(&ehdr[54..56]) as usize,
            r_u16(&ehdr[56..58]) as usize,
        )
    } else {
        (
            r_u32(&ehdr[28..32]) as u64,
            r_u16(&ehdr[42..44]) as usize,
            r_u16(&ehdr[44..46]) as usize,
        )
    };
    let min_phent = if is_64 { 56usize } else { 32usize };
    if e_phnum == 0
        || e_phnum == 0xffff
        || e_phnum > MAX_ELF_PHNUM
        || e_phentsize < min_phent
    {
        return Ok(None);
    }
    let ph_table_len = e_phnum.saturating_mul(e_phentsize);
    if e_phoff.saturating_add(ph_table_len as u64) > file_len {
        return Ok(None);
    }
    let mut phdrs = vec![0u8; ph_table_len];
    if !read_exact_at(file, e_phoff, &mut phdrs)? {
        return Ok(None);
    }
    for i in 0..e_phnum {
        let ph = &phdrs[i * e_phentsize..(i + 1) * e_phentsize];
        let p_type = r_u32(&ph[0..4]);
        if p_type != 4 {
            // PT_NOTE
            continue;
        }
        let (p_offset, p_filesz, p_align) = if is_64 {
            (r_u64(&ph[8..16]), r_u64(&ph[32..40]), r_u64(&ph[48..56]))
        } else {
            (
                r_u32(&ph[4..8]) as u64,
                r_u32(&ph[16..20]) as u64,
                r_u32(&ph[28..32]) as u64,
            )
        };
        if p_filesz == 0
            || p_filesz > MAX_ELF_NOTE_BYTES as u64
            || p_offset.saturating_add(p_filesz) > file_len
        {
            continue;
        }
        let mut note = vec![0u8; p_filesz as usize];
        if !read_exact_at(file, p_offset, &mut note)? {
            continue;
        }
        let align = if p_align == 8 { 8usize } else { 4usize };
        let align_up = |n: usize| (n + (align - 1)) & !(align - 1);
        let mut pos = 0usize;
        while pos + 12 <= note.len() {
            let namesz = r_u32(&note[pos..pos + 4]) as usize;
            let descsz = r_u32(&note[pos + 4..pos + 8]) as usize;
            let ntype = r_u32(&note[pos + 8..pos + 12]);
            let name_start = pos + 12;
            let Some(name_end) = name_start.checked_add(namesz) else {
                break;
            };
            let desc_start = align_up(name_end);
            let Some(desc_end) = desc_start.checked_add(descsz) else {
                break;
            };
            if desc_end > note.len() {
                break;
            }
            if ntype == 3
                && &note[name_start..name_end] == b"GNU\0"
                && (16..=64).contains(&descsz)
                && !is_all_zero(&note[desc_start..desc_end])
            {
                return Ok(Some(note[desc_start..desc_end].to_vec()));
            }
            let next = align_up(desc_end);
            if next <= pos {
                break;
            }
            pos = next;
        }
    }
    Ok(None)
}

/// Extract a linker-generated build ID from Mach-O (`LC_UUID`) or ELF
/// (`PT_NOTE` `NT_GNU_BUILD_ID`) headers. Returns `Ok(None)` for any other
/// file format or missing/malformed/zero build ID so callers fall back cleanly
/// to hashing the full file bytes.
fn try_read_binary_build_id(
    file: &mut File,
    file_len: u64,
) -> io::Result<Option<(&'static str, Vec<u8>)>> {
    if file_len < 4 {
        return Ok(None);
    }
    let mut magic = [0u8; 4];
    if !read_exact_at(file, 0, &mut magic)? {
        return Ok(None);
    }
    let le = u32::from_le_bytes(magic);
    let be = u32::from_be_bytes(magic);
    if le == 0xfeed_facf || le == 0xfeed_face {
        return Ok(read_macho_slice_uuid(file, 0, file_len)?.map(|u| ("macho-uuid", u.to_vec())));
    }
    if be == 0xcafe_babe {
        return Ok(read_fat_macho_uuids(file, file_len, false)?.map(|u| ("macho-fat-uuid", u)));
    }
    if be == 0xcafe_babf {
        return Ok(read_fat_macho_uuids(file, file_len, true)?.map(|u| ("macho-fat64-uuid", u)));
    }
    if magic == *b"\x7fELF" {
        return Ok(read_elf_build_id(file, file_len)?.map(|id| ("elf-build-id", id)));
    }
    Ok(None)
}
