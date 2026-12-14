//! Optional diagnostics for Cargo's private stdlib cache. The compiler and
//! distributed SDK never load this file. It cannot authorize an archive.
use std::{
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
};

pub(crate) const REQUEST: &str = "VERUM_STDLIB_STAGE_AVAILABILITY";

pub(crate) fn path(archive: &Path) -> PathBuf {
    archive.with_added_extension("availability")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Counts {
    pub(crate) operations: u64,
    pub(crate) modules: u64,
}

type Digest = fn(&[u8]) -> [u8; 32];

impl Counts {
    // Two little-endian counters and a domain-separated BLAKE3 checksum
    // covering *both* counts and the entire verified v2 receipt identity.
    fn encode(self, receipt: &[u8; 32], digest: Digest) -> [u8; 48] {
        let mut input = [0; 56];
        input[..8].copy_from_slice(b"vr-avl-1");
        input[8..40].copy_from_slice(receipt);
        input[40..48].copy_from_slice(&self.operations.to_le_bytes());
        input[48..].copy_from_slice(&self.modules.to_le_bytes());
        let mut record = [0; 48];
        record[..16].copy_from_slice(&input[40..]);
        record[16..].copy_from_slice(&digest(&input));
        record
    }

    /// Only the nested producer writes into the build script's unique
    /// staging directory. Publication uses the outer lock and atomic rename.
    pub(crate) fn stage(self, archive: &Path, digest: Digest) -> io::Result<()> {
        let receipt = fs::read(archive.with_added_extension("receipt"))?;
        fs::File::create_new(path(archive))?.write_all(&self.encode(&digest(&receipt), digest))
    }

    pub(crate) fn read(archive: &Path, receipt: &[u8; 32], digest: Digest) -> Option<Self> {
        let path = path(archive);
        let meta = fs::symlink_metadata(&path).ok()?;
        if !meta.is_file() || meta.len() != 48 {
            return None;
        }
        let mut file = fs::File::open(path).ok()?;
        let mut record = [0; 48];
        file.read_exact(&mut record).ok()?;
        if file.read(&mut [0]).ok()? != 0 {
            return None;
        }
        let counts = Self {
            operations: u64::from_le_bytes(record[..8].try_into().ok()?),
            modules: u64::from_le_bytes(record[8..16].try_into().ok()?),
        };
        (counts.modules <= counts.operations
            && (counts.operations == 0) == (counts.modules == 0)
            && counts.encode(receipt, digest) == record)
            .then_some(counts)
    }
}
