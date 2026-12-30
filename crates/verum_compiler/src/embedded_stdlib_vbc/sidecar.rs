//! Admission of a local runtime generation. Neither the directory nor its
//! contents supply any part of the expected identity.
use std::fs::{self, File, Metadata};
use std::io::{self, Read};
use std::path::Path;
use verum_common::List;

#[derive(Clone, Copy)]
pub(super) struct Expected {
    pub(super) len: usize,
    pub(super) digest: blake3::Hash,
}

pub(super) struct Pack {
    pub(super) archive: List<u8>,
    pub(super) metadata: List<u8>,
}

fn reject_link(meta: &Metadata) -> io::Result<()> {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
        if meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            return Err(io::Error::other("unexpected reparse point"));
        }
    }
    if meta.file_type().is_symlink() {
        return Err(io::Error::other("unexpected symbolic link"));
    }
    Ok(())
}

impl Pack {
    pub(super) fn open(
        executable: &Path,
        archive: Expected,
        metadata: Expected,
    ) -> io::Result<Self> {
        if !executable.is_absolute() {
            return Err(io::Error::other("expected an absolute executable path"));
        }
        let dir = executable
            .parent()
            .ok_or_else(|| io::Error::other("executable has no parent directory"))?
            .join("stdlib");
        let open = || {
            let info = fs::symlink_metadata(&dir)?;
            reject_link(&info)?;
            if !info.is_dir() {
                return Err(io::Error::other("expected a directory"));
            }
            let load = |name: &str, expected| {
                read_verified(&dir.join(name), expected)
                    .map_err(|e| io::Error::new(e.kind(), format!("{name}: {e}")))
            };
            // The identities are independent. Overlap the smaller metadata
            // file with the archive, then publish the pair in one operation.
            // A host without a spare thread runs the very same checks inline.
            std::thread::scope(|scope| {
                let read_metadata = || load("runtime.core_metadata", metadata);
                let worker = std::thread::Builder::new().spawn_scoped(scope, read_metadata);
                let archive = load("runtime.vbca", archive)?;
                let metadata = match worker {
                    Ok(worker) => worker
                        .join()
                        .map_err(|_| io::Error::other("metadata verification thread failed"))??,
                    Err(_) => read_metadata()?,
                };
                Ok(Self { archive, metadata })
            })
        };
        open().map_err(|e| io::Error::new(e.kind(), format!("{}: {e}", dir.display())))
    }
}

fn read_verified(path: &Path, expected: Expected) -> io::Result<List<u8>> {
    let mut options = File::options();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // A replaced file must not block startup by becoming a FIFO.
        options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
        options.custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
    }
    let mut file = options.open(path)?;
    let info = file.metadata()?;
    reject_link(&info)?;
    if !info.is_file() {
        return Err(io::Error::other("expected a regular file"));
    }
    if info.len() != expected.len as u64 || expected.len == 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("expected {} bytes, found {}", expected.len, info.len()),
        ));
    }
    // Hash exactly the private bytes we will retain. No second open, mutable
    // mapping, post-verification copy or allocation sized by untrusted input.
    // Reserve exact capacity without pre-zeroing 40+ MiB before the read
    // populates every byte via `BorrowedBuf`.
    let mut raw = Vec::with_capacity(expected.len);
    (&mut file).take(expected.len as u64).read_to_end(&mut raw)?;
    if raw.len() != expected.len || file.read(&mut [0])? != 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("expected {} bytes, found {}", expected.len, raw.len()),
        ));
    }
    if blake3::hash(&raw) != expected.digest {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "runtime digest mismatch",
        ));
    }
    Ok(List::from(raw))
}
