//! Platform listeners own their public name until shutdown.
use std::io;
#[cfg(unix)]
use std::path::Path;
#[cfg(windows)]
use tokio::net::windows::named_pipe::{NamedPipeServer, ServerOptions};
#[cfg(unix)]
use tokio::net::{UnixListener, UnixStream};

#[cfg(unix)]
pub(super) struct UnixEndpoint<'a> {
    listener: UnixListener,
    path: &'a Path,
    identity: (u64, u64),
}

#[cfg(unix)]
impl<'a> UnixEndpoint<'a> {
    fn identity(path: &Path) -> io::Result<(u64, u64)> {
        use std::os::unix::fs::{FileTypeExt, MetadataExt};
        let metadata = std::fs::symlink_metadata(path)?;
        if !metadata.file_type().is_socket() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "endpoint is not a socket",
            ));
        }
        Ok((metadata.dev(), metadata.ino()))
    }

    pub(super) fn bind(path: &'a Path) -> io::Result<Self> {
        // Bind is the exclusive operation. Never probe-and-unlink a path on
        // startup, even if a previous listener appears to be unresponsive.
        let listener = UnixListener::bind(path)?;
        let identity = Self::identity(path)?;
        Ok(Self {
            listener,
            path,
            identity,
        })
    }

    pub(super) async fn accept(&self) -> io::Result<UnixStream> {
        self.listener.accept().await.map(|(stream, _)| stream)
    }

    pub(super) fn close(self) -> io::Result<()> {
        // Keep the original listener alive during the check. Its descriptor
        // and the filesystem socket need not expose the same inode.
        if Self::identity(self.path)? != self.identity {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "socket ownership changed",
            ));
        }
        std::fs::remove_file(self.path)
    }
}

#[cfg(windows)]
pub(super) struct WindowsEndpoint<'a> {
    pending: NamedPipeServer,
    name: &'a str,
}

#[cfg(windows)]
impl<'a> WindowsEndpoint<'a> {
    pub(super) fn bind(name: &'a str) -> io::Result<Self> {
        let pending = ServerOptions::new()
            .first_pipe_instance(true)
            .create(name)?;
        Ok(Self { pending, name })
    }

    pub(super) async fn accept(&mut self) -> io::Result<NamedPipeServer> {
        self.pending.connect().await?;
        // Only the initial claim is exclusive. Keep the connected handle
        // alive until a successor is listening under the same name.
        let next = ServerOptions::new().create(self.name)?;
        Ok(std::mem::replace(&mut self.pending, next))
    }
}
