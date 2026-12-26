//! Whole-command boundary for a separately installed native toolchain.
//! Both sides resolve the public command and compare the effective route.
//! A disk entry is also bound to the exact bytes and policy admitted by the
//! launcher. Only the worker may open a native cache entry or compile code.
use crate::commands::file::FileRun;
use crate::tier::{self, Tier};
use crate::{CliError, Commands, Result};
use std::ffi::OsString;
use std::path::Path;
use verum_common::{List, Maybe};

const PREFIX: &str = "--verum-aot-v1=";

pub(crate) struct Request(Maybe<blake3::Hash>);

impl Request {
    pub(crate) fn take(argv: &mut List<OsString>) -> Result<Self> {
        let Some(value) = argv
            .get(1)
            .and_then(|a| a.to_str())
            .and_then(|s| s.strip_prefix(PREFIX))
        else {
            return Ok(Self(None));
        };
        if !cfg!(feature = "embedded-aot") {
            return Err(CliError::Custom(
                "verum-aot lacks native code generation".into(),
            ));
        }
        let digest = blake3::Hash::from_hex(value)
            .map_err(|_| CliError::InvalidArgument("invalid verum-aot request".into()))?;
        argv.remove(1);
        Ok(Self(Some(digest)))
    }

    /// Project runs are resolved once their own manifest has been loaded.
    pub(crate) fn dispatch(
        &self,
        command: Option<&Commands>,
        file: Option<&FileRun>,
    ) -> Result<()> {
        if let Some(file) = file {
            let Some(digest) = file.native_admission() else {
                return self.route(false, "script", &[], None);
            };
            return self.route(true, "script", digest.as_bytes(), None);
        }
        let native = match command {
            Some(Commands::Build { .. }) => true,
            Some(Commands::Watch { command, aot, .. }) => {
                *aot || matches!(command.as_str(), "build" | "test")
            }
            Some(Commands::Test { list: true, .. }) => false,
            Some(Commands::Test { .. }) if native_test_child() => true,
            Some(Commands::Test {
                interp,
                aot,
                feature_overrides,
                ..
            })
            | Some(Commands::Bench {
                interp,
                aot,
                feature_overrides,
                ..
            }) => {
                tier::resolve(*interp, *aot, feature_overrides.tier.as_ref(), Tier::Aot)?.tier
                    == Tier::Aot
            }
            Some(Commands::Run {
                file,
                eval,
                interp,
                aot,
                feature_overrides,
                ..
            }) => {
                if eval.is_none() && file.as_deref() != Some("-") {
                    return Ok(());
                }
                tier::resolve(
                    *interp,
                    *aot,
                    feature_overrides.tier.as_ref(),
                    Tier::Interpret,
                )?
                .tier
                    == Tier::Aot
            }
            _ => false,
        };
        self.route(native, "command", &[], None)
    }

    pub(crate) fn project(&self, native: bool, original_dir: &Path) -> Result<()> {
        let project = std::env::current_dir()?;
        self.route(
            native,
            "project",
            project.as_os_str().as_encoded_bytes(),
            Some(original_dir),
        )
    }

    fn route(&self, native: bool, kind: &str, input: &[u8], cwd: Option<&Path>) -> Result<()> {
        if !native {
            if self.0.is_some() {
                return Err(CliError::InvalidArgument(
                    "verum-aot request changed execution tier".into(),
                ));
            }
            return Ok(());
        }
        if cfg!(feature = "embedded-aot") && self.0.is_none() {
            return Ok(());
        }
        // Component matching assumes a trusted installation directory. This
        // handshake detects mixed packages, it cannot authenticate an installer.
        let receipt =
            verum_compiler::embedded_stdlib_vbc::runtime_bake_identity().ok_or_else(|| {
                CliError::Custom("verum-aot requires a verified standard library".into())
            })?;
        let mut digest = blake3::Hasher::new_derive_key("verum native command v1");
        for field in [env!("CARGO_PKG_VERSION"), env!("TARGET"), receipt, kind] {
            digest.update(field.as_bytes());
            digest.update(&[0]);
        }
        let binding = digest.update(input).finalize();
        if let Some(expected) = self.0 {
            if binding != expected {
                return Err(CliError::InvalidArgument(
                    "verum-aot component, standard library or execution input changed".into(),
                ));
            }
            return Ok(());
        }
        let runtime = std::env::current_exe()?;
        let mut command = crate::commands::component::sibling(&runtime, "verum-aot")?;
        command
            .arg(format!("{PREFIX}{binding}"))
            .args(std::env::args_os().skip(1));
        if let Some(dir) = cwd {
            command.current_dir(dir);
        }
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            Err(CliError::Custom(format!(
                "cannot execute verum-aot: {}",
                command.exec()
            )))
        }
        #[cfg(not(unix))]
        {
            let status = command.status()?;
            std::process::exit(status.code().unwrap_or(1))
        }
    }
}

// Differential testing uses a native worker even with --interp. The tier
// flag still denotes the tier requested by the parent.
pub(crate) fn native_test_child() -> bool {
    crate::commands::test::worker::Child::read(|key| std::env::var_os(key)).native
}
