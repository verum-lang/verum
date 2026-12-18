//! The same invocation drives a per-file interpreter worker, a retry, and
//! a native worker (including the native leg of differential testing).
use super::{IgnoreMode, TestOptions, Tier};
use crate::feature_overrides::LanguageFeatureOverrides;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;
use verum_common::Text;

const NATIVE: &str = "VERUM_TEST_AOT_CHILD";
const INTERP: &str = "VERUM_TEST_INTERP_CHILD";
const FILE: &str = "VERUM_TEST_CHILD_FILE";
const VERIFY: &str = "VERUM_TEST_CHILD_VERIFY";

#[derive(Default)]
pub(crate) struct Child {
    pub native: bool,
    pub interp: bool,
    file: Option<PathBuf>,
    pub verify: Option<Text>,
}

impl Child {
    pub(crate) fn read(get: impl Fn(&str) -> Option<OsString>) -> Self {
        let native = get(NATIVE).is_some();
        let interp = get(INTERP).is_some();
        if !native && !interp {
            return Self::default();
        }
        Self {
            native,
            interp,
            file: get(FILE).map(PathBuf::from),
            verify: get(VERIFY)
                .and_then(|value| value.into_string().ok())
                .map(Text::from),
        }
    }
    // Child input can narrow the parent's discovery rules, never add a file.
    pub(crate) fn selects(&self, path: &Path) -> bool {
        self.file
            .as_deref()
            .is_none_or(|selected| selected.as_os_str() == path.as_os_str())
    }
}

pub(crate) struct Workers<'a> {
    project: &'a Path,
    opts: &'a TestOptions,
    features: Option<&'a LanguageFeatureOverrides>,
    pub native: bool,
}

impl<'a> Workers<'a> {
    pub(crate) fn new(
        project: &'a Path,
        opts: &'a TestOptions,
        features: Option<&'a LanguageFeatureOverrides>,
        differential: bool,
    ) -> Self {
        Self {
            project,
            opts,
            features,
            native: opts.tier == Tier::Aot || differential,
        }
    }

    pub(crate) fn command(&self, exe: &Path, file: &Path, name: Option<&str>) -> Command {
        let opts = self.opts;
        let mut cmd = Command::new(exe);
        // The marker selects the isolation boundary. The tier flag must
        // still reflect what the parent resolved, even for --interp plus
        // -Z test.differential=true.
        let (marker, other) = if self.native {
            (NATIVE, INTERP)
        } else {
            (INTERP, NATIVE)
        };
        cmd.current_dir(self.project)
            .env(marker, "1")
            .env_remove(other)
            .env(FILE, file)
            .args([
                "test",
                match opts.tier {
                    Tier::Aot => "--aot",
                    Tier::Interpret => "--interp",
                },
                "--format",
                "json",
            ])
            .args(IgnoreMode::from_opts(opts).child_args());

        // TestOptions.verify is internal. There is no public verum test
        // --verify option. Never inherit an unrelated private override.
        if let Some(mode) = &opts.verify {
            cmd.env(VERIFY, mode.as_str());
        } else {
            cmd.env_remove(VERIFY);
        }
        if let Some(filter) = name.or_else(|| opts.filter.as_ref().map(Text::as_str)) {
            cmd.arg(format!("--filter={filter}"));
        }
        if name.is_some() || opts.exact {
            cmd.arg("--exact");
        }
        let threads = if name.is_some() {
            Some(1)
        } else {
            opts.test_threads
        };
        if let Some(n) = threads {
            cmd.arg("--test-threads").arg(n.to_string());
        }
        for skip in &opts.skip {
            cmd.arg(format!("--skip={skip}"));
        }
        if opts.release {
            cmd.arg("--release");
        }
        if opts.coverage {
            cmd.arg("--coverage");
        }
        if let Some(features) = self.features {
            append_features(&mut cmd, features);
        }
        cmd
    }
}

// The global OnceLock is process-local. Replay both layers through the
// ordinary CLI parser, keeping repeated assignments in their original order.
// Destructure exhaustively so new language options require a decision here.
fn append_features(cmd: &mut Command, features: &LanguageFeatureOverrides) {
    let LanguageFeatureOverrides {
        tier,
        gpu,
        no_gpu,
        gpu_backend,
        cbgr,
        scheduler,
        no_refinement,
        no_cubical,
        no_dependent,
        universe_poly,
        no_unsafe,
        capabilities,
        mls,
        no_compile_time,
        no_derive,
        dap,
        no_dap,
        dap_port,
        raw_overrides,
    } = features;
    for value in raw_overrides {
        cmd.arg(format!("--set={value}"));
    }
    for (flag, enabled) in [
        ("--gpu", gpu),
        ("--no-gpu", no_gpu),
        ("--no-refinement", no_refinement),
        ("--no-cubical", no_cubical),
        ("--no-dependent", no_dependent),
        ("--universe-poly", universe_poly),
        ("--no-unsafe", no_unsafe),
        ("--capabilities", capabilities),
        ("--no-compile-time", no_compile_time),
        ("--no-derive", no_derive),
        ("--dap", dap),
        ("--no-dap", no_dap),
    ] {
        if *enabled {
            cmd.arg(flag);
        }
    }
    for (flag, value) in [
        ("--tier", tier),
        ("--gpu-backend", gpu_backend),
        ("--cbgr", cbgr),
        ("--scheduler", scheduler),
        ("--mls", mls),
    ] {
        if let Some(value) = value {
            cmd.arg(format!("{flag}={value}"));
        }
    }
    if let Some(port) = dap_port {
        cmd.arg(format!("--dap-port={port}"));
    }
}
