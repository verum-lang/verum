//! The same invocation drives a per-file interpreter worker, a retry, and
//! a native worker (including the native leg of differential testing).
use super::{IgnoreMode, TestOptions, Tier};
use crate::feature_overrides::LanguageFeatureOverrides;
use std::path::{Path, PathBuf};
use std::process::Command;
use verum_common::Text;
use verum_compiler::options::VerifyMode;

// A file argument narrows discovery only. The child acquires a live
// execution lock just like any other process that compiles a test.
#[derive(Default, clap::Args)]
pub(crate) struct Child {
    #[arg(
        long = "verum-test-native-file",
        hide = true,
        group = "test_worker",
        conflicts_with = "list",
        requires_all = ["exact", "filter"]
    )]
    native_file: Option<PathBuf>,
    #[arg(
        long = "verum-test-interp-file",
        hide = true,
        group = "test_worker",
        conflicts_with = "list",
        requires = "interp"
    )]
    interp_file: Option<PathBuf>,
    #[arg(
        long = "verum-test-verify",
        hide = true,
        requires = "test_worker",
        value_parser = parse_worker_verify
    )]
    pub verify: Option<VerifyMode>,
}

fn parse_worker_verify(value: &str) -> Result<VerifyMode, &'static str> {
    super::parse_verify(value).ok_or("invalid test worker verification mode")
}

impl Child {
    pub(crate) fn native(&self) -> bool {
        self.native_file.is_some()
    }

    pub(crate) fn file(&self) -> Option<&Path> {
        self.native_file.as_deref().or(self.interp_file.as_deref())
    }

    // Child input can narrow the parent's discovery rules, never add a file.
    pub(crate) fn selects(&self, path: &Path) -> bool {
        self.file()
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

    /// Count independent jobs. A file worker acquires one execution slot
    /// even when its single file contains many tests.
    pub(crate) fn parallelism(&self, child: &Child, parallel: bool, jobs: usize) -> usize {
        if !parallel || child.file().is_some() || jobs <= 1 {
            return 1;
        }
        // The lease may still grant fewer slots when a peer is active.
        let available = jobs.min(super::shared_budget::SLOTS);
        self.opts
            .test_threads
            .unwrap_or(available)
            .clamp(1, available)
    }

    pub(crate) fn command(&self, exe: &Path, file: &Path, name: Option<&str>) -> Command {
        let opts = self.opts;
        let mut cmd = Command::new(exe);
        // A differential --interp run also needs native isolation.
        let file_arg = if self.native {
            "--verum-test-native-file"
        } else {
            "--verum-test-interp-file"
        };
        cmd.current_dir(self.project)
            // Archive loading can reach global Rayon before test dispatch.
            .env("RAYON_NUM_THREADS", "1")
            .args([
                "test",
                match opts.tier {
                    Tier::Aot => "--aot",
                    Tier::Interpret => "--interp",
                },
                "--format",
                "json",
            ])
            .arg(file_arg)
            .arg(file)
            .args(IgnoreMode::from_opts(opts).child_args());

        // TestOptions.verify is internal. There is no public verum test
        // --verify option. Never inherit an unrelated private override.
        if let Some(mode) = &opts.verify {
            cmd.arg("--verum-test-verify").arg(mode.as_str());
        }
        if let Some(filter) = name.or_else(|| opts.filter.as_ref().map(Text::as_str)) {
            cmd.arg(format!("--filter={filter}"));
        }
        if name.is_some() || opts.exact {
            cmd.arg("--exact");
        }
        // File batches, native tests and retries each own one slot.
        cmd.args(["--test-threads", "1"]);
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
