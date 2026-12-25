//! Exercise the parser and completion generator used by the binary.
use crate::{Cli, Commands, LocalVerboseCommands, StdlibSub, script};
use clap::{CommandFactory, Parser, error::ErrorKind};
use verum_common::List;

fn parse_error(argv: &[&str], kind: ErrorKind) -> clap::Error {
    let error = Cli::try_parse_from(argv.iter().copied())
        .err()
        .expect("expected a clap diagnostic");
    assert_eq!(error.kind(), kind, "{error}");
    error
}

#[test]
fn command_catalogue_precedes_argument_construction() {
    let mut cli = Cli::command();
    for name in [
        "run",
        "audit",
        "build",
        "fmt",
        "version",
        "vbc-version",
        "stdlib",
    ] {
        let command = cli.find_subcommand(name).unwrap();
        assert!(command.get_about().is_some(), "{name}");
    }
    for name in ["run", "audit", "build"] {
        assert_eq!(
            cli.find_subcommand(name).unwrap().get_arguments().count(),
            0,
            "{name}"
        );
    }
    // Inspectors and completion generators can still materialize the entire tree.
    cli.build();
    let run = cli.find_subcommand("run").unwrap();
    assert!(
        run.get_arguments()
            .any(|arg| arg.get_long() == Some("interp"))
    );
    assert!(
        cli.find_subcommand("stdlib")
            .unwrap()
            .find_subcommand("verify")
            .is_some()
    );
}

#[test]
fn deferred_build_preserves_each_catalogue_description() {
    let catalog = Cli::command();
    let mut built = catalog.clone();
    built.build();
    for initial in catalog.get_subcommands() {
        let name = initial.get_name();
        let command = built.find_subcommand(name).unwrap();
        assert_eq!(command.get_about(), initial.get_about(), "{name} -h");
        assert_eq!(
            command.get_long_about(),
            initial.get_long_about(),
            "{name} --help"
        );
    }
}

#[test]
fn shared_argument_groups_leave_both_command_descriptions_intact() {
    // Check groups in isolation too. A later group could otherwise hide an
    // earlier overwrite in commands with several flattened argument sets.
    fn check<T: clap::Args>() {
        let parent = clap::Command::new("parent")
            .about("Short")
            .long_about("Long");
        let augmented = T::augment_args(parent.clone());
        let group = std::any::type_name::<T>();
        assert_eq!(augmented.get_about(), parent.get_about(), "{group}");
        assert_eq!(
            augmented.get_long_about(),
            parent.get_long_about(),
            "{group}"
        );
    }
    check::<crate::feature_overrides::LanguageFeatureOverrides>();
    check::<crate::tier::RunObservation>();
    check::<crate::script::permission_flags::PermissionFlags>();
    check::<crate::runtime_diagnostics::RuntimeReportArgs>();
    check::<crate::commands::doctor::DoctorArgs>();
}

#[test]
fn selected_command_preserves_defaults_global_options_and_raw_tail() {
    let cli = Cli::try_parse_from([
        "verum",
        "--quiet",
        "run",
        "--color",
        "never",
        "--interp",
        "--timings",
        "hello.vr",
        "--",
        "--aot",
        "-v",
    ])
    .unwrap();
    assert!(cli.quiet && !cli.verbose);
    assert_eq!(cli.color.as_str(), "never");
    let Some(Commands::Run {
        file,
        interp,
        aot,
        observation,
        args,
        ..
    }) = cli.command
    else {
        panic!("expected run");
    };
    assert_eq!(file.as_deref(), Some("hello.vr"));
    assert!(interp && !aot && observation.timings);
    assert_eq!(args, ["--aot", "-v"]);

    let catalog = Cli::command();
    let names: List<_> = catalog.get_subcommands().map(|s| s.get_name()).collect();
    let argv = script::rewrite_argv_for_script_mode_with_subcommands(
        ["verum", "--eval=42"].into_iter().map(Into::into).collect(),
        &names,
    );
    let cli = Cli::try_parse_from(argv).unwrap();
    assert_eq!(cli.color.as_str(), "auto");
    assert!(matches!(cli.command, Some(Commands::Run { eval: Some(expr), .. }) if expr == "42"));
}

#[test]
fn local_long_verbose_still_shadows_the_global_short_option() {
    for cmd in ["fmt", "version"] {
        parse_error(&["verum", cmd, "-v"], ErrorKind::UnknownArgument);
        let cli = Cli::try_parse_from(["verum", cmd, "--verbose"]).unwrap();
        assert!(matches!(
            cli.command,
            Some(Commands::LocalVerbose(
                LocalVerboseCommands::Fmt { verbose: true, .. }
                    | LocalVerboseCommands::Version { verbose: true }
            ))
        ));
    }
    let cli = Cli::try_parse_from(["verum", "stdlib", "verify", "--verbose"]).unwrap();
    assert!(matches!(
        cli.command,
        Some(Commands::Stdlib {
            sub: StdlibSub::Verify { verbose: true }
        })
    ));
    assert!(Cli::try_parse_from(["verum", "run", "-v"]).unwrap().verbose);
}

#[test]
fn deferred_flags_still_produce_clap_conflicts_requirements_and_suggestions() {
    parse_error(
        &["verum", "run", "--interp", "--aot"],
        ErrorKind::ArgumentConflict,
    );
    parse_error(
        &["verum", "run", "--runtime-report", "out.json"],
        ErrorKind::MissingRequiredArgument,
    );
    let misplaced = parse_error(&["verum", "--interp", "run"], ErrorKind::UnknownArgument);
    assert!(
        misplaced.to_string().contains("run --interp"),
        "{misplaced}"
    );
    let help = parse_error(&["verum", "run", "--help"], ErrorKind::DisplayHelp).to_string();
    assert!(help.contains("--interp") && help.contains("--runtime-report"));
    assert!(!help.contains("--execution-receipt"));
}

#[test]
fn shell_completions_include_options_of_unselected_commands() {
    let mut bash = List::<u8>::new();
    clap_complete::generate(
        clap_complete::Shell::Bash,
        &mut Cli::command(),
        "verum",
        &mut bash,
    );
    let script = std::str::from_utf8(&bash).unwrap();
    for flag in [
        "--stdin-mode",
        "--runtime-report",
        "--allow-empty",
        "--on-parse-error",
    ] {
        assert!(script.contains(flag), "missing {flag}");
    }
}
