//! One host SDK for the LLVM, LLD, MLIR and TableGen bindings.
//! The in-tree C and C++ interfaces are tied to one exact release.
use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

pub const RELEASE: &str = "23.1.8";
pub const COMMIT: &str = "8bd1f7f0e77138b8a5a310dd1d74e74510aa32a3";

pub fn check_pin(config: &str, package: &str) -> Result<BTreeSet<String>, String> {
    let file = config
        .parse::<toml::Table>()
        .map_err(|err| format!("invalid llvm.toml: {err}"))?;
    let llvm = file
        .get("llvm")
        .and_then(toml::Value::as_table)
        .ok_or("llvm.toml is missing [llvm]")?;
    let tag = format!("llvmorg-{RELEASE}");
    for (key, expected) in [("tag", tag.as_str()), ("commit", COMMIT)] {
        let value = llvm.get(key).and_then(toml::Value::as_str);
        if value != Some(expected) {
            return Err(format!(
                "llvm.toml [llvm].{key} must be {expected}, got {value:?}"
            ));
        }
    }
    if package != RELEASE {
        return Err(format!(
            "binding crate {package} does not match LLVM {RELEASE}"
        ));
    }
    let targets = llvm
        .get("targets")
        .and_then(toml::Value::as_array)
        .ok_or("llvm.toml is missing [llvm].targets")?;
    target_names(
        "llvm.toml",
        targets
            .iter()
            .map(|value| value.as_str().unwrap_or_default()),
    )
}

fn target_names<'a>(
    source: &str,
    names: impl Iterator<Item = &'a str>,
) -> Result<BTreeSet<String>, String> {
    let mut result = BTreeSet::new();
    for name in names {
        if !name.starts_with(|ch: char| ch.is_ascii_alphabetic())
            || !name
                .bytes()
                .all(|ch| ch.is_ascii_alphanumeric() || ch == b'_')
        {
            return Err(format!("invalid LLVM backend {name:?} in {source}"));
        }
        if !result.insert(name.to_owned()) {
            return Err(format!("duplicate LLVM backend {name} in {source}"));
        }
    }
    if result.is_empty() {
        return Err(format!("no LLVM backends in {source}"));
    }
    Ok(result)
}

/// LLVMInitializeAllTargets expands Targets.def at compile time. It must agree
/// with the linked configuration even for an explicitly supplied custom SDK.
pub fn check_targets(
    required: Option<&BTreeSet<String>>,
    header: &str,
    reported: &str,
) -> Result<(), String> {
    let definitions = header
        .lines()
        .filter_map(|line| line.trim().strip_prefix("LLVM_TARGET"))
        .map(|suffix| {
            suffix
                .trim_start()
                .strip_prefix('(')
                .and_then(|name| name.strip_suffix(')'))
                .unwrap_or_default()
                .trim()
        });
    let declared = target_names("Targets.def", definitions)?;
    let built = target_names("llvm-config --targets-built", reported.split_whitespace())?;
    for (source, expected) in [("Targets.def", Some(&declared)), ("llvm.toml", required)] {
        if let Some(expected) = expected
            && expected != &built
        {
            let missing: Vec<_> = expected.difference(&built).collect();
            let extra: Vec<_> = built.difference(expected).collect();
            return Err(format!(
                "llvm-config --targets-built disagrees with {source}: missing {missing:?}, extra {extra:?}"
            ));
        }
    }
    Ok(())
}

pub fn check_installation(
    version: &str,
    header: &str,
    stamp: Option<&str>,
    managed: bool,
) -> Result<(), String> {
    if version.trim() != RELEASE {
        return Err(format!(
            "expected LLVM {RELEASE}, llvm-config --version returned {version:?}"
        ));
    }
    if (managed || stamp.is_some())
        && header
            .lines()
            .any(|line| line.split_whitespace().eq(["#define", "LLVM_WITH_Z3", "1"]))
    {
        return Err("managed LLVM must use LLVM_ENABLE_Z3_SOLVER=OFF".into());
    }
    let mut parts = RELEASE.split('.');
    for (key, expected) in [
        ("LLVM_VERSION_MAJOR", parts.next().unwrap().to_owned()),
        ("LLVM_VERSION_MINOR", parts.next().unwrap().to_owned()),
        ("LLVM_VERSION_PATCH", parts.next().unwrap().to_owned()),
        ("LLVM_VERSION_STRING", format!("\"{RELEASE}\"")),
    ] {
        let mut values = header.lines().filter_map(|line| {
            let mut fields = line.split_whitespace();
            (fields.next() == Some("#define") && fields.next() == Some(key)).then(|| {
                match (fields.next(), fields.next()) {
                    (Some(value), None) => value,
                    _ => "",
                }
            })
        });
        if values.next() != Some(expected.as_str()) || values.next().is_some() {
            return Err(format!(
                "expected exactly one {key} {expected} in llvm/Config/llvm-config.h"
            ));
        }
    }
    match stamp {
        Some(text) if text.strip_suffix('\n') != Some(COMMIT) => Err(format!(
            "verum-llvm.commit must contain {COMMIT} and a single LF"
        )),
        None if managed => Err("workspace LLVM installation is missing verum-llvm.commit".into()),
        _ => Ok(()),
    }
}

pub fn selected_prefix(local: &Path, prefix: Option<PathBuf>) -> Result<PathBuf, String> {
    match prefix {
        Some(path) if !path.is_absolute() => Err(format!(
            "VERUM_LLVM_DIR must be an absolute installation prefix, got {path:?}"
        )),
        Some(path) => Ok(path),
        None => Ok(local.to_owned()),
    }
}

pub fn config(executable: &Path, args: &[&str]) -> String {
    let out = Command::new(executable)
        .args(args)
        .output()
        .unwrap_or_else(|err| panic!("cannot run {} {args:?}: {err}", executable.display()));
    assert!(
        out.status.success(),
        "{} {args:?} failed ({}): {}",
        executable.display(),
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .expect("llvm-config emitted non-UTF-8 output")
        .trim()
        .to_owned()
}

pub fn require(path: &Path) {
    assert!(
        path.is_file(),
        "missing LLVM {RELEASE} component {}. Install the complete static SDK or set VERUM_LLVM_DIR",
        path.display()
    );
    println!("cargo:rerun-if-changed={}", path.display());
}

pub fn archive_name(filename: &str) -> Option<&str> {
    let stem = filename
        .strip_prefix("lib")
        .and_then(|n| n.strip_suffix(".a"))
        .or_else(|| filename.strip_suffix(".lib"))?;
    (!stem.is_empty() && !stem.contains(['/', '\\'])).then_some(stem)
}

pub fn archive(lib_dir: &Path, name: &str) -> PathBuf {
    if cfg!(target_env = "msvc") {
        lib_dir.join(format!("{name}.lib"))
    } else {
        lib_dir.join(format!("lib{name}.a"))
    }
}

fn config_path(prefix: &Path) -> PathBuf {
    prefix
        .join("bin")
        .join(format!("llvm-config{}", env::consts::EXE_SUFFIX))
}

pub fn build_root(source: &Path, requested: Option<PathBuf>) -> Result<PathBuf, String> {
    match requested {
        Some(path) if path.as_os_str().is_empty() => Ok(source.to_owned()),
        Some(path) if !path.is_absolute() || path.parent().is_none() => Err(format!(
            "VERUM_LLVM_BUILD_ROOT must be an absolute build directory, got {path:?}"
        )),
        Some(path) => Ok(path),
        None => Ok(source.to_owned()),
    }
}

fn build_missing(source: &Path, build: &Path, local: &Path) {
    // Cargo may run the four build scripts concurrently. Acquire a process
    // lock outside the installation and check again after any other builder.
    fs::create_dir_all(build).expect("cannot create LLVM build root");
    let guard = fs::File::options()
        .create(true)
        .write(true)
        .read(true)
        .truncate(false)
        .open(build.join(".verum-llvm.lock"))
        .expect("cannot create LLVM build lock");
    guard.lock().expect("cannot lock LLVM installation");
    if config_path(local).is_file() {
        return;
    }
    let script = source.join("build.sh");
    require(&script);
    println!("cargo:warning=Building missing LLVM {RELEASE} SDK via llvm/build.sh");
    let status = Command::new("bash")
        .arg(&script)
        .current_dir(source)
        .status()
        .unwrap_or_else(|err| {
            panic!(
                "cannot execute {}: {err}. Set VERUM_LLVM_DIR to an existing SDK",
                script.display()
            )
        });
    assert!(
        status.success(),
        "{} failed with {status}",
        script.display()
    );
}

/// Resolve once and validate all host inputs before generating bindings.
/// An explicit override is authoritative even when it is broken.
pub fn resolve(headers: &[&str], libs: &[&str]) -> (PathBuf, PathBuf) {
    // Restore other crates from a shared CI cache, but reselect the SDK when its recipe changes.
    println!("cargo:rerun-if-env-changed=VERUM_LLVM_RECIPE");
    println!("cargo:rerun-if-env-changed=VERUM_LLVM_DIR");
    println!("cargo:rerun-if-env-changed=VERUM_LLVM_BUILD_ROOT");
    println!("cargo:rerun-if-changed=../host_llvm.rs");
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let root = manifest.ancestors().nth(3).unwrap().join("llvm");
    let pin = root.join("llvm.toml");
    require(&pin);
    let pinned_targets = check_pin(
        &fs::read_to_string(&pin).expect("cannot read llvm.toml"),
        &env::var("CARGO_PKG_VERSION").unwrap(),
    )
    .unwrap_or_else(|err| panic!("{err}"));
    let prefix = env::var_os("VERUM_LLVM_DIR").map(PathBuf::from);
    let explicit = prefix.is_some();
    let requested = env::var_os("VERUM_LLVM_BUILD_ROOT").map(PathBuf::from);
    let build = match build_root(&root, requested) {
        Ok(path) => path,
        Err(_) if explicit => root.clone(),
        Err(err) => panic!("{err}"),
    };
    let local = build.join("install");
    let dir = selected_prefix(&local, prefix).unwrap_or_else(|err| panic!("{err}"));
    let executable = config_path(&dir);
    let stamp_path = dir.join("verum-llvm.commit");
    // During installation llvm-config can appear before the final stamp.
    // Wait for the other Cargo builder even in that intermediate state.
    if !explicit && (!executable.is_file() || !stamp_path.is_file()) {
        build_missing(&root, &build, &local);
    }
    require(&executable);
    let version = config(&executable, &["--version"]);
    let header = dir.join("include/llvm/Config/llvm-config.h");
    require(&header);
    let managed = !explicit || {
        let actual = dir.canonicalize().expect("cannot resolve VERUM_LLVM_DIR");
        [root.join("install"), local]
            .iter()
            .any(|path| path.canonicalize().is_ok_and(|path| path == actual))
    };
    let stamp = match fs::read_to_string(&stamp_path) {
        Ok(text) => {
            require(&stamp_path);
            Some(text)
        }
        Err(err)
            if err.kind() == std::io::ErrorKind::NotFound
                && stamp_path
                    .symlink_metadata()
                    .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) =>
        {
            // An external installation may have no stamp. Do not track a
            // missing file as a Cargo input or every build would rerun.
            None
        }
        Err(err) => panic!("cannot read {}: {err}", stamp_path.display()),
    };
    check_installation(
        &version,
        &fs::read_to_string(header).unwrap(),
        stamp.as_deref(),
        managed,
    )
    .unwrap_or_else(|err| {
        panic!(
            "{}: {err}. Run llvm/build.sh or set VERUM_LLVM_DIR to LLVM {RELEASE}",
            dir.display()
        )
    });
    let include = dir.join("include");
    let definitions = include.join("llvm/Config/Targets.def");
    require(&definitions);
    check_targets(
        (managed || stamp.is_some()).then_some(&pinned_targets),
        &fs::read_to_string(&definitions).expect("cannot read llvm/Config/Targets.def"),
        &config(&executable, &["--targets-built"]),
    ).unwrap_or_else(|err| panic!(
        "{}: {err}. Rebuild the managed SDK in a fresh VERUM_LLVM_BUILD_ROOT or set VERUM_LLVM_DIR to a consistent LLVM {RELEASE} SDK",
        dir.display()
    ));
    let lib = dir.join("lib");
    for header in headers {
        require(&include.join(header));
    }
    for name in libs {
        require(&archive(&lib, name));
    }
    println!("cargo:include={}", include.display());
    println!("cargo:root={}", dir.display());
    println!("cargo:libdir={}", lib.display());
    (dir, executable)
}

/// llvm-config writes a list, sometimes with quotes, sometimes with
/// unquoted absolute archive paths. A Windows path separator is literal.
pub fn config_words(input: &str) -> Result<Vec<String>, String> {
    let mut parts = Vec::new();
    let mut word = String::new();
    let mut quote = None;
    let mut chars = input.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\0' | '\r' | '\n' => return Err("invalid line in llvm-config output".into()),
            '"' | '\'' if quote == Some(c) => quote = None,
            '"' | '\'' if quote.is_none() && (c == '"' || word.is_empty() || word == "-L") => {
                quote = Some(c)
            }
            '\\' if quote.is_none() && chars.peek() == Some(&' ') => {
                word.push(chars.next().unwrap());
            }
            c if quote.is_none() && c.is_whitespace() => {
                if !word.is_empty() {
                    parts.push(std::mem::take(&mut word));
                }
            }
            _ => word.push(c),
        }
    }
    if quote.is_some() {
        return Err("unterminated quote in llvm-config output".into());
    }
    if !word.is_empty() {
        parts.push(word);
    }
    // Native llvm-config can print a path such as C:\Program Files\foo.lib
    // without quoting. Only absolute paths can require reassembly.
    let mut result = Vec::new();
    let mut parts = parts.into_iter().peekable();
    while let Some(mut word) = parts.next() {
        let directory = word
            .strip_prefix("-L")
            .or_else(|| word.strip_prefix("-F"))
            .is_some_and(absolute_name)
            || (absolute_name(&word)
                && matches!(result.last().map(String::as_str), Some("-L" | "-F")));
        if directory {
            while let Some(piece) =
                parts.next_if(|p| !p.starts_with('-') && !absolute_name(p) && !library_filename(p))
            {
                word.push(' ');
                word.push_str(&piece);
            }
        } else if absolute_name(&word) {
            while !library_filename(&word) {
                let Some(piece) = parts.next_if(|p| !p.starts_with('-') && !absolute_name(p))
                else {
                    return Err(format!(
                        "incomplete library path in llvm-config output: {word}"
                    ));
                };
                word.push(' ');
                word.push_str(&piece);
            }
        }
        result.push(word);
    }
    Ok(result)
}

fn absolute_name(s: &str) -> bool {
    s.starts_with('/')
        || s.starts_with("\\\\")
        || (s.as_bytes().get(1) == Some(&b':') && matches!(s.as_bytes().get(2), Some(b'/' | b'\\')))
}

fn library_filename(s: &str) -> bool {
    [".a", ".lib", ".dylib", ".so", ".tbd"]
        .iter()
        .any(|ext| s.ends_with(ext))
        || s.rsplit_once(".so.").is_some_and(|(_, version)| {
            !version.is_empty() && version.bytes().all(|b| b.is_ascii_digit() || b == b'.')
        })
}

/// The CLI owns a vendored solver. Managed LLVM is built without another
/// solver. A developer-supplied LLVM may need its own dependency while
/// linking isolated host tools such as TableGen. Never search a global
/// installation for an unversioned Z3 from a relocated llvm-config.
pub fn check_z3_header(header: &str) -> Result<(), String> {
    let mut values = header.lines().filter_map(|line| {
        let mut fields = line.split_whitespace();
        (fields.next() == Some("#define") && fields.next() == Some("Z3_FULL_VERSION"))
            .then(|| fields.collect::<Vec<_>>())
    });
    if values.next() != Some(vec!["\"5.5.0.0\""]) || values.next().is_some() {
        return Err("external LLVM SDK requires Z3_FULL_VERSION 5.5.0.0".to_owned());
    }
    Ok(())
}

pub fn is_z3(name: &str) -> bool {
    let file = name.rsplit(['/', '\\']).next().unwrap();
    let file = file.trim_start_matches(':').to_ascii_lowercase();
    let name = file.strip_prefix("lib").unwrap_or(&file);
    matches!(name, "z3" | "z3-static" | "z3-static.lib") || name.starts_with("z3.")
}

/// Upstream reserves libz3.lib for the DLL import library on MSVC.
pub fn z3_archive_stem(msvc: bool) -> &'static str {
    if msvc { "libz3-static" } else { "z3" }
}

fn link_sdk_z3(dir: &Path, allow_shared: bool) {
    let header = dir.join("include/z3_version.h");
    require(&header);
    check_z3_header(&fs::read_to_string(&header).unwrap())
        .unwrap_or_else(|error| panic!("{}: {error}", header.display()));
    let lib = dir.join("lib");
    let stem = z3_archive_stem(cfg!(target_env = "msvc"));
    let archive = archive(&lib, stem);
    if !allow_shared || archive.is_file() {
        require(&archive);
        println!("cargo:rustc-link-lib=static={stem}");
    } else if cfg!(target_vendor = "apple") {
        require(&lib.join("libz3.5.5.0.0.dylib"));
        println!("cargo:rustc-link-lib=dylib=z3.5.5.0.0");
    } else if cfg!(target_os = "windows") {
        panic!(
            "external LLVM SDK requires {}, or configure LLVM_ENABLE_Z3_SOLVER=OFF",
            archive.display()
        );
    } else {
        require(&lib.join("libz3.so.5.5.0.0"));
        println!("cargo:rustc-link-lib=dylib:+verbatim=libz3.so.5.5.0.0");
    }
}

#[derive(Debug, PartialEq)]
pub enum LinkInput {
    Search(String),
    FrameworkSearch(String),
    Framework(String),
    Library(String),
}

pub fn system_inputs(input: &str) -> Result<Vec<LinkInput>, String> {
    let mut result = Vec::new();
    let mut flags = config_words(input)?.into_iter();
    while let Some(flag) = flags.next() {
        let next = |flags: &mut std::vec::IntoIter<String>| {
            flags
                .next()
                .filter(|s| !s.starts_with('-'))
                .ok_or_else(|| format!("missing {flag} argument"))
        };
        result.push(match flag.as_str() {
            "-framework" => LinkInput::Framework(next(&mut flags)?),
            "-L" => LinkInput::Search(next(&mut flags)?),
            "-F" => LinkInput::FrameworkSearch(next(&mut flags)?),
            "-l" => LinkInput::Library(next(&mut flags)?),
            "-pthread" => LinkInput::Library("pthread".into()),
            _ if flag.starts_with("-L") => LinkInput::Search(flag[2..].to_owned()),
            _ if flag.starts_with("-F") => LinkInput::FrameworkSearch(flag[2..].to_owned()),
            _ if flag.starts_with("-l") => LinkInput::Library(flag[2..].to_owned()),
            _ if flag.starts_with('-') => {
                return Err(format!(
                    "unsupported llvm-config --system-libs option {flag}"
                ));
            }
            _ => LinkInput::Library(flag),
        });
    }
    Ok(result)
}

fn is_ffi(input: &str) -> bool {
    let file = input
        .rsplit(['/', '\\'])
        .next()
        .unwrap()
        .trim_start_matches(':');
    let name = file.strip_prefix("lib").unwrap_or(file);
    if matches!(
        name,
        "ffi" | "ffi.a" | "ffi.lib" | "ffi.so" | "ffi.dylib" | "ffi.tbd"
    ) {
        return true;
    }
    name.strip_prefix("ffi.so.")
        .or_else(|| name.strip_prefix("ffi.")?.strip_suffix(".dylib"))
        .is_some_and(|v| {
            v.split('.')
                .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        })
}

/// LLVM 23 exports FFI::ffi for LLVMInterpreter in CMake, but llvm-config
/// can omit it from --system-libs. Only repair the selected static closure.
pub fn sdk_system_inputs(
    lib_dir: &Path,
    archives: &[String],
    flags: &str,
) -> Result<Vec<LinkInput>, String> {
    let mut inputs = system_inputs(flags)?;
    let mut names = archives
        .iter()
        .filter_map(|s| archive_name(s.rsplit(['/', '\\']).next()?));
    if !names.clone().any(|s| s == "LLVMInterpreter")
        || names.any(is_ffi)
        || inputs
            .iter()
            .any(|input| matches!(input, LinkInput::Library(s) if is_ffi(s)))
    {
        return Ok(inputs);
    }
    let path = lib_dir.join("cmake/llvm/LLVMConfig.cmake");
    let cmake = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(inputs),
        Err(err) => return Err(format!("cannot read {}: {err}", path.display())),
    };
    require(&path);
    // Only accept a literal assignment from the installed LLVMConfig.cmake.
    if cmake.lines().any(|line| {
        let Some(args) = line
            .trim()
            .strip_prefix("set(")
            .and_then(|s| s.strip_suffix(')'))
        else {
            return false;
        };
        let mut fields = args.split_whitespace();
        fields.next() == Some("LLVM_ENABLE_FFI")
            && matches!(fields.next(), Some("TRUE" | "ON" | "1"))
            && fields.next().is_none()
    }) {
        inputs.push(LinkInput::Library("ffi".into()));
    }
    Ok(inputs)
}

pub fn link_llvm(dir: &Path, exe: &Path, components: &[&str]) {
    let lib_dir = dir.join("lib");
    let args = |flag| [&["--link-static", flag][..], components].concat();
    let names =
        config_words(&config(exe, &args("--libnames"))).expect("invalid llvm-config --libnames");
    assert!(
        !names.is_empty(),
        "llvm-config returned no static archives for {components:?}"
    );
    for filename in &names {
        let path = Path::new(filename);
        let file = path
            .file_name()
            .and_then(|n| n.to_str())
            .expect("missing archive name");
        if path != Path::new(file) {
            assert!(
                path.is_absolute()
                    && path.canonicalize().unwrap() == lib_dir.join(file).canonicalize().unwrap(),
                "archive {filename:?} is outside the selected LLVM SDK"
            );
        }
        let name = archive_name(file)
            .unwrap_or_else(|| panic!("expected static LLVM library, got {filename:?}"));
        if is_z3(name) {
            link_sdk_z3(dir, false);
            continue;
        }
        require(&lib_dir.join(file));
        println!("cargo:rustc-link-lib=static={name}");
    }
    let flags = config(exe, &args("--system-libs"));
    for entry in sdk_system_inputs(&lib_dir, &names, &flags).expect("invalid LLVM system libraries")
    {
        match entry {
            LinkInput::Framework(name) => println!("cargo:rustc-link-lib=framework={name}"),
            LinkInput::FrameworkSearch(path) => {
                println!("cargo:rustc-link-search=framework={path}")
            }
            LinkInput::Search(path) => println!("cargo:rustc-link-search=native={path}"),
            LinkInput::Library(name) if is_z3(&name) => link_sdk_z3(dir, true),
            // Relocatable SDKs can ship both forms of zstd. A plain -lzstd
            // then picks a dylib from the build machine. Prefer the SDK
            // archive where .a unambiguously identifies static code.
            LinkInput::Library(name)
                if name == "zstd"
                    && !cfg!(target_os = "windows")
                    && archive(&lib_dir, "zstd").is_file() =>
            {
                println!("cargo:rustc-link-lib=static=zstd");
            }
            LinkInput::Library(name) if Path::new(&name).is_absolute() => {
                let path = Path::new(&name);
                let file = path.file_name().unwrap().to_str().unwrap();
                println!(
                    "cargo:rustc-link-search=native={}",
                    path.parent().unwrap().display()
                );
                if let Some(name) = archive_name(file) {
                    let kind = if file.ends_with(".a") { "static=" } else { "" };
                    println!("cargo:rustc-link-lib={kind}{name}");
                } else if file.contains(".so.") {
                    println!("cargo:rustc-link-lib=dylib:+verbatim={file}");
                } else {
                    let stem = file.rsplit_once('.').expect("missing library extension").0;
                    println!(
                        "cargo:rustc-link-lib={}",
                        stem.strip_prefix("lib").unwrap_or(stem)
                    );
                }
            }
            LinkInput::Library(name) => println!(
                "cargo:rustc-link-lib={}",
                archive_name(&name).unwrap_or(&name)
            ),
        }
    }
    if !cfg!(target_env = "msvc") {
        let runtime = if cfg!(any(target_vendor = "apple", target_os = "freebsd")) {
            "c++"
        } else {
            "stdc++"
        };
        println!("cargo:rustc-link-lib={runtime}");
    }
}

/// Full static MLIR surface, including RegisterEverything and CAPI libraries.
/// MLIR-C.lib is a DLL import library, not a static archive.
pub fn link_mlir(lib: &Path) {
    let mut names = Vec::new();
    for item in fs::read_dir(lib).expect("cannot read MLIR library directory") {
        let file = item.expect("cannot read MLIR library entry").file_name();
        let Some(name) = file.to_str().and_then(archive_name) else {
            continue;
        };
        if name.starts_with("MLIR") && name != "MLIR-C" {
            names.push(name.to_owned());
        }
    }
    names.sort_unstable();
    for name in names {
        println!("cargo:rustc-link-lib=static={name}");
    }
}
