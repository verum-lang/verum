//! Bare-metal objects and images. No driver, host startup, default libraries
//! or host stack size may enter this path, including via linker fallback.

use super::{InputFile, LinkConfig, LinkError, LinkOutput, LinkResult, LinkerFlavor, OutputFormat};
use std::{
    io::{BufRead, BufReader},
    path::Path,
};
use verum_common::{List, Text};
use verum_llvm::{
    memory_buffer::MemoryBuffer,
    object_file::{
        Object, ObjectFile, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind,
    },
    targets::{Target, TargetMachine, TargetTriple},
};
use verum_llvm_sys::lld::{Linker, has_embedded_lld};

fn invalid(triple: &str, reason: impl std::fmt::Display) -> LinkError {
    LinkError::InvalidConfig(format!("bare-metal target {triple}: {reason}"))
}

/// Compare the on-disk ELF identity with the selected LLVM backend. AVR
/// and MSP430 have 16-bit data pointers but use the ELF32 file format.
fn read_elf(triple: &str, path: &Path) -> LinkResult<ObjectFile> {
    if super::Platform::for_target(triple)? != super::Platform::Embedded {
        return Err(invalid(triple, "a bare-metal triple is required"));
    }
    let normalized = TargetMachine::normalize_triple(&TargetTriple::create(triple));
    let target = Target::from_triple(&normalized).map_err(|e| invalid(triple, e))?;
    let (class, endian, machine): (u8, u8, u16) = match target.get_name().to_bytes() {
        b"arm" | b"thumb" => (1, 1, 40),
        b"armeb" | b"thumbeb" => (1, 2, 40),
        b"aarch64" | b"arm64" => (2, 1, 183),
        b"aarch64_be" => (2, 2, 183),
        b"riscv32" => (1, 1, 243),
        b"riscv64" => (2, 1, 243),
        b"avr" => (1, 1, 83),
        b"msp430" => (1, 1, 105),
        b"x86" => (1, 1, 3),
        b"x86-64" => (2, 1, 62),
        b"hexagon" => (1, 1, 164),
        b"loongarch32" => (1, 1, 258),
        b"loongarch64" => (2, 1, 258),
        b"mips" => (1, 2, 8),
        b"mipsel" => (1, 1, 8),
        b"mips64" => (2, 2, 8),
        b"mips64el" => (2, 1, 8),
        b"ppc32" => (1, 2, 20),
        b"ppc32le" => (1, 1, 20),
        b"ppc64" => (2, 2, 21),
        b"ppc64le" => (2, 1, 21),
        b"sparc" => (1, 2, 2),
        b"sparcv9" => (2, 2, 43),
        b"bpfel" => (2, 1, 247),
        b"bpfeb" => (2, 2, 247),
        other => {
            return Err(invalid(
                triple,
                format!("no ELF identity for LLVM backend {other:?}"),
            ));
        }
    };
    if !path.is_file() {
        return Err(invalid(
            triple,
            format!("missing object {}", path.display()),
        ));
    }
    let error =
        |e: verum_llvm::support::LLVMString| invalid(triple, format!("{}: {e}", path.display()));
    let buffer = MemoryBuffer::create_from_file(path).map_err(error)?;
    let bytes = buffer.as_slice();
    let encoding = if endian == 1 {
        machine.to_le_bytes()
    } else {
        machine.to_be_bytes()
    };
    if !bytes.starts_with(&[0x7f, b'E', b'L', b'F', class, endian, 1])
        || bytes.get(18..20) != Some(encoding.as_slice())
    {
        return Err(invalid(
            triple,
            format!(
                "{}: expected ELF class {class}, encoding {endian}, machine {machine}",
                path.display()
            ),
        ));
    }
    buffer.create_object_file().map_err(error)
}

/// A compiler artifact must contain real machine instructions for its target.
pub fn validate_embedded_object(triple: &str, path: &Path) -> LinkResult<()> {
    let object = read_elf(triple, path)?;
    if !object.has_native_text().map_err(|e| invalid(triple, e))? {
        return Err(invalid(
            triple,
            format!("{} has no relocatable machine code", path.display()),
        ));
    }
    Ok(())
}

/// Preflight before lowering. A board startup object supplies the reset
/// sequence, stack and memory initialization and transfers to verum_main.
pub fn validate_board(
    triple: &str,
    script: Option<&Path>,
    startup: Option<&Path>,
    entry: Option<&str>,
) -> LinkResult<()> {
    board_symbols(triple, script, startup, entry).map(drop)
}

fn has_script_content(path: &Path) -> std::io::Result<bool> {
    if !path.is_file() {
        return Ok(false);
    }
    let mut script = BufReader::new(std::fs::File::open(path)?);
    loop {
        let bytes = script.fill_buf()?;
        if bytes.is_empty() {
            return Ok(false);
        }
        if bytes.iter().any(|b| !b.is_ascii_whitespace()) {
            return Ok(true);
        }
        let len = bytes.len();
        script.consume(len);
    }
}

fn board_symbols(
    triple: &str,
    script: Option<&Path>,
    startup: Option<&Path>,
    entry: Option<&str>,
) -> LinkResult<List<Text>> {
    let (Some(script), Some(startup)) = (script, startup) else {
        return Err(invalid(
            triple,
            "firmware requires [linker].linker_script and [linker].startup_object. Use --emit-obj for a relocatable object without a board",
        ));
    };
    if entry.is_some_and(|name| name.trim().is_empty()) {
        return Err(invalid(triple, "[linker].entry_point cannot be blank"));
    }
    if !has_script_content(script)
        .map_err(|e| invalid(triple, format!("{}: {e}", script.display())))?
    {
        return Err(invalid(
            triple,
            format!(
                "board linker script {} is missing or empty",
                script.display()
            ),
        ));
    }
    let object = read_elf(triple, startup)?;
    let file = object.native_metadata().map_err(|e| invalid(triple, e))?;
    if file.kind() != ObjectKind::Relocatable {
        return Err(invalid(
            triple,
            format!("startup_object {} must be relocatable", startup.display()),
        ));
    }
    let mut names = List::new();
    let mut calls_main = false;
    for symbol in file.symbols() {
        let Ok(name) = symbol.name() else { continue };
        if name == "verum_main" && symbol.is_undefined() {
            let target = RelocationTarget::Symbol(symbol.index());
            calls_main = file.sections().any(|section| {
                section.kind() == SectionKind::Text
                    && section.relocations().any(|(_, rel)| rel.target() == target)
            });
        } else if symbol.is_definition() && symbol.is_global() && !name.is_empty() {
            names.push(Text::from(name));
        }
    }
    if !calls_main || names.is_empty() {
        return Err(invalid(
            triple,
            format!(
                "startup_object {} must export a reset symbol and reference verum_main from executable code",
                startup.display()
            ),
        ));
    }
    if let Some(entry) = entry
        && !names.iter().any(|name| name.as_str() == entry)
    {
        return Err(invalid(
            triple,
            format!("startup_object does not define entry_point {entry:?}"),
        ));
    }
    Ok(names)
}

fn validate_image(triple: &str, path: &Path, startup: &[Text]) -> LinkResult<()> {
    let object = read_elf(triple, path)?;
    let file = object.native_metadata().map_err(|e| invalid(triple, e))?;
    let thumb = triple.starts_with("thumb");
    let entry = file.entry();
    let pc = if thumb { entry & !1 } else { entry };
    if file.kind() != ObjectKind::Executable
        || (thumb && entry & 1 == 0)
        || file
            .sections()
            .any(|s| matches!(s.name(), Ok(".interp" | ".dynamic")))
        || !file.sections().any(|s| {
            s.kind() == SectionKind::Text
                && pc >= s.address()
                && s.data()
                    .is_ok_and(|data| pc - s.address() < data.len() as u64)
        })
    {
        return Err(invalid(
            triple,
            "expected static firmware with an entry in file-backed executable code",
        ));
    }
    let mut reset = false;
    let mut main = false;
    for symbol in file.symbols().filter(|s| s.is_definition()) {
        let Ok(name) = symbol.name() else { continue };
        reset |= symbol.address() == entry && startup.iter().any(|s| s.as_str() == name);
        main |= name == "verum_main";
    }
    if !reset || !main {
        return Err(invalid(
            triple,
            "firmware must enter the board startup and retain verum_main. Check ENTRY(...) and the reset handler",
        ));
    }
    Ok(())
}

pub(super) fn link(config: &LinkConfig, triple: &str) -> LinkResult<LinkOutput> {
    if config.pie
        || config.lto.is_some()
        || config.strip
        || !config.rpaths.is_empty()
        || !config.extra_args.is_empty()
        || !config.library_paths.is_empty()
        || !config.exports.is_empty()
        || config.soname.is_some()
    {
        return Err(invalid(
            triple,
            "bare-metal linking accepts native objects, a board script and startup. Omit PIE, LTO, full symbol stripping, library paths, exports and driver flags or use --emit-obj",
        ));
    }
    let mut linker = Linker::new(LinkerFlavor::Elf).arg("--fatal-warnings");
    let startup_symbols = match config.output_format {
        OutputFormat::Executable => {
            let names = board_symbols(
                triple,
                config.linker_script.as_deref(),
                config.startup_object.as_deref(),
                config.entry_point.as_deref(),
            )?;
            if let Some(entry) = &config.entry_point {
                linker = linker.entry(entry);
            }
            if config.gc_sections {
                linker = linker.arg("--gc-sections");
            }
            let (Some(script), Some(startup)) = (&config.linker_script, &config.startup_object)
            else {
                return Err(invalid(triple, "missing board inputs"));
            };
            linker = linker
                .arg("-static")
                .linker_script(script.canonicalize()?)
                .add_object(startup.canonicalize()?);
            Some(names)
        }
        OutputFormat::Object => {
            if config.linker_script.is_some()
                || config.startup_object.is_some()
                || config.entry_point.is_some()
            {
                return Err(invalid(
                    triple,
                    "relocatable output cannot include board startup, entry point or linker script",
                ));
            }
            linker = linker.arg("-r");
            None
        }
        _ => return Err(invalid(triple, "expected firmware or relocatable output")),
    };
    if !has_embedded_lld(LinkerFlavor::Elf) {
        return Err(invalid(
            triple,
            "in-process ELF LLD is unavailable. Use --emit-obj to skip linking",
        ));
    }
    for input in &config.inputs {
        let InputFile::Object(path) = input else {
            return Err(invalid(
                triple,
                "only native objects are accepted as bare-metal link inputs",
            ));
        };
        validate_embedded_object(triple, path)?;
        linker = linker.add_object(path.canonicalize()?);
    }
    if config.strip_debug {
        linker = linker.strip_debug();
    }

    let parent = config
        .output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let staging = tempfile::tempdir_in(parent)?;
    let staged = staging.path().join("image.elf");
    let result = linker.output(&staged).link_in_process()?;
    if let Some(names) = startup_symbols {
        validate_image(triple, &staged, &names)?;
    } else {
        validate_embedded_object(triple, &staged)?;
    }
    std::fs::rename(&staged, &config.output)?;
    Ok(LinkOutput {
        output_path: config.output.clone(),
        stdout: result.stdout,
        stderr: result.stderr,
    })
}
