//! Throwaway inspection harness (T0701 zip-class third landing).
//!
//! Dumps the baked FunctionDescriptors for the adapter-layer methods
//! whose impl/method generic-name collisions drive the zip class
//! (`ZipIter.map`, `MappedIter.map`, `MappedIter.reduce`, …) straight
//! from a `.vbca` on disk — no bake, no CLI (see the
//! inspect-baked-vbca recipe).  Path comes from `VERUM_DUMP_VBCA`;
//! the filter is `VERUM_DUMP_FN` (substring match on the qualified
//! name).  Ignored by default so `--tests` runs stay quiet.
//!
//! cargo test -p verum_vbc --test zzz_dump_adapter_descriptors -- \
//!   --ignored --nocapture

#[test]
#[ignore = "manual inspection harness — needs VERUM_DUMP_VBCA"]
fn dump_adapter_descriptors() {
    let Ok(path) = std::env::var("VERUM_DUMP_VBCA") else {
        eprintln!("set VERUM_DUMP_VBCA=<path to .vbca>");
        return;
    };
    let filter = std::env::var("VERUM_DUMP_FN")
        .unwrap_or_else(|_| "ZipIter.map".to_string());
    let needles: Vec<&str> = filter.split(',').collect();

    let archive = verum_vbc::archive::read_archive_from_file(&path)
        .expect("read_archive_from_file");
    let dump_tables = std::env::var_os("VERUM_DUMP_TABLES").is_some();
    let mut shown = 0usize;
    for (index, entry) in archive.index.iter().enumerate() {
        let m = archive.load_module_by_index(index)
            .unwrap_or_else(|error| panic!("cannot decode module {}: {error}", entry.name));
        for fd in m.functions.iter() {
            let name = m.strings.get(fd.name)
                .unwrap_or_else(|| panic!("invalid name for function {} in {}", fd.id.0, entry.name));
            if !needles.iter().any(|n| name.contains(n)) {
                continue;
            }
            shown += 1;
            let tps: Vec<String> = fd
                .type_params
                .iter()
                .map(|tp| {
                    // Print carried fn-bounds too — their CONTENT was the
                    // blind spot that hid the b122 census poison (the
                    // descriptor looked byte-correct while type_bounds
                    // carried shifted slots).
                    let tbs: Vec<String> = tp
                        .type_bounds
                        .iter()
                        .map(|tb| format!("{:?}", tb))
                        .collect();
                    let tb_suffix = if tbs.is_empty() {
                        String::new()
                    } else {
                        format!(" bounds=[{}]", tbs.join("; "))
                    };
                    format!(
                        "{}#{}{}",
                        m.strings.get(tp.name).unwrap_or("<?>"),
                        tp.id.0,
                        tb_suffix
                    )
                })
                .collect();
            let params: Vec<String> = fd
                .params
                .iter()
                .map(|p| {
                    let pname = m.strings.get(p.name).unwrap_or("<?>");
                    let carried = if p.type_name == verum_vbc::StringId::EMPTY {
                        "<no-carry>".to_string()
                    } else {
                        m.strings
                            .get(p.type_name)
                            .unwrap_or("<?>")
                            .to_string()
                    };
                    format!("{}: {} [{:?}]", pname, carried, p.type_ref)
                })
                .collect();
            let ret_carry = fd
                .return_type_name
                .and_then(|sid| m.strings.get(sid))
                .unwrap_or("<none>");
            println!(
                "fn {} (fid={}) parent={:?}\n  type_params: [{}]\n  params:\n    {}\n  return: {:?}  carry='{}'\n  body_len={}",
                name,
                fd.id.0,
                fd.parent_type,
                tps.join(", "),
                params.join("\n    "),
                fd.return_type,
                ret_carry,
                fd.bytecode_length,
            );
        }

        // VERUM_DUMP_TABLES=1 also shows aliases in consumer modules
        // that reference a name without carrying its body.
        if dump_tables {
            let hit = |n: &str| needles.iter().any(|x| n.contains(x));
            for (fid, sid) in m.external_function_names.iter() {
                if let Some(n) = m.strings.get(*sid)
                    && hit(n)
                {
                    println!("external_function_names[{}] = '{}'  (module '{}')", fid.0, n, m.name);
                }
            }
            for (alias_sid, fid, canon_sid) in m.mount_aliases.iter() {
                let a = m.strings.get(*alias_sid).unwrap_or("<?>");
                let c = m.strings.get(*canon_sid).unwrap_or("<none>");
                if hit(a) || hit(c) {
                    println!("mount_aliases: '{}' -> fid {} (canonical '{}')  (module '{}')", a, fid.0, c, m.name);
                }
            }
        }
    }
    println!("== {} descriptors matched '{}'", shown, filter);
}
