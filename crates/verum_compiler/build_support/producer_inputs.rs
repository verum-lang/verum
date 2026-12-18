//! Portable declared inputs of a Cargo producer, without running Cargo inside
//! its build script. Local normal/build dependencies include all target
//! branches and all features reachable from the producer root; registry/git
//! edges come from the resolved lock.
//!
//! Local production files (sources, build scripts, resources, custom manifest
//! targets, and `package.metadata.verum.producer-inputs`) are hashed verbatim.
//! Top-level non-production crate trees (`tests/`, `benches/`, `examples/`,
//! `fuzz/`, `docs/`, `*.md`, VCS/editor trace files) are excluded and pinned
//! by a static soundness gate in `stdlib_cache_identity`. Cargo manifests and
//! `Cargo.lock` are hashed via canonical projections restricted to the visited
//! producer closure so unrelated workspace members and `[dev-dependencies]`
//! never force a stdlib re-bake.
use std::{
    fs, io,
    path::{Component, Path, PathBuf},
};
use toml::Value;
use verum_common::{List, OrderedMap, OrderedSet, Text};

#[derive(Default)]
pub(super) struct Inputs {
    pub files: OrderedSet<PathBuf>,
    pub directories: OrderedSet<PathBuf>,
    pub projected: OrderedMap<PathBuf, Vec<u8>>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct PackageId {
    name: Text,
    version: Text,
    source: Option<Text>,
}

#[derive(Clone)]
struct LocalPackage {
    manifest: PathBuf,
    value: Value,
    workspace: Value,
    workspace_manifest: PathBuf,
    workspace_root: PathBuf,
}

struct LockedPackage {
    checksum: Option<Text>,
    dependencies: List<Text>,
}

fn invalid(message: impl Into<Text>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into().to_string())
}

fn string<'a>(value: &'a Value, key: &str) -> io::Result<&'a str> {
    value
        .get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| invalid(format!("expected string `{key}` in Cargo input")))
}

/// Normalize declared paths lexically. A dependency outside the frozen checkout
/// has no portable source identity here and must not silently retain a cache hit.
fn relative(base: &Path, path: &str) -> io::Result<PathBuf> {
    if Path::new(path).is_absolute() {
        return Err(invalid(format!(
            "absolute producer input is not portable: {path}"
        )));
    }
    let mut normalized = base.to_owned();
    for component in Path::new(path).components() {
        match component {
            Component::Normal(part) => normalized.push(part),
            Component::CurDir => {}
            Component::ParentDir if normalized.pop() => {}
            _ => return Err(invalid(format!("producer input escapes checkout: {path}"))),
        }
    }
    Ok(normalized)
}

fn is_excluded_crate_root_dir(name: &std::ffi::OsStr) -> bool {
    matches!(
        name.to_str(),
        Some(
            "tests"
                | "benches"
                | "examples"
                | "fuzz"
                | "docs"
                | "target"
                | ".git"
                | ".github"
                | ".verum"
        )
    )
}

fn is_excluded_crate_root_file(name: &std::ffi::OsStr) -> bool {
    let Some(s) = name.to_str() else {
        return false;
    };
    matches!(s, ".z3-trace" | ".DS_Store")
        || s.rsplit_once('.')
            .is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("md"))
}

fn is_ephemeral_nested_entry(name: &std::ffi::OsStr) -> bool {
    matches!(name.to_str(), Some(".git" | ".z3-trace" | ".DS_Store"))
}

fn collect_string_array(value: Option<&Value>, label: &str) -> io::Result<List<Text>> {
    let Some(value) = value else {
        return Ok(List::new());
    };
    let arr = value
        .as_array()
        .ok_or_else(|| invalid(format!("{label} must be an array")))?;
    let mut out = List::with_capacity(arr.len());
    for item in arr {
        let s = item
            .as_str()
            .ok_or_else(|| invalid(format!("{label} entry must be a string")))?;
        out.push(Text::from(s));
    }
    Ok(out)
}

fn project_target_table(target: &Value) -> Value {
    let mut out = toml::map::Map::new();
    if let Some(table) = target.as_table() {
        for (cfg_key, cfg_val) in table {
            if let Some(cfg_tbl) = cfg_val.as_table() {
                let mut kept = toml::map::Map::new();
                for kind in ["dependencies", "build-dependencies"] {
                    if let Some(deps) = cfg_tbl.get(kind) {
                        kept.insert(kind.to_owned(), deps.clone());
                    }
                }
                if !kept.is_empty() {
                    out.insert(cfg_key.clone(), Value::Table(kept));
                }
            }
        }
    }
    Value::Table(out)
}

fn project_package_table(package: &Value) -> Value {
    let mut out = toml::map::Map::new();
    if let Some(table) = package.as_table() {
        for (key, value) in table {
            if matches!(
                key.as_str(),
                "description"
                    | "readme"
                    | "documentation"
                    | "homepage"
                    | "repository"
                    | "keywords"
                    | "categories"
                    | "badges"
            ) {
                continue;
            }
            if key == "metadata" {
                if let Some(verum) = value.get("verum") {
                    let mut meta = toml::map::Map::new();
                    meta.insert("verum".to_owned(), verum.clone());
                    out.insert(key.clone(), Value::Table(meta));
                }
                continue;
            }
            out.insert(key.clone(), value.clone());
        }
    }
    Value::Table(out)
}

fn project_workspace_table(workspace: &Value, used_deps: Option<&OrderedSet<Text>>) -> Value {
    let mut out = toml::map::Map::new();
    if let Some(table) = workspace.as_table() {
        for key in ["resolver", "package", "lints"] {
            if let Some(val) = table.get(key) {
                out.insert(key.to_owned(), val.clone());
            }
        }
        if let Some(deps) = table.get("dependencies").and_then(Value::as_table)
            && let Some(used) = used_deps
        {
            let mut kept = toml::map::Map::new();
            for alias in used {
                if let Some(val) = deps.get(alias.as_str()) {
                    kept.insert(alias.to_string(), val.clone());
                }
            }
            if !kept.is_empty() {
                out.insert("dependencies".to_owned(), Value::Table(kept));
            }
        }
    }
    Value::Table(out)
}

fn project_manifest(
    value: &Value,
    include_package: bool,
    used_workspace_deps: Option<&OrderedSet<Text>>,
) -> io::Result<Vec<u8>> {
    let mut root = toml::map::Map::new();
    if include_package {
        if let Some(pkg) = value.get("package") {
            root.insert("package".to_owned(), project_package_table(pkg));
        }
        for key in ["lib", "bin", "features", "dependencies", "build-dependencies", "lints"] {
            if let Some(val) = value.get(key) {
                root.insert(key.to_owned(), val.clone());
            }
        }
        if let Some(target) = value.get("target") {
            let projected = project_target_table(target);
            if !projected.as_table().is_none_or(|t| t.is_empty()) {
                root.insert("target".to_owned(), projected);
            }
        }
    }
    if let Some(ws) = value.get("workspace") {
        root.insert(
            "workspace".to_owned(),
            project_workspace_table(ws, used_workspace_deps),
        );
    }
    for key in ["profile", "patch", "replace"] {
        if let Some(val) = value.get(key) {
            root.insert(key.to_owned(), val.clone());
        }
    }
    toml::to_string(&Value::Table(root))
        .map(|s| s.into_bytes())
        .map_err(|error| invalid(format!("failed to serialize projected manifest: {error}")))
}

fn project_lock(
    lock_version: i64,
    visited: &OrderedSet<PackageId>,
    locked: &OrderedMap<PackageId, LockedPackage>,
) -> Vec<u8> {
    let mut out = String::new();
    out.push_str(&format!("version = {lock_version}\n"));
    for id in visited {
        out.push_str("[[package]]\n");
        out.push_str(&format!("name = {:?}\n", id.name.as_str()));
        out.push_str(&format!("version = {:?}\n", id.version.as_str()));
        if let Some(source) = &id.source {
            out.push_str(&format!("source = {:?}\n", source.as_str()));
        }
        if let Some(entry) = locked.get(id) {
            if let Some(checksum) = &entry.checksum {
                out.push_str(&format!("checksum = {:?}\n", checksum.as_str()));
            }
            if !entry.dependencies.is_empty() {
                let mut deps: Vec<&str> = entry.dependencies.iter().map(Text::as_str).collect();
                deps.sort_unstable();
                out.push_str("dependencies = [");
                for (i, dep) in deps.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&format!("{dep:?}"));
                }
                out.push_str("]\n");
            }
        }
    }
    out.into_bytes()
}

struct Graph<'a> {
    root: &'a Path,
    workspace: Value,
    lock_version: i64,
    locked: OrderedMap<PackageId, LockedPackage>,
    by_name: OrderedMap<Text, List<PackageId>>,
    manifests: OrderedMap<PackageId, LocalPackage>,
    manifest_docs: OrderedMap<PathBuf, Value>,
    workspace_manifests: OrderedSet<PathBuf>,
    used_workspace_deps: OrderedMap<PathBuf, OrderedSet<Text>>,
    active_features: OrderedMap<PackageId, OrderedSet<Text>>,
    enabled_optional: OrderedMap<PackageId, OrderedSet<Text>>,
    dep_features: OrderedMap<PackageId, OrderedMap<Text, OrderedSet<Text>>>,
    weak_dep_features: OrderedMap<PackageId, OrderedMap<Text, OrderedSet<Text>>>,
    processed_state: OrderedMap<PackageId, (usize, usize)>,
    scanned_local_trees: OrderedSet<PackageId>,
    pending: List<PackageId>,
    visited: OrderedSet<PackageId>,
    inputs: Inputs,
}

impl Graph<'_> {
    fn file_kind(&self, path: &Path) -> io::Result<fs::FileType> {
        // A manifest may be reached directly through a dependency rather than
        // its parent's directory walk. Check each component in that case too.
        let mut current = self.root.to_owned();
        let mut kind = None;
        for component in path.components() {
            let Component::Normal(part) = component else {
                return Err(invalid(format!(
                    "unnormalized producer input: {}",
                    path.display()
                )));
            };
            current.push(part);
            let next = fs::symlink_metadata(&current)?.file_type();
            if next.is_symlink() {
                return Err(invalid(format!(
                    "symlinked producer input: {}",
                    current.display()
                )));
            }
            kind = Some(next);
        }
        kind.ok_or_else(|| invalid("empty producer input path"))
    }

    fn parse_toml_file(&self, path: &Path) -> io::Result<Value> {
        if !self.file_kind(path)?.is_file() {
            return Err(invalid(format!(
                "expected Cargo input file: {}",
                path.display()
            )));
        }
        toml::from_str(&fs::read_to_string(self.root.join(path))?)
            .map_err(|error| invalid(format!("invalid {}: {error}", path.display())))
    }

    fn document(&mut self, path: &Path) -> io::Result<Value> {
        let value = self.parse_toml_file(path)?;
        self.inputs.files.insert(path.to_owned());
        Ok(value)
    }

    fn manifest_document(&mut self, path: &Path) -> io::Result<Value> {
        let key = path.to_owned();
        if let Some(existing) = self.manifest_docs.get(&key) {
            return Ok(existing.clone());
        }
        let value = self.parse_toml_file(path)?;
        self.manifest_docs.insert(key, value.clone());
        Ok(value)
    }

    fn input_tree(&mut self, path: &Path) -> io::Result<()> {
        let kind = self.file_kind(path)?;
        if kind.is_file() {
            self.inputs.files.insert(path.to_owned());
            return Ok(());
        }
        if !kind.is_dir() {
            return Err(invalid(format!(
                "unsupported producer input: {}",
                path.display()
            )));
        }
        let mut pending = List::from_iter([path.to_owned()]);
        while let Some(directory) = pending.pop() {
            if !self.inputs.directories.insert(directory.clone()) {
                continue;
            }
            for entry in fs::read_dir(self.root.join(&directory))? {
                let entry = entry?;
                let child = directory.join(entry.file_name());
                let kind = entry.file_type()?;
                if is_ephemeral_nested_entry(&entry.file_name()) || child == Path::new("target") {
                    continue;
                }
                if kind.is_dir() {
                    pending.push(child);
                } else if kind.is_file() {
                    self.inputs.files.insert(child);
                } else {
                    return Err(invalid(format!(
                        "unsupported producer input: {}",
                        child.display()
                    )));
                }
            }
        }
        Ok(())
    }

    /// Walk a local Cargo package directory, excluding top-level non-production
    /// trees (`tests/`, `benches/`, `examples/`, `fuzz/`, `docs/`, `*.md`,
    /// `.z3-trace`, `.DS_Store`, `.verum`, `.github`, `.git`, `target`), while
    /// preserving `src/`, `build.rs`, `build_support/`, sibling data/resource
    /// directories, and any custom manifest target paths.
    fn package_tree(&mut self, directory: &Path, manifest: &Value) -> io::Result<()> {
        let kind = self.file_kind(directory)?;
        if !kind.is_dir() {
            return Err(invalid(format!(
                "expected local package directory: {}",
                directory.display()
            )));
        }
        if self.inputs.directories.insert(directory.to_owned()) {
            let manifest_path = directory.join("Cargo.toml");
            for entry in fs::read_dir(self.root.join(directory))? {
                let entry = entry?;
                let name = entry.file_name();
                let child = directory.join(&name);
                let kind = entry.file_type()?;
                if child == manifest_path {
                    // Manifests are hashed through canonical projection below.
                    continue;
                }
                if kind.is_dir() {
                    if is_excluded_crate_root_dir(&name) {
                        continue;
                    }
                    self.input_tree(&child)?;
                } else if kind.is_file() {
                    if is_excluded_crate_root_file(&name) {
                        continue;
                    }
                    self.inputs.files.insert(child);
                } else {
                    if is_excluded_crate_root_dir(&name) || is_excluded_crate_root_file(&name) {
                        continue;
                    }
                    return Err(invalid(format!(
                        "unsupported producer input: {}",
                        child.display()
                    )));
                }
            }
        }

        // Explicitly track any custom manifest target path even if it points
        // inside a top-level directory excluded by default.
        if let Some(build) = manifest
            .get("package")
            .and_then(|p| p.get("build"))
            .and_then(Value::as_str)
        {
            self.input_tree(&relative(directory, build)?)?;
        }
        if let Some(lib_path) = manifest
            .get("lib")
            .and_then(|l| l.get("path"))
            .and_then(Value::as_str)
        {
            self.input_tree(&relative(directory, lib_path)?)?;
        }
        if let Some(bins) = manifest.get("bin").and_then(Value::as_array) {
            for bin in bins {
                if let Some(bin_path) = bin.get("path").and_then(Value::as_str) {
                    self.input_tree(&relative(directory, bin_path)?)?;
                }
            }
        }
        Ok(())
    }

    fn lock_id(&self, reference: &str) -> io::Result<PackageId> {
        let mut parts = reference.split_whitespace();
        let name = parts
            .next()
            .ok_or_else(|| invalid("empty Cargo.lock edge"))?;
        let version = parts.next();
        let source = parts.next();
        if parts.next().is_some() {
            return Err(invalid(format!("invalid Cargo.lock edge: {reference}")));
        }
        let source = match source {
            None => None,
            Some(value) => Some(
                value
                    .strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .ok_or_else(|| invalid(format!("invalid lock source: {reference}")))?,
            ),
        };
        let candidates: List<_> = self
            .by_name
            .get(&Text::from(name))
            .into_iter()
            .flatten()
            .filter(|id| {
                version.is_none_or(|version| id.version == version)
                    && source.is_none_or(|source| id.source.as_deref() == Some(source))
            })
            .collect();
        match candidates.as_slice() {
            [id] => Ok((*id).clone()),
            _ => Err(invalid(format!(
                "unresolved or ambiguous Cargo.lock edge: {reference}"
            ))),
        }
    }

    fn workspace_for(
        &mut self,
        manifest: &Path,
        value: &Value,
    ) -> io::Result<(PathBuf, PathBuf, Value)> {
        let directory = manifest
            .parent()
            .ok_or_else(|| invalid("manifest has no directory"))?;
        if let Some(path) = value
            .get("package")
            .and_then(|package| package.get("workspace"))
        {
            let path = relative(
                directory,
                path.as_str()
                    .ok_or_else(|| invalid("invalid package workspace path"))?,
            )?;
            let ws_manifest = path.join("Cargo.toml");
            let workspace = self.manifest_document(&ws_manifest)?;
            if workspace.get("workspace").is_none() {
                return Err(invalid("declared workspace has no workspace table"));
            }
            self.workspace_manifests.insert(ws_manifest.clone());
            return Ok((path, ws_manifest, workspace));
        }
        let mut ancestor = Some(directory);
        while let Some(directory) = ancestor {
            let path = directory.join("Cargo.toml");
            let candidate = if path == manifest {
                Some(value.clone())
            } else if path == Path::new("Cargo.toml") {
                Some(self.workspace.clone())
            } else {
                match fs::symlink_metadata(self.root.join(&path)) {
                    Ok(_) => Some(self.manifest_document(&path)?),
                    Err(error) if error.kind() == io::ErrorKind::NotFound => None,
                    Err(error) => return Err(error),
                }
            };
            if let Some(workspace) = candidate
                && workspace.get("workspace").is_some()
            {
                self.workspace_manifests.insert(path.clone());
                return Ok((directory.to_owned(), path, workspace));
            }
            ancestor = directory.parent();
        }
        Err(invalid(format!(
            "no declared workspace for {}",
            manifest.display()
        )))
    }

    fn local_identity(value: &Value, workspace: &Value) -> io::Result<PackageId> {
        let package = value
            .get("package")
            .ok_or_else(|| invalid("local manifest has no package"))?;
        let name = Text::from(string(package, "name")?);
        let version = match package.get("version") {
            Some(Value::String(version)) => Text::from(version.as_str()),
            Some(value) if value.get("workspace").and_then(Value::as_bool) == Some(true) => {
                workspace
                    .get("workspace")
                    .and_then(|value| value.get("package"))
                    .and_then(|value| value.get("version"))
                    .and_then(Value::as_str)
                    .ok_or_else(|| invalid("missing inherited workspace package version"))?
                    .into()
            }
            _ => return Err(invalid("missing local package version")),
        };
        Ok(PackageId {
            name,
            version,
            source: None,
        })
    }

    fn activate_features(
        &mut self,
        id: &PackageId,
        features: impl IntoIterator<Item = Text>,
    ) {
        let set = self.active_features.entry(id.clone()).or_default();
        let before = set.len();
        for feat in features {
            set.insert(feat);
        }
        if set.len() != before {
            self.pending.push(id.clone());
        }
    }

    fn register_local(
        &mut self,
        manifest: PathBuf,
        expected: Option<&PackageId>,
    ) -> io::Result<PackageId> {
        let value = self.manifest_document(&manifest)?;
        let (workspace_root, workspace_manifest, workspace) =
            self.workspace_for(&manifest, &value)?;
        let id = Self::local_identity(&value, &workspace)?;
        if !self.locked.contains_key(&id) || expected.is_some_and(|expected| expected != &id) {
            return Err(invalid(format!(
                "{} does not match its locked package: {id:?}",
                manifest.display()
            )));
        }
        if let Some(previous) = self.manifests.get(&id) {
            if previous.manifest != manifest {
                return Err(invalid(format!("multiple local sources for {id:?}")));
            }
        } else {
            self.manifests.insert(
                id.clone(),
                LocalPackage {
                    manifest,
                    value,
                    workspace,
                    workspace_manifest,
                    workspace_root,
                },
            );
            self.pending.push(id.clone());
        }
        Ok(id)
    }

    fn register_patch(&mut self, id: &PackageId) -> io::Result<()> {
        let mut paths = OrderedSet::new();
        for section in ["patch", "replace"] {
            let Some(table) = self.workspace.get(section) else {
                continue;
            };
            let table = table
                .as_table()
                .ok_or_else(|| invalid(format!("invalid [{section}] table")))?;
            for (key, value) in table {
                let entries: List<_> = if section == "patch" {
                    value
                        .as_table()
                        .ok_or_else(|| invalid("invalid patch source table"))?
                        .iter()
                        .collect()
                } else {
                    List::from_iter([(key, value)])
                };
                for (alias, dependency) in entries {
                    let name = dependency
                        .get("package")
                        .and_then(Value::as_str)
                        .unwrap_or_else(|| alias.split(':').next().unwrap_or(alias));
                    if name == id.name
                        && let Some(path) = dependency.get("path").and_then(Value::as_str)
                    {
                        paths.insert(relative(Path::new(""), path)?.join("Cargo.toml"));
                    }
                }
            }
        }
        let mut matching = List::new();
        for path in paths {
            let value = self.manifest_document(&path)?;
            let (_, _, workspace) = self.workspace_for(&path, &value)?;
            if &Self::local_identity(&value, &workspace)? == id {
                matching.push(path);
            }
        }
        match matching.as_slice() {
            [path] => {
                self.register_local(path.clone(), Some(id))?;
                // External crates depend on patched packages without explicit
                // local feature edges here; conservatively enable `default`
                // if present so patched crates never under-approximate.
                if self
                    .manifests
                    .get(id)
                    .and_then(|pkg| pkg.value.get("features"))
                    .and_then(|f| f.get("default"))
                    .is_some()
                {
                    self.activate_features(id, [Text::from("default")]);
                }
                Ok(())
            }
            _ => Err(invalid(format!(
                "locked local package lacks one declared path source: {id:?}"
            ))),
        }
    }

    fn expand_local_features(&mut self, id: &PackageId, value: &Value) -> io::Result<()> {
        let mut optional_aliases = OrderedSet::<Text>::new();
        let mut scopes = List::from_iter([value]);
        if let Some(targets) = value.get("target") {
            scopes.extend(
                targets
                    .as_table()
                    .ok_or_else(|| invalid("invalid target table"))?
                    .values(),
            );
        }
        for scope in scopes {
            for kind in ["dependencies", "build-dependencies"] {
                let Some(dependencies) = scope.get(kind) else {
                    continue;
                };
                for (alias, declared) in dependencies
                    .as_table()
                    .ok_or_else(|| invalid("invalid dependency table"))?
                {
                    if declared.get("optional").and_then(Value::as_bool) == Some(true) {
                        optional_aliases.insert(Text::from(alias.as_str()));
                    }
                }
            }
        }

        let features_table = value.get("features").and_then(Value::as_table);
        let mut active = self.active_features.remove(id).unwrap_or_default();
        let mut enabled_opt = self.enabled_optional.remove(id).unwrap_or_default();
        let mut dep_feats = self.dep_features.remove(id).unwrap_or_default();
        let mut weak_dep_feats = self.weak_dep_features.remove(id).unwrap_or_default();

        let mut work: List<Text> = active.iter().cloned().collect();
        let mut expanded = OrderedSet::<Text>::new();
        while let Some(feat) = work.pop() {
            if !expanded.insert(feat.clone()) {
                continue;
            }
            if optional_aliases.contains(&feat) {
                enabled_opt.insert(feat.clone());
            }
            let Some(entries) = features_table.and_then(|t| t.get(feat.as_str())) else {
                continue;
            };
            for spec in collect_string_array(Some(entries), "feature definition")? {
                let s = spec.as_str();
                if let Some(dep_alias) = s.strip_prefix("dep:") {
                    enabled_opt.insert(Text::from(dep_alias));
                } else if let Some((dep_alias, subfeat)) = s.split_once("?/") {
                    weak_dep_feats
                        .entry(Text::from(dep_alias))
                        .or_default()
                        .insert(Text::from(subfeat));
                } else if let Some((dep_alias, subfeat)) = s.split_once('/') {
                    if optional_aliases.contains(&Text::from(dep_alias)) {
                        enabled_opt.insert(Text::from(dep_alias));
                    }
                    dep_feats
                        .entry(Text::from(dep_alias))
                        .or_default()
                        .insert(Text::from(subfeat));
                } else {
                    let next = Text::from(s);
                    if optional_aliases.contains(&next) {
                        enabled_opt.insert(next.clone());
                    }
                    if active.insert(next.clone()) {
                        work.push(next);
                    }
                }
            }
        }

        self.active_features.insert(id.clone(), active);
        self.enabled_optional.insert(id.clone(), enabled_opt);
        self.dep_features.insert(id.clone(), dep_feats);
        self.weak_dep_features.insert(id.clone(), weak_dep_feats);
        Ok(())
    }

    fn local_dependencies(&mut self, id: &PackageId, package: &LocalPackage) -> io::Result<()> {
        let value = &package.value;
        let directory = package
            .manifest
            .parent()
            .ok_or_else(|| invalid("manifest has no directory"))?;
        if self.scanned_local_trees.insert(id.clone()) {
            self.package_tree(directory, value)?;
            if let Some(resources) = value
                .get("package")
                .and_then(|p| p.get("metadata"))
                .and_then(|m| m.get("verum"))
                .and_then(|v| v.get("producer-inputs"))
            {
                for resource in resources
                    .as_array()
                    .ok_or_else(|| invalid("producer-inputs must be an array"))?
                {
                    let resource = resource
                        .as_str()
                        .ok_or_else(|| invalid("producer input path must be a string"))?;
                    self.input_tree(&relative(directory, resource)?)?;
                }
            }
        }

        self.expand_local_features(id, value)?;
        let enabled_opt = self.enabled_optional.get(id).cloned().unwrap_or_default();
        let dep_feats = self.dep_features.get(id).cloned().unwrap_or_default();
        let weak_dep_feats = self.weak_dep_features.get(id).cloned().unwrap_or_default();

        let mut scopes = List::from_iter([value]);
        if let Some(targets) = value.get("target") {
            scopes.extend(
                targets
                    .as_table()
                    .ok_or_else(|| invalid("invalid target table"))?
                    .values(),
            );
        }
        let locked = self
            .locked
            .get(id)
            .expect("registered package")
            .dependencies
            .iter()
            .map(|edge| self.lock_id(edge))
            .collect::<io::Result<List<_>>>()?;
        for scope in scopes {
            for kind in ["dependencies", "build-dependencies"] {
                let Some(dependencies) = scope.get(kind) else {
                    continue;
                };
                for (alias, declared) in dependencies
                    .as_table()
                    .ok_or_else(|| invalid("invalid dependency table"))?
                {
                    let is_optional =
                        declared.get("optional").and_then(Value::as_bool) == Some(true);
                    if is_optional && !enabled_opt.contains(&Text::from(alias.as_str())) {
                        continue;
                    }
                    let inherited =
                        declared.get("workspace").and_then(Value::as_bool) == Some(true);
                    let dependency = if inherited {
                        self.used_workspace_deps
                            .entry(package.workspace_manifest.clone())
                            .or_default()
                            .insert(Text::from(alias.as_str()));
                        package
                            .workspace
                            .get("workspace")
                            .and_then(|v| v.get("dependencies"))
                            .and_then(|v| v.get(alias))
                            .ok_or_else(|| {
                                invalid(format!("unknown workspace dependency: {alias}"))
                            })?
                            .clone()
                    } else {
                        declared.clone()
                    };
                    if !dependency.is_str() && !dependency.is_table() {
                        return Err(invalid(format!("invalid dependency: {alias}")));
                    }
                    let name = dependency
                        .get("package")
                        .and_then(Value::as_str)
                        .unwrap_or(alias);
                    let edges: List<_> = locked
                        .iter()
                        .filter(|edge| edge.name == name)
                        .cloned()
                        .collect();
                    if edges.is_empty() {
                        return Err(invalid(format!(
                            "dependency {name} of {} missing from Cargo.lock",
                            id.name
                        )));
                    }
                    if let Some(path) = dependency.get("path") {
                        let path = path
                            .as_str()
                            .ok_or_else(|| invalid("dependency path must be a string"))?;
                        let base = if inherited {
                            package.workspace_root.as_path()
                        } else {
                            directory
                        };
                        let local =
                            self.register_local(relative(base, path)?.join("Cargo.toml"), None)?;
                        if local.name != name || !edges.contains(&local) {
                            return Err(invalid(format!(
                                "path dependency {alias} does not match its lock edge"
                            )));
                        }
                        // Exact Cargo default-features inheritance rule:
                        // workspace `default-features = true` (or omitted) cannot
                        // be turned off by member `default-features = false`.
                        let ws_df = if inherited {
                            dependency
                                .get("default-features")
                                .and_then(Value::as_bool)
                                .unwrap_or(true)
                        } else {
                            true
                        };
                        let use_default = if inherited && ws_df {
                            true
                        } else {
                            declared
                                .get("default-features")
                                .and_then(Value::as_bool)
                                .unwrap_or(ws_df)
                        };
                        let mut target_feats = OrderedSet::<Text>::new();
                        if use_default
                            && self
                                .manifests
                                .get(&local)
                                .and_then(|pkg| pkg.value.get("features"))
                                .and_then(|f| f.get("default"))
                                .is_some()
                        {
                            target_feats.insert(Text::from("default"));
                        }
                        for feat in collect_string_array(
                            dependency.get("features"),
                            "workspace dependency features",
                        )? {
                            target_feats.insert(feat);
                        }
                        if inherited {
                            for feat in collect_string_array(
                                declared.get("features"),
                                "member dependency features",
                            )? {
                                target_feats.insert(feat);
                            }
                        }
                        let alias_key = Text::from(alias.as_str());
                        if let Some(extra) = dep_feats.get(&alias_key) {
                            for feat in extra {
                                target_feats.insert(feat.clone());
                            }
                        }
                        if let Some(extra) = weak_dep_feats.get(&alias_key) {
                            for feat in extra {
                                target_feats.insert(feat.clone());
                            }
                        }
                        self.activate_features(&local, target_feats);
                    } else {
                        self.pending.extend(edges);
                    }
                }
            }
        }
        Ok(())
    }
}

pub(super) fn collect(root: &Path, producer: &Path) -> io::Result<Inputs> {
    let mut graph = Graph {
        root,
        workspace: Value::Table(Default::default()),
        lock_version: 0,
        locked: OrderedMap::new(),
        by_name: OrderedMap::new(),
        manifests: OrderedMap::new(),
        manifest_docs: OrderedMap::new(),
        workspace_manifests: OrderedSet::new(),
        used_workspace_deps: OrderedMap::new(),
        active_features: OrderedMap::new(),
        enabled_optional: OrderedMap::new(),
        dep_features: OrderedMap::new(),
        weak_dep_features: OrderedMap::new(),
        processed_state: OrderedMap::new(),
        scanned_local_trees: OrderedSet::new(),
        pending: List::new(),
        visited: OrderedSet::new(),
        inputs: Inputs::default(),
    };
    graph.workspace = graph.manifest_document(Path::new("Cargo.toml"))?;
    graph.workspace_manifests.insert(PathBuf::from("Cargo.toml"));
    let lock = graph.parse_toml_file(Path::new("Cargo.lock"))?;
    let Some(lock_version) = lock.get("version").and_then(Value::as_integer) else {
        return Err(invalid("unsupported Cargo.lock format version"));
    };
    if !matches!(lock_version, 3 | 4) {
        return Err(invalid("unsupported Cargo.lock format version"));
    }
    graph.lock_version = lock_version;
    for package in lock
        .get("package")
        .and_then(Value::as_array)
        .ok_or_else(|| invalid("Cargo.lock has no package table"))?
    {
        let source = package
            .get("source")
            .map(|v| {
                v.as_str()
                    .map(Text::from)
                    .ok_or_else(|| invalid("invalid locked source"))
            })
            .transpose()?;
        let mut checksum_opt = None;
        if let Some(source) = &source {
            if source.starts_with("registry+") {
                let checksum = string(package, "checksum")?;
                if checksum.len() != 64 || !checksum.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return Err(invalid("invalid registry source checksum"));
                }
                checksum_opt = Some(Text::from(checksum));
            } else if !source.starts_with("git+")
                || !source
                    .as_str()
                    .rsplit_once('#')
                    .is_some_and(|(_, revision)| !revision.is_empty())
            {
                return Err(invalid(format!("unsupported locked source: {source}")));
            }
        }
        let id = PackageId {
            name: string(package, "name")?.into(),
            version: string(package, "version")?.into(),
            source,
        };
        let dependencies = match package.get("dependencies") {
            Some(value) => value
                .as_array()
                .ok_or_else(|| invalid("invalid locked dependencies"))?
                .iter()
                .map(|v| {
                    v.as_str()
                        .map(Text::from)
                        .ok_or_else(|| invalid("invalid locked dependency edge"))
                })
                .collect::<io::Result<List<_>>>()?,
            None => List::new(),
        };
        graph
            .by_name
            .entry(id.name.clone())
            .or_default()
            .push(id.clone());
        if graph
            .locked
            .insert(
                id.clone(),
                LockedPackage {
                    checksum: checksum_opt,
                    dependencies,
                },
            )
            .is_some()
        {
            return Err(invalid("duplicate Cargo.lock package identity"));
        }
    }
    graph.document(Path::new("rust-toolchain.toml"))?;
    graph.input_tree(Path::new(".cargo"))?;
    for filename in [".cargo/config", ".cargo/config.toml"] {
        if root.join(filename).exists() {
            let configuration = graph.document(Path::new(filename))?;
            // These can replace a locked source with arbitrary mutable files.
            // Use declared path dependencies/patches so the graph can own them.
            for key in ["paths", "patch", "source"] {
                if configuration.get(key).is_some() {
                    return Err(invalid(format!(
                        "{filename}: `{key}` source overrides need a declared portable path dependency"
                    )));
                }
            }
        }
    }
    let root_id = graph.register_local(producer.to_owned(), None)?;
    if graph
        .manifests
        .get(&root_id)
        .and_then(|pkg| pkg.value.get("features"))
        .and_then(|f| f.get("default"))
        .is_some()
    {
        graph.activate_features(&root_id, [Text::from("default")]);
    }
    while let Some(id) = graph.pending.pop() {
        let is_new = graph.visited.insert(id.clone());
        if id.source.is_none() {
            if !graph.manifests.contains_key(&id) {
                graph.register_patch(&id)?;
            }
            let feature_count = graph.active_features.get(&id).map_or(0, OrderedSet::len);
            let opt_count = graph.enabled_optional.get(&id).map_or(0, OrderedSet::len);
            if !is_new && graph.processed_state.get(&id) == Some(&(feature_count, opt_count)) {
                continue;
            }
            let package = graph
                .manifests
                .get(&id)
                .expect("registered local package")
                .clone();
            graph.local_dependencies(&id, &package)?;
            let post_feat = graph.active_features.get(&id).map_or(0, OrderedSet::len);
            let post_opt = graph.enabled_optional.get(&id).map_or(0, OrderedSet::len);
            graph.processed_state.insert(id.clone(), (post_feat, post_opt));
        } else {
            if !is_new {
                continue;
            }
            for edge in &graph
                .locked
                .get(&id)
                .expect("resolved lock edge")
                .dependencies
            {
                graph.pending.push(graph.lock_id(edge)?);
            }
        }
    }

    // Build canonical projections for visited local manifests, workspaces, and Cargo.lock.
    let visited_local_manifests: OrderedSet<PathBuf> = graph
        .visited
        .iter()
        .filter_map(|id| graph.manifests.get(id).map(|pkg| pkg.manifest.clone()))
        .collect();
    let mut all_manifest_paths = visited_local_manifests.clone();
    for ws in &graph.workspace_manifests {
        all_manifest_paths.insert(ws.clone());
    }
    for path in all_manifest_paths {
        let value = graph
            .manifest_docs
            .get(&path)
            .expect("registered manifest document");
        let include_package = visited_local_manifests.contains(&path);
        let used_ws = graph.used_workspace_deps.get(&path);
        let bytes = project_manifest(value, include_package, used_ws)?;
        graph.inputs.files.remove(&path);
        graph.inputs.projected.insert(path, bytes);
    }
    let lock_path = PathBuf::from("Cargo.lock");
    graph.inputs.files.remove(&lock_path);
    graph.inputs.projected.insert(
        lock_path,
        project_lock(graph.lock_version, &graph.visited, &graph.locked),
    );

    Ok(graph.inputs)
}
