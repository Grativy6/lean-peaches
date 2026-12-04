use crate::{digest, wire};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    pub question: String,
    pub given: String,
    pub use_at: String,
    pub inputs: Vec<String>,
    pub scope: String,
    pub module: Option<String>,
    pub driver: Option<String>,
}

pub struct Source {
    pub root: PathBuf,
    pub subject: String,
    pins: BTreeMap<String, String>,
    pub entries: BTreeMap<String, Entry>,
}

impl Source {
    pub fn open(root: &Path) -> Result<Self, String> {
        let root = root
            .canonicalize()
            .map_err(|e| format!("{}: {e}", root.display()))?;
        let bytes = fs::read(root.join("SOURCE.sha256"))
            .map_err(|e| format!("Open the small-core source directory: {e}"))?;
        let mut pins = BTreeMap::new();
        for line in std::str::from_utf8(&bytes)
            .map_err(|e| e.to_string())?
            .lines()
        {
            let (hash, name) = line
                .split_once("  ")
                .ok_or("Malformed source manifest line.")?;
            if hash.len() != 64
                || !hash.bytes().all(|c| b"0123456789abcdef".contains(&c))
                || name.is_empty()
                || !Path::new(name)
                    .components()
                    .all(|c| matches!(c, Component::Normal(_)))
                || name.contains('\\')
                || pins
                    .insert(name.to_owned(), format!("sha256:{hash}"))
                    .is_some()
            {
                return Err("Invalid or repeated manifest entry.".into());
            }
        }
        let mut source = Self {
            root,
            subject: digest(&bytes),
            pins,
            entries: BTreeMap::new(),
        };
        source.entries = wire::parse(&source.checked("claims.json")?).map_err(|e| e.to_string())?;
        for (name, entry) in &source.entries {
            if name.is_empty()
                || entry.inputs.iter().any(String::is_empty)
                || entry
                    .inputs
                    .iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
                    != entry.inputs.len()
            {
                return Err(format!("Invalid declaration or repeated input in {name}."));
            }
        }
        Ok(source)
    }

    pub fn checked(&self, name: &str) -> Result<Vec<u8>, String> {
        let expected = self
            .pins
            .get(name)
            .ok_or_else(|| format!("Source manifest omits {name}."))?;
        let path = self
            .root
            .join(name)
            .canonicalize()
            .map_err(|e| format!("{name}: {e}"))?;
        if !path.starts_with(&self.root) {
            return Err(format!("Source outside selected package: {name}"));
        }
        let raw = fs::read(path).map_err(|e| format!("{name}: {e}"))?;
        if &digest(&raw) != expected {
            return Err(format!("Source differs from its digest: {name}"));
        }
        Ok(raw)
    }

    pub fn verify(&self) -> Result<(), String> {
        for required in [
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "CleanPeaches.lean",
            "CleanPeaches/Replay.lean",
        ] {
            if !self.pins.contains_key(required) {
                return Err(format!("Source manifest omits {required}."));
            }
        }
        for name in self.pins.keys() {
            self.checked(name)?;
        }
        Ok(())
    }
}
