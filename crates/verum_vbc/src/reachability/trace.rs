//! Record the first retaining edge, not a claim that a body will execute.
//! Only allocated for an exact linkage name requested during native discovery.

use super::DiscoveryMode;
use crate::instruction::Instruction;
use crate::module::VbcModule;
use crate::types::StringId;
use verum_common::{List, Map, Maybe, Text};

#[derive(Clone, Copy)]
pub(super) struct Site {
    owner: u32,
    index: usize,
    method: Maybe<(StringId, u8, &'static str)>,
}

impl Site {
    pub(super) fn at(owner: u32, index: usize, body: &[Instruction]) -> Self {
        let method = match &body[index] {
            Instruction::CallM {
                method_id, args, ..
            } => {
                let prefix = match index.checked_sub(1).and_then(|i| body.get(i)) {
                    Some(Instruction::BindMethodReceiver { type_ref }) if type_ref.is_generic() => {
                        "open receiver"
                    }
                    Some(Instruction::BindProtocolReceiver {
                        receiver,
                        application,
                    }) if receiver.is_generic() || application.is_generic() => "open protocol",
                    Some(Instruction::SetCallWitness { type_args })
                        if type_args.iter().any(|ty| ty.is_generic()) =>
                    {
                        "open arguments"
                    }
                    Some(Instruction::BindMethodReceiver { .. }) => "receiver",
                    Some(Instruction::BindProtocolReceiver { .. }) => "protocol",
                    Some(Instruction::SetCallWitness { .. }) => "arguments",
                    Some(Instruction::LoadT { .. }) => "LoadT",
                    _ => "none",
                };
                Some((StringId(*method_id), args.count, prefix))
            }
            _ => None,
        };
        Self {
            owner,
            index,
            method,
        }
    }
}

pub(super) struct Trace {
    target: Text,
    parents: Map<u32, (Maybe<Site>, &'static str)>,
}

impl Trace {
    pub(super) fn requested(mode: DiscoveryMode) -> Maybe<Self> {
        if mode != DiscoveryMode::Native {
            return None;
        }
        let target = std::env::var("VERUM_TRACE_REACH_TO").ok()?;
        if target.is_empty() {
            return None;
        }
        Some(Self {
            target: target.into(),
            parents: Map::new(),
        })
    }

    pub(super) fn add(&mut self, id: u32, site: Maybe<Site>, edge: &'static str) {
        self.parents.insert(id, (site, edge));
    }

    pub(super) fn emit(&self, module: &VbcModule) {
        let name = |id: u32| {
            module
                .functions
                .get(id as usize)
                .filter(|f| f.id.0 == id)
                .or_else(|| module.functions.iter().find(|f| f.id.0 == id))
                .and_then(|f| module.get_string(f.name))
                .unwrap_or("?")
        };
        for f in &module.functions {
            if module.get_string(f.name) != Some(self.target.as_str()) {
                continue;
            }
            let mut id = f.id.0;
            if !self.parents.contains_key(&id) {
                eprintln!("[reach-to] #{id} {:?} not retained", name(id));
                continue;
            }
            let mut path = List::new();
            while let Some(&(site, edge)) = self.parents.get(&id) {
                path.push((id, site, edge));
                let Some(site) = site else { break };
                // The parent was discovered earlier. Bound even a corrupt trace.
                if path.len() >= self.parents.len() {
                    break;
                }
                id = site.owner;
            }
            for &(target, site, edge) in path.iter().rev() {
                if let Some(site) = site {
                    let mut description = format!(
                        "[reach-to] #{} {:?} pc={} {edge}",
                        site.owner,
                        name(site.owner),
                        site.index
                    );
                    if let Some((selector, arity, prefix)) = site.method {
                        description.push_str(&format!(
                            " {:?}/{arity} prefix={prefix}",
                            module.get_string(selector).unwrap_or("?")
                        ));
                    }
                    eprintln!("{description} -> #{target} {:?}", name(target));
                } else {
                    eprintln!("[reach-to] root {edge} #{target} {:?}", name(target));
                }
            }
        }
    }
}
