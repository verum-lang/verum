//! Bind a requested scope before dispatch. Reports may arrive in any order.
//! Matching inventories attest neither execution nor the truth of a VC.
use super::super::{body_expression, visit_functions};
use super::{Error, List, Plan, Planner, Result, Serialize, Text, admission, sha256};
use verum_common::{Map, Set};

pub enum Scope<'a> {
    WholeFile,
    Only(&'a [&'a str]),
}

/// Created only from the reviewing side's source and explicit scope.
/// Do not derive an expected list from a worker response.
#[derive(Debug)]
pub struct FilePlan {
    schema: &'static str,
    source_sha256: Text,
    whole_file: bool,
    declarations: List<Text>,
    plans: List<Plan>,
}

// All scopes share one wire representation. A single-declaration client
// still needs the complete ordered list of names and the whole-file hash.
#[derive(Serialize)]
struct View<'a> {
    schema: &'static str,
    source_sha256: &'a Text,
    whole_file: bool,
    declarations: &'a [Text],
    plans: &'a [Plan],
}

impl Serialize for FilePlan {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        self.view().serialize(serializer)
    }
}

/// Only FilePlan can issue this source-derived selection. A caller cannot
/// construct one from a freely editable Plan or a producer's report.
#[derive(Clone, Copy)]
pub struct Selection<'a> {
    file: &'a FilePlan,
    plan: &'a Plan,
}

impl<'a> Selection<'a> {
    pub fn plan(self) -> &'a Plan {
        self.plan
    }

    /// Byte-equivalent to preparing Scope::Only for this declaration.
    pub fn single(self) -> impl Serialize + 'a {
        View {
            whole_file: false,
            plans: std::slice::from_ref(self.plan),
            ..self.file.view()
        }
    }
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CoverageError {
    ChangedSource,
    Missing {
        declaration: Text,
        expected: usize,
        matched: usize,
    },
    Unexpected(Text),
    Duplicate(Text),
    ChangedPlan(Text),
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Coverage {
    /// False for any Only request, even if it happened to list every name.
    pub whole_file: bool,
    pub declared: usize,
    pub expected: usize,
    pub matched: usize,
}

impl FilePlan {
    pub fn prepare(source: &str, scope: Scope<'_>) -> Result<Self> {
        if source.len() > admission::MAX_BYTES {
            return Err(Error::Limit);
        }
        let mut wanted = Set::<Text>::new();
        let whole_file = match scope {
            Scope::WholeFile => true,
            Scope::Only(names) => {
                if names.is_empty() {
                    return Err(Error::Missing);
                }
                if names.len() > admission::MAX_NODES {
                    return Err(Error::Limit);
                }
                let mut left = admission::MAX_BYTES;
                for &name in names {
                    left = left.checked_sub(name.len()).ok_or(Error::Limit)?;
                    if !wanted.insert(name.into()) {
                        return Err(Error::Duplicate);
                    }
                }
                false
            }
        };
        let mut planner = Planner::new(source);
        let mut declarations = List::new();
        let mut plans = List::new();
        visit_functions(source, |f, params, result_type| {
            let name = f.name.as_str();
            declarations.push(Text::from(name));
            if whole_file || wanted.remove(&f.name.name) {
                plans.push(planner.build(f, params, body_expression(f)?, result_type)?);
            }
            Ok(())
        })?;
        if plans.is_empty() || !wanted.is_empty() {
            return Err(Error::Missing);
        }
        Ok(Self {
            schema: "verum-file-plan/2",
            source_sha256: planner.source_sha256,
            whole_file,
            declarations,
            plans,
        })
    }

    fn view(&self) -> View<'_> {
        View {
            schema: self.schema,
            source_sha256: &self.source_sha256,
            whole_file: self.whole_file,
            declarations: self.declarations.as_slice(),
            plans: self.plans(),
        }
    }

    /// Traverse the approved scope without reparsing each component.
    /// Check a separate producer report with check_inventory.
    pub fn selections(&self) -> impl ExactSizeIterator<Item = Selection<'_>> {
        self.plans().iter().map(|plan| Selection { file: self, plan })
    }

    pub fn plans(&self) -> &[Plan] {
        self.plans.as_slice()
    }

    /// A submitted name selects its expected record. Compare its complete
    /// content, including version, context, domain and every ordered component.
    pub fn check_inventory(
        &self,
        source: &str,
        reported: &[Plan],
    ) -> std::result::Result<Coverage, CoverageError> {
        if source.len() > admission::MAX_BYTES
            || sha256(source.as_bytes()) != self.source_sha256.as_str()
        {
            return Err(CoverageError::ChangedSource);
        }
        let mut by_name = Map::new();
        for plan in &self.plans {
            by_name.insert(plan.context.owner.declaration.as_str(), plan);
        }
        let mut seen = Set::new();
        for item in reported {
            let name = item.context.owner.declaration.as_str();
            let Some(&expected) = by_name.get(&name) else {
                return Err(CoverageError::Unexpected(name.into()));
            };
            if !seen.insert(name) {
                return Err(CoverageError::Duplicate(name.into()));
            }
            if item != expected {
                return Err(CoverageError::ChangedPlan(name.into()));
            }
        }
        for item in &self.plans {
            let name = item.context.owner.declaration.as_str();
            if !seen.contains(&name) {
                return Err(CoverageError::Missing {
                    declaration: name.into(),
                    expected: self.plans.len(),
                    matched: seen.len(),
                });
            }
        }
        Ok(Coverage {
            whole_file: self.whole_file,
            declared: self.declarations.len(),
            expected: self.plans.len(),
            matched: seen.len(),
        })
    }
}
