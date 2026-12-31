//! # horn-credit-replay APPROVAL.json APPROVAL_BLAKE3 < EVIDENCE.json
//!
//! The reviewer independently pins the executable and approval bytes. Hashes
//! use 64 lowercase hexadecimal digits, including the final LF if present.
//! One JSON object per input (each <= 1 MiB), one receipt on stdout. Exit
//! 0 indicates success of the selected command, 1 unknown, 2 CLI or output error.
//!
//! `--input-digest APPROVAL.json APPROVAL_BLAKE3` admits the reviewed input
//! alone. It never reads evidence or decides the goal. The only successful
//! outcome for this command is `input_digest`, with a null evidence digest.
//! Pin the approval and checker independently. The caller owns the choice
//! and completeness of the source manifest. The fixture uses SHA-256 of
//! ordered lines `<lowercase sha256>  <root-relative path>\n` sorted by path.
//! The Horn input digest uses the admitted typed request and ordered table
//! rows as encoded by clause_intent::Matched::input_digest. The outer
//! approval digest separately covers revision, profile and raw JSON bytes.
//!
//! ## Format
//! Approval has profile "verum-prefix-credit/1", checker (horn_credit),
//! ground_checker and model. Evidence independently supplies approval_blake3,
//! input_blake3 (Matched::input_digest), model and proof.
//!
//! The model includes source_manifest_sha256, revision, coverage ("closed"),
//! states [name,left,right], inputs [name,history,question,action], replies
//! [name,string or null], tables [left,right], plan and goal. All three
//! dictionaries are ordered arrays of tuples. Indices are zero-based.
//! Each table fixes owner, session, unit, initial state index and the complete
//! state-major matrix cells, flattened with input index changing fastest.
//! Each cell is null for absence or [reply index,natural cost,next state].
//! A null reply in the dictionary is an observed answer, distinct from absence.
//!
//! Plan has credit, flags [[name,bool],...], operations [[input index,
//! condition],...]. A condition is null or a postfix clause_intent::Token
//! sequence, e.g. [{"Flag":0}]. Operation slots follow horn_credit::Operation.
//! Goal has kind ("reach", "first_over", "within_plan"), one-based through,
//! end [left,right] and signed debt. Within-plan requires the entire plan.
//! Proof has initial [left,right] and ordered steps [before pair,after pair,
//! prior debt,input index,reply index,[left cost,right cost],new debt].
//! Debt starts once at zero. The checker verifies every transition and sum.
//!
//! A finite trace cannot certify extraction, freshness, arbitrary schedules
//! or an unbounded invariant. Open inventories and resource limits give unknown.
//! To export the test vectors select a new directory via VERUM_HORN_CREDIT_SAMPLE_DIR
//! and run the example test export_reviewed_prefix. No inputs are fetched.
#[path = "graph_replay/wire.rs"]
#[allow(dead_code)]
mod wire;
use serde::{
    Deserialize, Deserializer, Serialize,
    de::{IgnoredAny, SeqAccess, Visitor},
};
use serde_json::{Value, json};
use std::{
    env, fmt,
    fs::File,
    io::{self, Read, Write},
    marker::PhantomData,
    process::ExitCode,
};
use verum_proof::{
    admission::{MAX_BYTES, MAX_DEPTH, MAX_NODES},
    clause_intent::{self as intent, Request, Token},
    ground::{self, Value as V},
    horn_credit::{self as credit, Claim, Operation, Plan, Prepared},
    transition_table::{Answer, Cell, Input, Table, Transition},
};
use wire::Object;

const PROFILE: &str = "verum-prefix-credit/1";

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Reject {
    Io,
    Malformed,
    ApprovalMismatch,
    ProfileMismatch,
    CheckerMismatch,
    Incomplete,
    ResourceExhausted,
    Unsupported,
    InvalidScope,
    InputMismatch,
    ArithmeticRange,
    InvalidProof,
}
type Result<T> = std::result::Result<T, Reject>;

// Limits are checked before interpretation. Excess elements are drained so
// malformed trailing syntax cannot silently complete a shorter request.
struct Rows<T, const N: usize = MAX_NODES>(Vec<T>, bool);
impl<T, const N: usize> Rows<T, N> {
    fn get(&self) -> Result<&[T]> {
        if self.1 {
            Err(Reject::ResourceExhausted)
        } else {
            Ok(&self.0)
        }
    }
}
impl<'de, T: Deserialize<'de>, const N: usize> Deserialize<'de> for Rows<T, N> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Seq<T, const N: usize>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>, const N: usize> Visitor<'de> for Seq<T, N> {
            type Value = Rows<T, N>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("array")
            }
            fn visit_seq<A: SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut rows = Vec::new();
                while let Some(row) = seq.next_element()? {
                    if rows.len() == N {
                        while seq.next_element::<IgnoredAny>()?.is_some() {}
                        return Ok(Rows(rows, true));
                    }
                    rows.push(row);
                }
                Ok(Rows(rows, false))
            }
        }
        d.deserialize_seq(Seq::<T, N>(PhantomData))
    }
}

#[derive(Deserialize)]
#[serde(remote = "Token")]
enum Code {
    Var(u16),
    Flag(u16),
    State(u16),
    Input(u16),
    Int(i64),
    Nat(u64),
    Bool(bool),
    OfNat,
    Add,
    Sub,
    Eq,
    Ne,
    Lt,
    Le,
    Implies,
}
#[derive(Deserialize)]
struct Word(#[serde(with = "Code")] Token);
type Name = Box<str>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Machine {
    owner: Name,
    session: Name,
    unit: Name,
    initial: u16,
    cells: Rows<Option<(u16, u64, u16)>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    operations: Rows<(u16, Option<Rows<Word, MAX_DEPTH>>)>,
    flags: Rows<(Name, bool)>,
    credit: i64,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Goal {
    kind: Name,
    through: usize,
    end: [u16; 2],
    debt: i64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Model {
    source_manifest_sha256: Name,
    revision: Name,
    coverage: Name,
    states: Rows<(Name, Name, Name)>,
    inputs: Rows<(Name, Name, Name, Name)>,
    replies: Rows<(Name, Option<Name>)>,
    tables: [Object<Machine>; 2],
    plan: Object<Policy>,
    goal: Object<Goal>,
}

fn hash(value: &str) -> Result<[u8; 32]> {
    if value.len() != 64
        || !value
            .bytes()
            .all(|x| x.is_ascii_digit() || matches!(x, b'a'..=b'f'))
    {
        return Err(Reject::Malformed);
    }
    let mut data = [0; 32];
    for (i, v) in data.iter_mut().enumerate() {
        *v = u8::from_str_radix(&value[2 * i..2 * i + 2], 16).map_err(|_| Reject::Malformed)?;
    }
    Ok(data)
}

fn index<T: Copy>(rows: &[T], n: u16) -> Result<T> {
    rows.get(usize::from(n))
        .copied()
        .ok_or(Reject::InvalidScope)
}

impl Model {
    fn with_request<T>(&self, run: impl FnOnce(&Prepared, Request<'_>) -> Result<T>) -> Result<T> {
        if self.coverage.as_ref() != "closed" {
            return Err(Reject::Incomplete);
        }
        if self.revision.is_empty() {
            return Err(Reject::InvalidScope);
        }
        let source_manifest_sha256 = hash(&self.source_manifest_sha256)?;
        let states = self.states.get()?;
        let alphabet = self.inputs.get()?;
        if states.is_empty() || alphabet.is_empty() {
            return Err(Reject::InvalidScope);
        }
        let cells = states
            .len()
            .checked_mul(alphabet.len())
            .filter(|&n| n <= MAX_NODES)
            .ok_or(Reject::ResourceExhausted)?;
        for Object(t) in &self.tables {
            if t.cells.get()?.len() != cells {
                return Err(Reject::Incomplete);
            }
        }
        let policy = &self.plan.0;
        let goal = &self.goal.0;
        let ops = policy.operations.get()?;
        let claim = match goal.kind.as_ref() {
            "reach" => Claim::Reach(goal.through),
            "first_over" => Claim::FirstOver(goal.through),
            "within_plan" if goal.through == ops.len() => Claim::WithinPlan,
            "within_plan" => return Err(Reject::InvalidScope),
            _ => return Err(Reject::Unsupported),
        };
        let guards = ops
            .iter()
            .map(|(_, g)| {
                g.as_ref()
                    .map(|words| {
                        words
                            .get()
                            .map(|ws| ws.iter().map(|w| w.0).collect::<Box<[_]>>())
                    })
                    .transpose()
            })
            .collect::<Result<Box<[_]>>>()?;
        let operations: Box<[_]> = ops
            .iter()
            .zip(guards.iter())
            .map(|((input, _), g)| Operation {
                input: *input,
                condition: g.as_deref(),
            })
            .collect();
        let flags: Box<[_]> = policy
            .flags
            .get()?
            .iter()
            .map(|(k, v)| (k.as_ref(), *v))
            .collect();
        let [Object(l), Object(r)] = &self.tables;
        let reviewer = credit::prepare(Plan {
            operations: &operations,
            flags: &flags,
            credit: policy.credit,
            initial: [l.initial, r.initial],
            claim,
            end: goal.end,
            debt: goal.debt,
        })
        .map_err(explain)?;
        let domain: Box<[_]> = states
            .iter()
            .map(|(k, l, r)| (k.as_ref(), l.as_ref(), r.as_ref()))
            .collect();
        let left: Box<[_]> = domain.iter().map(|t| t.1).collect();
        let right: Box<[_]> = domain.iter().map(|t| t.2).collect();
        let inputs: Box<[_]> = alphabet
            .iter()
            .map(|(k, h, q, a)| {
                (
                    k.as_ref(),
                    Input {
                        history: h,
                        question: q,
                        action: a,
                    },
                )
            })
            .collect();
        let keys: Box<[_]> = inputs.iter().map(|x| x.1).collect();
        let replies: Box<[_]> = self
            .replies
            .get()?
            .iter()
            .map(|(k, v)| {
                (
                    k.as_ref(),
                    v.as_deref().map_or(Answer::Null, Answer::Symbol),
                )
            })
            .collect();
        let lrows = l.expand(&left, &keys, &replies)?;
        let rrows = r.expand(&right, &keys, &replies)?;
        let tables = [
            l.table(&left, &keys, &lrows)?,
            r.table(&right, &keys, &rrows)?,
        ];
        run(
            &reviewer,
            Request {
                source_manifest_sha256,
                program: reviewer.program(),
                tables,
                states: &domain,
                inputs: &inputs,
                replies: &replies,
            },
        )
    }
}

impl Machine {
    fn expand<'a>(
        &'a self,
        states: &[&'a str],
        inputs: &[Input<'a>],
        replies: &[(&str, Answer<'a>)],
    ) -> Result<Box<[Transition<'a>]>> {
        self.cells
            .get()?
            .iter()
            .enumerate()
            .map(|(i, cell)| {
                let cell = match *cell {
                    None => Cell::Absent,
                    Some((out, cost, next)) => Cell::Step {
                        answer: index(replies, out)?.1,
                        cost,
                        after: index(states, next)?,
                    },
                };
                Ok(Transition {
                    before: states[i / inputs.len()],
                    input: inputs[i % inputs.len()],
                    cell,
                    session: &self.session,
                })
            })
            .collect()
    }

    fn table<'a>(
        &'a self,
        states: &'a [&'a str],
        inputs: &'a [Input<'a>],
        rows: &'a [Transition<'a>],
    ) -> Result<Table<'a>> {
        Ok(Table {
            owner: &self.owner,
            initial: index(states, self.initial)?,
            session: &self.session,
            unit: &self.unit,
            states,
            inputs,
            rows,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    profile: Name,
    checker: Name,
    ground_checker: Name,
    model: Object<Model>,
}

type Move = ([u16; 2], [u16; 2], i64, u16, u16, [u64; 2], i64);
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    initial: [u16; 2],
    steps: Rows<Move>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    approval_blake3: Name,
    input_blake3: Name,
    model: Object<Model>,
    proof: Object<Witness>,
}

fn explain(failure: credit::Failure) -> Reject {
    match failure {
        credit::Failure::ResourceExhausted => Reject::ResourceExhausted,
        credit::Failure::DifferentProgram => Reject::InputMismatch,
        credit::Failure::Replay(e) => match e.reason {
            ground::Reason::ResourceExhausted => Reject::ResourceExhausted,
            ground::Reason::WrongInput => Reject::InputMismatch,
            ground::Reason::OutOfRange => Reject::ArithmeticRange,
            _ => Reject::InvalidProof,
        },
        _ => Reject::InvalidScope,
    }
}

impl Evidence {
    fn check(&self, approved: &Prepared, expected: Request<'_>) -> Result<()> {
        let digest = hash(&self.input_blake3)?;
        self.model.0.with_request(|_, candidate| {
            let matched = intent::admit(expected, candidate).map_err(|e| match e {
                intent::Failure::ResourceExhausted => Reject::ResourceExhausted,
                _ => Reject::InputMismatch,
            })?;
            let witness = &self.proof.0;
            let rows = witness.steps.get()?;
            if rows.len() != self.model.0.goal.0.through {
                return Err(Reject::InvalidProof);
            }
            let credit = V::Int(self.model.0.plan.0.credit);
            let initial = [
                V::State(witness.initial[0]),
                V::State(witness.initial[1]),
                V::Int(0),
                credit,
            ];
            let subst: Box<[_]> = rows
                .iter()
                .map(|&(a, b, k, i, o, c, _)| {
                    [
                        V::State(a[0]),
                        V::State(a[1]),
                        V::State(b[0]),
                        V::State(b[1]),
                        V::Int(k),
                        V::Input(i),
                        V::Reply(o),
                        V::Nat(c[0]),
                        V::Nat(c[1]),
                    ]
                })
                .collect();
            let results: Box<[_]> = rows
                .iter()
                .map(|&(_, b, _, _, _, _, d)| [V::State(b[0]), V::State(b[1]), V::Int(d), credit])
                .collect();
            let seed = ground::Step {
                clause: 0,
                substitution: &[],
                from: None,
                result: ground::Fact {
                    relation: 0,
                    args: &initial,
                },
            };
            let steps: Box<[_]> =
                std::iter::once(seed)
                    .chain(subst.iter().zip(results.iter()).enumerate().map(
                        |(i, (values, args))| ground::Step {
                            clause: i + 1,
                            substitution: values,
                            from: Some(i),
                            result: ground::Fact {
                                relation: (i + 1) as u16,
                                args,
                            },
                        },
                    ))
                    .collect();
            approved
                .replay(
                    &matched,
                    ground::Path {
                        input_digest: digest,
                        steps: &steps,
                    },
                )
                .map_err(explain)?;
            Ok(())
        })
    }
}

fn frame(reader: impl Read, digest: &mut Option<String>) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    reader
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| Reject::Io)?;
    if bytes.len() > MAX_BYTES {
        return Err(Reject::ResourceExhausted);
    }
    *digest = Some(blake3::hash(&bytes).to_hex().to_string());
    Ok(bytes)
}

fn process(file: io::Result<impl Read>, pin: &str, evidence: Option<impl Read>) -> (u8, Value) {
    let checker = credit::checker_identity().to_hex();
    let ground_checker = ground::checker_identity().to_hex();
    let (mut approval_digest, mut evidence_digest) = (None, None);
    let result = (|| {
        let bytes = frame(file.map_err(|_| Reject::Io)?, &mut approval_digest)?;
        if approval_digest.as_deref() != Some(pin) {
            return Err(Reject::ApprovalMismatch);
        }
        let Object(approved): Object<Approval> =
            serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
        drop(bytes);
        if approved.profile.as_ref() != PROFILE {
            return Err(Reject::ProfileMismatch);
        }
        if approved.checker.as_ref() != checker.as_str()
            || approved.ground_checker.as_ref() != ground_checker.as_str()
        {
            return Err(Reject::CheckerMismatch);
        }
        let model = &approved.model.0;
        model.with_request(|prepared, expected| {
            // A bad reviewer scope must fail identically in both modes,
            // including when the evidence stream blocks or is malformed.
            let scope_error = |err| match err {
                intent::Failure::ResourceExhausted => Reject::ResourceExhausted,
                intent::Failure::UnsupportedStateAlignment => Reject::Unsupported,
                _ => Reject::InvalidScope,
            };
            let reviewed = intent::admit(expected, expected).map_err(scope_error)?;
            let Some(stdin) = evidence else {
                let hash = reviewed.input_digest().map_err(scope_error)?;
                return Ok((
                    "input_digest".into(),
                    json!(model.goal.0),
                    hash.to_hex().as_str().into(),
                ));
            };
            // Drop temporary row indices before reading the submission.
            // Admission against the actual submitted request remains mandatory.
            drop(reviewed);
            let bytes = frame(stdin, &mut evidence_digest)?;
            let Object(e): Object<Evidence> =
                serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
            drop(bytes);
            if e.approval_blake3.as_ref() != pin || e.model.0.revision != model.revision {
                return Err(Reject::InputMismatch);
            }
            e.check(prepared, expected)?;
            Ok((
                model.goal.0.kind.clone(),
                json!(model.goal.0),
                e.input_blake3,
            ))
        })
    })();
    let (outcome, goal, input, reason) = match result {
        Ok((kind, goal, input)) => (kind, goal, Some(input), None),
        Err(reject) => ("unknown".into(), Value::Null, None, Some(reject)),
    };
    (
        u8::from(reason.is_some()),
        json!({
            "profile":PROFILE,"checker":checker.as_str(),"ground_checker":ground_checker.as_str(),
            "approval_blake3":approval_digest,"evidence_blake3":evidence_digest,
            "input_blake3":input,"outcome":outcome,"goal":goal,"reason":reason
        }),
    )
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1).peekable();
    let digest_only = args.next_if(|arg| arg == "--input-digest").is_some();
    let (Some(path), Some(digest), None) = (args.next(), args.next(), args.next()) else {
        eprintln!("usage: horn-credit-replay [--input-digest] APPROVAL.json APPROVAL_BLAKE3");
        return ExitCode::from(2);
    };
    let Some(pin) = digest.to_str() else {
        return ExitCode::from(2);
    };
    let evidence = (!digest_only).then(|| io::stdin().lock());
    let (code, reply) = process(File::open(path), pin, evidence);
    let mut out = io::stdout().lock();
    if writeln!(out, "{reply}").and_then(|_| out.flush()).is_err() {
        return ExitCode::from(2);
    }
    ExitCode::from(code)
}

#[cfg(test)]
#[path = "../tests/transition_table/credit_client.rs"]
mod tests;
