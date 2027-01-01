//! Example: list-binding --structural-only goals.json APPROVED_SHA256 < exporter.jsonl
//! Use the verifier's prior digest of the nine named roots. Replay exactly the
//! returned packet hashes separately. This process never calls a proof checker.
#![forbid(unsafe_code)]
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::File,
    io::{self, BufRead, Read, Write},
    process::ExitCode,
};
use verum_proof::{
    admission::{Judgment, MAX_BYTES, PROFILE},
    list_append_membership::{
        Law,
        binding::{Binding, Mismatch, ORDER, decode_packet},
    },
    proof_checker::{Certificate, Term},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "PascalCase")]
struct Goals {
    retain_left: Term,
    retain_right: Term,
    split: Term,
    merge: Term,
    recover_left: Term,
    recover_right: Term,
    recover_joined: Term,
    recover_tagged: Term,
    recover_address: Term,
}

fn name(law: Law) -> &'static str {
    match law {
        Law::RetainLeft => "RetainLeft",
        Law::RetainRight => "RetainRight",
        Law::Split => "Split",
        Law::Merge => "Merge",
        Law::RecoverLeft => "RecoverLeft",
        Law::RecoverRight => "RecoverRight",
        Law::RecoverJoined => "RecoverJoined",
        Law::RecoverTagged => "RecoverTagged",
        Law::RecoverAddress => "RecoverAddress",
    }
}

fn failure(m: Mismatch) -> Value {
    let (law, code) = match m {
        Mismatch::Inventory => return json!({"code":"inventory_mismatch"}),
        Mismatch::UnsupportedGoal(law) => (law, "unsupported_goal"),
        Mismatch::InconsistentDefinition(law) => (law, "inconsistent_definition"),
        Mismatch::Profile(law) => (law, "unsupported_profile"),
        Mismatch::Statement(law) => (law, "statement_mismatch"),
        Mismatch::ClaimedType(law) => (law, "claimed_type_mismatch"),
        Mismatch::Implementation(law) => (law, "implementation_mismatch"),
    };
    json!({"law":name(law),"code":code})
}

fn digest(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        write!(hex, "{byte:02x}").expect("writing to a string");
    }
    hex
}

fn decode(bytes: &[u8], law: Law, stage: &str) -> Result<Judgment, Value> {
    let packet = decode_packet(bytes).map_err(|r| {
        json!({
            "stage":stage, "law":name(law), "admission":r.outcome,
            "code":r.diagnostic.as_ref().map(|d| &d.code)
        })
    })?;
    if !packet.certificate.metadata.is_empty() {
        return Err(json!({"law":name(law),"code":"unexpected_metadata"}));
    }
    Ok(packet)
}

fn run() -> Result<Value, Value> {
    let mut args = env::args_os().skip(1);
    let (Some(mode), Some(path), Some(pin), None) =
        (args.next(), args.next(), args.next(), args.next())
    else {
        return Err(json!({"code":"arguments"}));
    };
    if mode != "--structural-only" {
        return Err(json!({"code":"unsupported_mode"}));
    }
    let mut raw = vec![];
    File::open(path)
        .and_then(|f| f.take(MAX_BYTES as u64 + 1).read_to_end(&mut raw))
        .map_err(|_| json!({"code":"approval_io"}))?;
    if raw.len() > MAX_BYTES {
        return Err(json!({"stage":"approval","code":"resource_exhausted"}));
    }
    let approved_sha = digest(&raw);
    if pin.to_str() != Some(approved_sha.as_str()) {
        return Err(json!({"code":"approval_mismatch"}));
    }
    // The pinned root object retains serde's default nesting limit. Each
    // statement also passes native structural admission, with a closed
    // placeholder in the evidence position. Never replay the placeholder.
    if raw.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
        return Err(json!({"code":"approval_shape"}));
    }
    let g: Goals = serde_json::from_slice(&raw).map_err(|_| json!({"code":"approval_shape"}))?;
    let targets = [
        g.retain_left,
        g.retain_right,
        g.split,
        g.merge,
        g.recover_left,
        g.recover_right,
        g.recover_joined,
        g.recover_tagged,
        g.recover_address,
    ];
    let roots = ORDER
        .into_iter()
        .zip(targets)
        .map(|(law, statement)| {
            let temp = Judgment {
                profile: PROFILE.into(),
                certificate: Certificate {
                    term: Term::universe(0),
                    claimed_type: statement.clone(),
                    metadata: Default::default(),
                },
                statement,
            };
            let bytes = serde_json::to_vec(&temp).map_err(|_| json!({"code":"approval_shape"}))?;
            Ok((law, decode(&bytes, law, "approval")?.statement))
        })
        .collect::<Result<Box<[_]>, Value>>()?;
    let binding = Binding::new(&roots).map_err(failure)?;
    let mut input = io::stdin().lock();
    let mut hashes = vec![];
    let packets = ORDER
        .into_iter()
        .map(|law| {
            let mut row = vec![];
            (&mut input)
                .take(MAX_BYTES as u64 + 2)
                .read_until(b'\n', &mut row)
                .map_err(|_| json!({"code":"packet_io","law":name(law)}))?;
            if row.len() > MAX_BYTES + 1 {
                return Err(json!({"stage":"packet","code":"resource_exhausted","law":name(law)}));
            }
            if row.pop() != Some(b'\n') || row.is_empty() {
                return Err(json!({"code":"incomplete_packet","law":name(law)}));
            }
            let packet = decode(&row, law, "packet")?;
            hashes.push(json!({"law":name(law),"sha256":digest(&row)}));
            Ok(packet)
        })
        .collect::<Result<Box<[_]>, Value>>()?;
    if !input
        .fill_buf()
        .map_err(|_| json!({"code":"packet_io"}))?
        .is_empty()
    {
        return Err(json!({"code":"extra_input"}));
    }
    binding.compare(&packets).map_err(failure)?;
    Ok(json!({"status":"matched","approval_sha256":approved_sha,"packets":hashes}))
}

fn main() -> ExitCode {
    let (mut receipt, code) = match run() {
        Ok(v) => (v, ExitCode::SUCCESS),
        Err(reason) => (
            json!({"status":"unknown","reason":reason}),
            ExitCode::from(2),
        ),
    };
    receipt["profile"] = json!("structural_only");
    receipt["judgment_profile"] = json!(PROFILE);
    receipt["native_replay"] = json!("not_run");
    if writeln!(io::stdout().lock(), "{receipt}").is_err() {
        return ExitCode::from(2);
    }
    code
}
