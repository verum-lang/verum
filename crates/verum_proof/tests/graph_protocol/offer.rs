use verum_proof::graph_provenance::{Edge, Input, Kind, Proof};

pub(super) const DOCUMENTS: [&str; 5] = [
    r#"{"owner":"0","text":"Lia near Edo. Which near? Lia."}"#,
    r#"{"owner":"1","text":"Sue near Jon. Which near? Sue."}"#,
    r#"{"owner":"2","text":"Moe near Mat. Which near? Moe."}"#,
    r#"{"owner":"e","question":"Which near?","text":"Mia near Tom."}"#,
    r#"{"available":false,"cost":5,"id":"copy","owner":"1","question":"Which near?","text":"Lia near Edo."}"#,
];
pub(super) const OWNER: Edge = Edge {
    kind: Kind::Owner,
    from: 1,
    to: 4,
};
pub(super) const CONTEXT: Edge = Edge {
    kind: Kind::Context,
    from: 0,
    to: 4,
};
pub(super) const SCOPE: &str = concat!(
    r#"["verum-graph-bases/1","late-offer|budget=7|observations=[]",["#,
    r#"{"from":{"owner":"1","vertex":1},"id":0,"kind":"owner","to":{"owner":"1","vertex":4}},"#,
    r#"{"from":{"fact":["text",0,12],"question":["text",14,24],"vertex":0},"id":1,"kind":"context","#,
    r#""to":{"fact":["text",0,12],"question":["question",0,10],"vertex":4}}]]"#,
);
pub(super) const OFFER: Input<'static> = Input {
    scope: SCOPE,
    revision: "offer-control/1",
    projection: "events/distinctions/sources/details",
    units: "UTF-16",
    vertices: &DOCUMENTS,
    edges: &[OWNER, CONTEXT],
    start: 1,
    targets: &[0],
    revoked: None,
};
pub(super) const PATH: Proof<'static> = Proof::Path(&[[0, 4], [1, 0]]);
