//! Exercise the TLS 1.3 session owners and the record keys in both VBC images.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

const CLIENT: &str = r#"
mount core.net.tls13.cipher_suite.CipherSuite;
mount core.net.tls13.named_group.NamedGroup;
mount core.net.tls13.sig_scheme.SignatureScheme;
mount core.security.x509.TrustStore;

fn client_flight() -> Int {
    let config = match Tls13ClientConfig.new("example.test", TrustStore.empty(), [37_u8; 32],
        [NamedGroup.X25519], [CipherSuite.TlsAes128GcmSha256], [SignatureScheme.Ed25519Scheme], []) {
        Result.Ok(config) => config,
        Result.Err(_) => return 0,
    };
    let mut client: TlsClient<Handshaking> = TlsClient {
        _phase: Handshaking(), sm: ClientSm.new(config), pending_out: [],
        outbound: Maybe.None, inbound: Maybe.None, connected: Maybe.None,
        last_pho: Maybe.None, session: Maybe.None,
    };
    client.pending_out = [20_u8, 0_u8, 255_u8];
    let first = client.take_pending();
    let second = client.take_pending();
    if first.len() == 3 && first[0] == 20 && first[1] == 0 && first[2] == 255
        && second.is_empty() { 1 } else { 0 }
}
"#;

#[test]
fn extension_blocks_apply_the_hello_context_to_each_length_delimited_item() {
    let module = joined_task::module_from_units(
        concat!(
            include_str!("fixtures/tls13_session_flights.symbols"),
            include_str!("fixtures/tls13_record_vectors.symbols"),
            include_str!("fixtures/tls13_extension_reader.symbols"),
        ),
        "net/tls13/handshake/extension.vr",
        include_str!("fixtures/tls13_extension_reader.vr"),
        &[],
    );
    joined_task::check_both_images(
        module,
        "core.net.tls13.handshake.extension.probe_decode_each_extension_in_its_hello_context",
        1,
    );
}

#[test]
fn negotiated_version_is_owned_after_the_extensions_are_dropped() {
    let source = r#"
fn probe_version() -> Int {
    let version = {
        let extensions: List<Extension> = [
            Extension.PostHandshakeAuthExt,
            Extension.SupportedVersionsServer { selected: ProtocolVersion.from_u16(0x0304_u16) },
        ];
        match select_server_version(&extensions) {
            Result.Ok(v) => v,
            Result.Err(_) => return 0,
        }
    };
    let absent: List<Extension> = [Extension.PostHandshakeAuthExt];
    if version.to_u16() == 0x0304_u16 && select_server_version(&absent) is Result.Err(TlsError.MissingExtension) { 1 } else { 0 }
}
"#;
    let module = joined_task::module_from_units(
        include_str!("fixtures/tls13_session_flights.symbols"),
        "net/tls13/handshake/client_sm.vr",
        source,
        &[
            ("net/tls13/handshake/client_sm.vr", "select_server_version"),
            ("net/tls13/version.vr", "ProtocolVersion.from_u16 ProtocolVersion.to_u16"),
        ],
    );
    joined_task::check_both_images(module, "core.net.tls13.handshake.client_sm.probe_version", 1);
}

const SERVER: &str = r#"
mount core.net.tls13.handshake.server_sm.waiting_test_server;

fn server_flight() -> Int {
    let mut server = waiting_test_server();
    if !server.take_pending().is_empty() { return 0; }
    server.pending_out = [2_u8, 0_u8, 255_u8];
    let sent = server.take_pending();
    if sent.len() == 3 && sent[0] == 2 && sent[1] == 0 && sent[2] == 255
        && server.take_pending().is_empty() { 1 } else { 0 }
}
"#;

#[test]
fn verified_client_finished_publishes_one_server_session_and_directional_keys() {
    let module = joined_task::module_from_units(
        concat!(
            include_str!("fixtures/tls13_record_vectors.symbols"),
            include_str!("fixtures/tls13_session_flights.symbols"),
            include_str!("fixtures/tls13_server_finished.symbols"),
        ),
        "net/tls13/handshake/server_sm.vr",
        include_str!("fixtures/tls13_server_finished.vr"),
        &[("net/tls13/handshake/server_sm.vr", "ServerSm.handshake_traffic")],
    );
    joined_task::check_both_images(module, "core.net.tls13.handshake.server_sm.probe_server_finished", 1);
}

const SERVER_CONFIG: &str = r#"
mount core.net.tls13.session.server.TlsServer;
mount core.net.tls13.session.state.Handshaking;

type IdleSigner is ();
implement CertSigner for IdleSigner {
    fn sign(&self, scheme: SignatureScheme, input: &[Byte]) -> Result<List<Byte>, TlsError> { panic("idle server requested a signature") }
    fn scheme(&self) -> SignatureScheme { SignatureScheme.Ed25519Scheme }
}
type CountingKeySource is { marker: Byte };
implement DhePool for CountingKeySource {
    fn take(&mut self, group: NamedGroup) -> Result<DheKeyPair, TlsError> {
        self.marker = self.marker + 1_u8;
        if self.marker == 3_u8 { Result.Err(TlsError.IllegalParameter) } else { Result.Err(TlsError.DecodeError) }
    }
}
fn test_server_config() -> ServerConfig {
    ServerConfig.new([], Heap.new(IdleSigner()) as Heap<dyn CertSigner>,
        Heap.new(CountingKeySource { marker: 2_u8 }) as Heap<dyn DhePool>,
        [NamedGroup.X25519], [], [CipherSuite.TlsAes128GcmSha256])
}
pub(in core.net.tls13) fn waiting_test_server() -> TlsServer<Handshaking> {
    TlsServer.new(test_server_config())
}
fn independent_sessions() -> Int {
    let policy = Shared.new(test_server_config());
    let first = ServerSm.new_session(policy.clone(), Maybe.Some([15_u8, 1_u8, 7_u8]));
    let second = ServerSm.new_session(policy, Maybe.None);
    match (first, second) {
        (ServerSm.WaitClientHelloSm(a), ServerSm.WaitClientHelloSm(b)) => {
            if !a.config.ptr_eq(&b.config) { return 0; }
            if a.quic_parameters is Maybe.None || b.quic_parameters is Maybe.Some(_) { return 0; }
            if !(b.config.get().signer.as_ref().scheme() is SignatureScheme.Ed25519Scheme) { return 0; }
            if !(a.config.get().take_key(NamedGroup.X25519) is Result.Err(TlsError.IllegalParameter)) { return 0; }
            if !(b.config.get().take_key(NamedGroup.X25519) is Result.Err(TlsError.DecodeError)) { return 0; }
            let mut i = 0;
            while i < 32 {
                if a.random[i] != b.random[i] { return 1; }
                i = i + 1;
            }
            0
        },
        _ => 0,
    }
}
"#;

const KEYS: &str = r#"
pub(in core.net.tls13) fn test_traffic_keys(byte: Byte, end: Byte) -> TrafficKeys {
    let mut key: List<Byte> = [];
    let mut i: Int = 0;
    while i < 16 { key.push(byte); i = i + 1; }
    let mut iv: [Byte; 12] = [0; 12];
    iv[11] = end;
    TrafficKeys { key: SecretBytes.from(key), iv: iv }
}
"#;

const DIRECTIONS: &str = r#"
mount core.net.tls13.keyschedule.schedule.test_traffic_keys;

fn record_directions() -> Int {
    let mut client = AeadState.from_traffic_keys(AeadKind.Aes128Gcm, test_traffic_keys(203, 16));
    let server = AeadState.from_traffic_keys(AeadKind.Aes128Gcm, test_traffic_keys(17, 128));
    let client_key = client.key.as_slice();
    let server_key = server.key.as_slice();
    if client_key.len() != 16 || client_key[15] != 203 || server_key.len() != 16
        || server_key[0] != 17 || client.seq() != 0 || server.seq() != 0 { return 0; }
    let first = client.per_record_nonce();
    client.seq = 257_u64;
    let next = client.per_record_nonce();
    let peer = server.per_record_nonce();
    if first[10] == 0 && first[11] == 16 && next[10] == 1 && next[11] == 17
        && peer[10] == 0 && peer[11] == 128 && server.seq() == 0 { 1 } else { 0 }
}
"#;

#[test]
fn sessions_transfer_pending_flights_and_keep_record_directions_independent() {
    let image = joined_task::module_with_source_probes(
        include_str!("fixtures/tls13_session_flights.symbols"),
        &[
            ("net/tls13/session/client.vr", CLIENT),
            ("net/tls13/session/server.vr", SERVER),
            ("net/tls13/handshake/server_sm.vr", SERVER_CONFIG),
            ("net/tls13/keyschedule/schedule.vr", KEYS),
            ("net/tls13/record/aead.vr", DIRECTIONS),
        ],
        &[],
    );
    for function in [
        "core.net.tls13.session.client.client_flight",
        "core.net.tls13.session.server.server_flight",
        "core.net.tls13.handshake.server_sm.independent_sessions",
        "core.net.tls13.record.aead.record_directions",
    ] {
        joined_task::check_both_images(image.clone(), function, 1);
    }
}
