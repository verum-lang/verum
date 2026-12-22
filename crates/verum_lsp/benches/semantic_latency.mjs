// node semantic_latency.mjs <verum> <project-root> <target.vr> [other-open-files...]
// ROUNDS=1200 INTERVAL_MS=14. Set VERUM_LOG=verum_lsp::latency=trace for stages.
// EDIT_MODE=body appends a function to a parseable target in memory, edits
// its expression, and checks syntax failure and recovery outside RPC samples.
// Edits exist only in the server. No console or filesystem writes inside a sample.
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { once } from 'node:events';
import { setTimeout as sleep } from 'node:timers/promises';
import { pathToFileURL } from 'node:url';

const [binary, root, file, ...others] = process.argv.slice(2);
assert(file, 'Expected <verum> <project-root> <target.vr> [other-open-files...]');
const rounds = Number(process.env.ROUNDS ?? 1200);
const interval = Number(process.env.INTERVAL_MS ?? 14);
const mode = process.env.EDIT_MODE ?? 'prefix';
assert(['prefix', 'body'].includes(mode), 'Expected EDIT_MODE=prefix or body');
assert(Number.isSafeInteger(rounds) && rounds > 0 && rounds <= 100000);
if (mode === 'body') assert(rounds >= 3, 'Body mode needs at least three edits');
assert(Number.isFinite(interval) && interval >= 0);
const uri = pathToFileURL(file).href;
const documents = new Map([file, ...others].map(path => [pathToFileURL(path).href, readFileSync(path, 'utf8')]));
assert(!documents.get(uri).startsWith('#!'), 'Choose a source where prefixing a comment preserves the language mode');

// Keep all original declarations. An astral character precedes the edit
// on the same line, so confusing bytes, code points or UTF-16 shifts it.
const marker = '/* 🪴 α */';
const header = `fn lsp_latency_sample() -> Int { ${marker} `;
let expression = '1 + 7';
const bodyPrefix = mode === 'body' ? `${documents.get(uri)}\n\n${header}` : '';
const bodyStart = { line: bodyPrefix.split(/\r\n?|\n/).length - 1, character: header.length };
const bodySource = () => bodyPrefix + expression + ' }\n';
if (mode === 'body') documents.set(uri, bodySource());

const server = spawn(binary, ['lsp', '--transport', 'stdio'], { stdio: 'pipe' });
const closed = once(server, 'close');
const stages = new Map();
let stderr = '';
server.stderr.setEncoding('utf8').on('data', chunk => {
  const lines = (stderr + chunk).split('\n');
  stderr = lines.pop();
  for (const raw of lines) {
    if (!raw.includes('queue_us') && !raw.includes('semantic_us')) continue;
    const line = raw.replace(/\x1b\[[0-9;]*m/g, '');
    const fields = Object.fromEntries([...line.matchAll(/(\w+)=(\d+)/g)].map(([, key, n]) => [key, Number(n)]));
    if (fields.version >= 2 && fields.version <= rounds + 1) {
      stages.set(fields.version, { ...stages.get(fields.version), ...fields });
    }
  }
});

let id = 0;
let pending;
let buffer = Buffer.alloc(0);
function send(message) {
  const body = Buffer.from(JSON.stringify({ jsonrpc: '2.0', ...message }));
  server.stdin.write(Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`), body]));
}
function request(method, params) {
  assert(!pending);
  return new Promise((resolve, reject) => {
    const timeout = setTimeout(() => reject(new Error(`Timeout: ${method}`)), 90000);
    pending = { id: ++id, resolve, reject, timeout };
    send({ id, method, params });
  });
}
function fail(error) {
  if (pending) {
    clearTimeout(pending.timeout);
    pending.reject(error);
    pending = undefined;
  }
}
server.on('error', fail);
server.stdin.on('error', fail);
server.on('close', code => fail(new Error(`LSP exited unexpectedly: ${code}`)));
server.stdout.on('data', chunk => {
  buffer = Buffer.concat([buffer, chunk]);
  for (;;) {
    const header = buffer.indexOf('\r\n\r\n');
    if (header < 0) return;
    const length = Number(buffer.subarray(0, header).toString().match(/Content-Length:\s*(\d+)/i)?.[1]);
    assert(Number.isSafeInteger(length));
    const end = header + 4 + length;
    if (buffer.length < end) return;
    const message = JSON.parse(buffer.subarray(header + 4, end));
    buffer = buffer.subarray(end);
    if (message.method) {
      if (message.id !== undefined) send({ id: message.id, error: { code: -32601, message: 'Unsupported' } });
      continue;
    }
    assert.equal(message.id, pending.id);
    clearTimeout(pending.timeout);
    if (message.error) pending.reject(new Error(message.error.message));
    else pending.resolve(message.result);
    pending = undefined;
  }
});

function summary(values) {
  const sorted = values.toSorted((a, b) => a - b);
  const percentile = p => sorted[Math.ceil(p * sorted.length) - 1];
  return { p50: percentile(.5), p95: percentile(.95), p99: percentile(.99), max: sorted.at(-1) };
}

// The last three baseline tokens are '1 + 7'. The unedited token prefix
// ends at the comment. Build every edited token independently from its
// spelling. Delimiters (including the closing brace) have no semantic role.
function expressionTokens(original, types) {
  const data = original.slice(0, -15);
  assert.equal(data.at(-2), types.indexOf('comment'));
  assert.equal(data.at(-3), marker.length);
  let previous = -marker.length - 1;
  for (const { 0: spelling, index } of expression.matchAll(/\S+/g)) {
    const role = types.indexOf(/^\d+$/.test(spelling) ? 'number' : 'operator');
    assert(role >= 0);
    data.push(0, index - previous, spelling.length, role, 0);
    previous = index;
  }
  return data;
}

const transitions = [];
async function checkSyntax(version, expected) {
  const result = await request('verum/checkSnapshot', { textDocument: { uri }, version });
  assert.equal(result.version, version);
  assert.equal(result.source_hash, createHash('sha256').update(bodySource()).digest('hex'));
  assert.equal(result.parsed, expected, `unexpected syntax state at version ${version}`);
  if (!expected) assert(result.error_count > 0);
  else if (transitions.length) {
    assert.equal(result.error_count, transitions[0].errors, 'unexpected diagnostics after recovery');
  }
  transitions.push({ version, parsed: result.parsed, errors: result.error_count });
}

try {
  const { capabilities } = await request('initialize', {
    rootUri: pathToFileURL(root).href, processId: null, capabilities: { textDocument: {
      semanticTokens: { requests: { full: { delta: true }, range: true }, tokenTypes: [], tokenModifiers: [], formats: ['relative'] },
    } },
  });
  send({ method: 'initialized', params: {} });
  const read = uri => request('textDocument/semanticTokens/full', { textDocument: { uri } });
  let original;
  for (const path of [...documents.keys()].sort()) {
    const text = documents.get(path);
    send({ method: 'textDocument/didOpen', params: { textDocument: { uri: path, languageId: 'verum', version: 1, text } } });
    const tokens = await read(path);
    assert(Array.isArray(tokens.data));
    if (path === uri) original = tokens;
  }
  assert(original.data.length > 0);
  const types = capabilities.semanticTokensProvider.legend.tokenTypes;
  const comment = types.indexOf('comment');
  assert(comment >= 0);
  const prefix = '// 🪴 α\n';
  // LSP columns count UTF-16 code units. Only the first original delta changes.
  const prefixed = [0, 0, prefix.length - 1, comment, 0, ...original.data];
  prefixed[5]++;
  const brokenAt = Math.floor(rounds / 2);
  if (mode === 'body') {
    assert.deepEqual(original.data, expressionTokens(original.data, types));
    await checkSyntax(1, true);
  }
  const digest = createHash('sha256');
  const samples = [];
  for (let i = 0; i < rounds; i++) {
    if (i) await sleep(interval);
    const add = i % 2 === 0, version = i + 2;
    let change;
    if (mode === 'body') {
      const end = { line: bodyStart.line, character: bodyStart.character + expression.length };
      // Unique text at every version. Vary the operator count, not only the
      // literal's digits, so a stale token array cannot pass on the next edit.
      expression = i === brokenAt ? `${i + 2} +` : add ? `${i + 2} * 2 + 7` : `${i + 2} + 7`;
      change = { range: { start: bodyStart, end }, text: expression };
    } else {
      const range = { start: { line: 0, character: 0 }, end: { line: add ? 0 : 1, character: 0 } };
      change = { range, text: add ? prefix : '' };
    }
    const start = performance.now();
    send({ method: 'textDocument/didChange', params: {
      textDocument: { uri, version }, contentChanges: [change],
    } });
    const response = await read(uri);
    samples.push(performance.now() - start);
    assert.equal(response.resultId, original.resultId.replace(/:1$/, ':' + version));
    const expected = mode === 'body' ? expressionTokens(original.data, types) : add ? prefixed : original.data;
    assert.deepEqual(response.data, expected, `token mismatch at version ${version}`);
    if (mode === 'body' && (i === brokenAt || i === brokenAt + 1)) {
      await checkSyntax(version, i !== brokenAt);
    }
    digest.update(JSON.stringify(response.data));
  }
  await request('shutdown');
  send({ method: 'exit' });
  server.stdin.end();
  const [code] = await closed;
  assert.equal(code, 0);
  const timings = {};
  if (stages.size || process.env.VERUM_LOG?.includes('verum_lsp::latency=trace')) {
    assert.equal(stages.size, rounds);
    const fields = ['queue_us', 'update_us', 'text_wait_us', 'semantic_us'];
    if (stages.get(2)?.snapshot_us !== undefined) {
      fields.push('snapshot_us', 'parse_us', 'classify_us', 'release_us', 'publish_us');
    }
    for (const key of fields) {
      const values = samples.map((_, i) => stages.get(i + 2)[key]);
      assert(values.every(Number.isFinite), `missing ${key}`);
      timings[key] = summary(values);
    }
  }
  const worst = samples.reduce((a, value, i) => value > samples[a] ? i : a, 0);
  const slow = samples.flatMap((rpc_ms, i) => rpc_ms > 100
    ? [{ version: i + 2, rpc_ms, ...stages.get(i + 2) }] : []);
  console.log(JSON.stringify({
    ...(mode === 'body' ? { mode, syntax: transitions } : {}),
    documents: documents.size, rounds, interval_ms: interval, tokens: original.data.length / 5,
    sha256: digest.digest('hex'), rpc_ms: summary(samples), over_100ms: slow.length,
    ...(slow.length ? { stalls: slow.sort((a, b) => b.rpc_ms - a.rpc_ms).slice(0, 10) } : {}),
    stages: timings, slowest: { version: worst + 2, ...stages.get(worst + 2) },
  }, null, 2));
} finally {
  if (pending) clearTimeout(pending.timeout);
  if (server.exitCode === null) server.kill();
}
