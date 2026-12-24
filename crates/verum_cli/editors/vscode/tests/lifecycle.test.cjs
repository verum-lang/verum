const assert = require("node:assert/strict");
const { test } = require("node:test");
const { readFileSync } = require("node:fs");
const { runInNewContext } = require("node:vm");

const source = readFileSync(require.resolve("../out/extension.js"), "utf8");

function activate() {
  const commands = new Map();
  const clients = [];
  const errors = [];
  const status = {};
  const resources = [];
  function disposable() {
    const entry = { disposals: 0, dispose() { this.disposals++; } };
    resources.push(entry);
    return entry;
  }
  const vscode = {
    StatusBarAlignment: { Left: 1 },
    window: {
      createStatusBarItem: () => status,
      createOutputChannel: disposable,
      showErrorMessage: (message) => errors.push(message),
    },
    workspace: {
      getConfiguration: () => ({ get: (key, fallback) => key === "trace.server" ? "verbose" : fallback }),
      createFileSystemWatcher: disposable,
    },
    commands: { registerCommand: (name, fn) => commands.set(name, fn) },
  };
  status.show = () => {};
  class LanguageClient {
    constructor() { clients.push(this); }
    start() {
      return new Promise((resolve, reject) => {
        this.ready = resolve;
        this.failed = reject;
      });
    }
    dispose() {
      assert.equal(this.stopped, undefined, "already stopping");
      return new Promise((resolve) => { this.stopped = resolve; });
    }
  }
  const extension = {};
  runInNewContext(source, {
    exports: extension,
    require(name) {
      if (name === "vscode") return vscode;
      assert.equal(name, "vscode-languageclient/node");
      return { LanguageClient, TransportKind: { stdio: 0 } };
    },
  });
  extension.activate({ subscriptions: [] });
  return {
    status, resources, clients, errors,
    restart: commands.get("verum.restartServer"),
    deactivate: extension.deactivate,
  };
}

test("overlapping restarts dispose once and ignore stale startup failures", async () => {
  const host = activate();
  const original = host.clients[0];
  const first = host.restart();
  const second = host.restart();
  assert.equal(host.clients.length, 1);
  original.stopped();
  await Promise.all([first, second]);
  assert.equal(host.clients.length, 2);
  const replacement = host.clients[1];
  replacement.ready();
  original.failed(new Error("cancelled"));
  await new Promise(setImmediate);
  assert.match(host.status.tooltip, /running/);
  assert.deepEqual(host.errors, []);
  const closing = host.deactivate();
  await new Promise(setImmediate);
  replacement.stopped();
  await closing;
  assert.deepEqual(host.resources.map(r => r.disposals), [1, 1, 1, 1]);
});

test("deactivating during a queued restart never starts another server", async () => {
  const host = activate();
  const restart = host.restart();
  const shutdown = host.deactivate();
  host.clients[0].stopped();
  await Promise.all([restart, shutdown]);
  assert.equal(host.clients.length, 1);
  assert.deepEqual(host.resources.map(r => r.disposals), [1, 1]);
});
