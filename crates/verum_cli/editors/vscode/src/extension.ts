import * as vscode from "vscode";
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
  TransportKind,
} from "vscode-languageclient/node";

let client: LanguageClient | undefined;
let active = false;
let restart: Promise<void> | undefined;
let traceChannel: vscode.LogOutputChannel | undefined;
let watcher: vscode.FileSystemWatcher | undefined;
let statusBar: vscode.StatusBarItem;

export function activate(context: vscode.ExtensionContext) {
  // Status bar
  statusBar = vscode.window.createStatusBarItem(
    vscode.StatusBarAlignment.Left,
    100
  );
  statusBar.text = "$(loading~spin) Verum";
  statusBar.tooltip = "Verum Language Server starting...";
  statusBar.show();
  context.subscriptions.push(statusBar);

  // Find the verum binary
  const config = vscode.workspace.getConfiguration("verum");
  const lspEnabled = config.get<boolean>("lsp.enable", true);

  if (!lspEnabled) {
    statusBar.text = "$(circle-slash) Verum (LSP disabled)";
    statusBar.tooltip = "Set verum.lsp.enable = true to activate";
    return;
  }

  active = true;
  startLanguageServer();

  // Commands
  context.subscriptions.push(
    vscode.commands.registerCommand("verum.restartServer", () => {
      if (!active) return;
      restart ??= stopLanguageServer()
        .then(() => { if (active) startLanguageServer(); })
        .finally(() => { restart = undefined; });
      return restart;
    })
  );

  context.subscriptions.push(
    vscode.commands.registerCommand("verum.verify", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor && editor.document.languageId === "verum") {
        const terminal = vscode.window.createTerminal("Verum Verify");
        terminal.sendText(`verum verify "${editor.document.fileName}"`);
        terminal.show();
      }
    })
  );

  context.subscriptions.push(
    vscode.commands.registerCommand("verum.showCosts", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor && editor.document.languageId === "verum") {
        const terminal = vscode.window.createTerminal("Verum Profile");
        terminal.sendText(
          `verum profile "${editor.document.fileName}" --suggest`
        );
        terminal.show();
      }
    })
  );

  context.subscriptions.push(
    vscode.commands.registerCommand("verum.profile", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor && editor.document.languageId === "verum") {
        const terminal = vscode.window.createTerminal("Verum Profile");
        terminal.sendText(
          `verum profile "${editor.document.fileName}" --memory --suggest`
        );
        terminal.show();
      }
    })
  );
}

function startLanguageServer() {
  // Try to find verum in PATH, then in known locations
  const serverCommand = findVerumBinary();

  const serverOptions: ServerOptions = {
    run: {
      command: serverCommand,
      args: ["lsp", "--transport", "stdio"],
      transport: TransportKind.stdio,
    },
    debug: {
      command: serverCommand,
      args: ["lsp", "--transport", "stdio"],
      transport: TransportKind.stdio,
    },
  };

  const config = vscode.workspace.getConfiguration("verum");
  const trace = config.get<string>("trace.server", "off");

  watcher = vscode.workspace.createFileSystemWatcher("**/*.vr");
  if (trace !== "off") {
    traceChannel = vscode.window.createOutputChannel("Verum LSP Trace", { log: true });
  }
  const clientOptions: LanguageClientOptions = {
    documentSelector: [{ scheme: "file", language: "verum" }],
    synchronize: {
      fileEvents: watcher,
    },
    outputChannelName: "Verum Language Server",
    traceOutputChannel: traceChannel,
  };

  const next = new LanguageClient(
    "verum",
    "Verum Language Server",
    serverOptions,
    clientOptions
  );

  client = next;
  void next.start().then(
    () => {
      if (client !== next) return;
      statusBar.text = "$(check) Verum";
      statusBar.tooltip = "Verum Language Server running";
    },
    (err: Error) => {
      if (client !== next) return;
      statusBar.text = "$(error) Verum";
      statusBar.tooltip = `Failed to start: ${err.message}`;
      vscode.window.showErrorMessage(
        `Verum LSP failed to start: ${err.message}. ` +
          `Make sure 'verum' is in your PATH.`
      );
    }
  );
}

function findVerumBinary(): string {
  const config = vscode.workspace.getConfiguration("verum");
  const customPath = config.get<string>("lsp.path");
  if (customPath) return customPath;

  // Default: assume verum is in PATH
  return "verum";
}

export async function deactivate(): Promise<void> {
  active = false;
  await restart;
  await stopLanguageServer();
}

async function stopLanguageServer(): Promise<void> {
  const previous = client;
  client = undefined;
  watcher?.dispose();
  watcher = undefined;
  const channel = traceChannel;
  traceChannel = undefined;
  try {
    await previous?.dispose();
  } finally {
    channel?.dispose();
  }
}
