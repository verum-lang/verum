import { stdlibReportSection } from './stdlib-report';
import { Conversation } from './conversation';
import { ReviewNavigator, awaitingReviewCount, type AgentReview as PendingAgentReview } from './agent-reviews';
import { providerCatalog, type Provider } from './providers';
import { verifiedHandoff, quotedHandoff, sameAddress, type ConversationAddress, type Handoff } from './handoff';
import { renderSequence, type ActionSequence } from './sequence-view';
import { continueSourcePage, projectSourceIndex, workspaceFilePath, type SourcePage } from './project-tree';
import './style.css';
import { historyRefresh, historyRows, visibleReceipts } from './receipt-history.ts';
import './agent-reviews.css';
import { runtimeSourceLine, runtimeSourceRange } from './runtime';
import { diagnosticCopyButton, diagnosticDisclosure, diagnosticFilterControls, diagnosticLevels, diagnosticPosition, diagnosticRow, moduleDiagnosticFilters, visibleDiagnosticActions } from './diagnostics';
import { lintCoverage, lintLevel, lintMessage, lintPage, lintReports, lintRow, type LintFile, type LintFinding, type LintReport } from './lint';
import { currentSuggestedAction, type CodeActionItem, type SuggestedEdit, diagnosticsAt, documentEditChanges, workspaceEditChanges, diagnosticCodeButton, stderrDiagnosticLinks, stderrSourceRange, formatRelatedLocation, renderDiagnosticExplanation, textEditChanges, type DiagnosticExplanation } from './language';
import { inputAction, preconditionMessage, proofSourceRange } from './proof';
import { proofInspector, proofReceiptsChanged, type ProofCard } from './proof-inspector';
import { TacticDrafts } from './tactic-drafts';
import { ProofTargets, declarationProfile, type ProofProfile } from './proof-targets';
import { sourceHash as sha256, sourceRevision } from './source';
import { runtimeView } from './runtime-view';
import { executionPreviewView, onlyLaunchStatus, operationLabel, permissionLabel, type ExecutionPreview } from './execution-view';
import { makeEditor, type EditorSnapshot } from './editor';
import { decodeInlayHints, decodeSemanticTokens, documentRange, type LspFoldingRange } from './semantic-tokens';
import { StudioEventStream, type StudioPushEvent } from './events';
import { definitionPath, definitionPeek, definitionSpan } from './definition';
import { isLibrarySource, libraryPath } from './library-source';
import { TabManager } from './tabs';
import { computeLineDiff, renderUnifiedDiff } from './diff';
import {
  buildCbgrGutterBadges,
  buildCbgrPromotionEdits,
  selectRefinementPosition,
  toggleBreakpointLine,
  type BreakpointInfo,
  type CbgrHeatmapReport,
  type DebugSnapshot,
  type ProofInfoviewReport,
  type TacticTryReport,
  type ValidateRefinementReply,
} from './debug-view';
import { renderMarkdown } from './hover-content';
import { NavigationHistory, NavigationRequests, type SourceBookmark } from './navigation';
import { CommandRegistry, isControlKey, type CommandContext, type StudioCommand } from './commands';
import { installCommands } from './command-surface';
import { dialogPresenter } from './dialog';
import { installPanels } from './panels';
import { installExplorer } from './explorer';
import { icon, installIcons, type IconName } from './icons';
import { installTooltips } from './tooltips';
import { moduleNeighborhood, importDependencyPath, type ProjectAnalysis, type ImportSite } from './topology';
import { topologyCoverage } from './topology-coverage';
import { fileName, parentPath, type GitChange } from './project-tree';
import type { Pane } from './layout';
import { analysisScopeLabel, languageRequest, librarySource, positionAt, sameRevision, type LanguageReply, type DocumentRevision, type Analysis, type ArchitectureAnnotation, type SourceLocation, type Range } from './language';
import { initializeLanguage, setLocale, currentLocale, m, t, setText, setAttribute, type Content, type Locale } from './i18n';
import { api, initialToken, invalidateSession, isConnected, connectSession, onSessionChange, openEventStream } from './api';
import { SessionAccessError, SessionChangedError } from './session';
import type { SourceMode } from './model';
import { STARTER, IDENTITY, sameDocumentRevision, replaceDocumentRevision, isStale, mergeReceipts, knownReceiptVersions, receiptDetailSignature, reviewedOperationId, safeAuthUrl, relativeVerumPath, approvalKind, approvalReply, parseArguments, type AgentReview, type Receipt, type RunPermissions, type ExecutionPlan } from './model';

// Register before command/editor handlers. The connection page keeps ordinary
// text input and browser defaults, but cannot dispatch workspace commands.
document.addEventListener('keydown', event => { if (!isConnected()) event.stopImmediatePropagation(); }, { capture: true });
installIcons(); installTooltips(); initializeLanguage();
const $ = <T extends HTMLElement = HTMLElement>(id: string) => {
  const node = document.getElementById(id);
  if (!node) throw new Error(`Missing interface element: ${id}`);
  return node as T;
};
const input = (id: string) => $<HTMLInputElement>(id);
function node<K extends keyof HTMLElementTagNameMap>(tag: K, className = '', text: Content = ''): HTMLElementTagNameMap[K] {
  const element = document.createElement(tag); element.className = className; setText(element, text); return element;
}
const pretty = (value: unknown) => JSON.stringify(value, null, 2);
function errorText(error: unknown) { return error instanceof Error ? error.message : String(error); }
function notice(message: Content) { setText($('notice-text'), message); $('notice').hidden = false; }
function announce(message: Content) { setText($('announcer'), message); }
function sessionFailure(error: unknown) { return error instanceof SessionAccessError || error instanceof SessionChangedError; }
function fail(error: unknown) { if (!sessionFailure(error)) notice(errorText(error)); }
const actions = new Map<string, () => unknown | Promise<unknown>>();
function bind(id: string, action: () => unknown | Promise<unknown>) {
  if (actions.has(id)) throw new Error(`Duplicate action: ${id}`);
  actions.set(id, action);
  $(id).addEventListener('click', () => { Promise.resolve().then(action).catch(fail); });
}
function button(label: Content, action: () => unknown | Promise<unknown>, className = 'button') {
  const element = node('button', className, label); element.type = 'button';
  element.addEventListener('click', () => { Promise.resolve().then(action).catch(fail); }); return element;
}
function iconButton(name: IconName, label: Content, action: () => unknown | Promise<unknown>) {
  const element = button('', action, 'icon-button'); element.append(icon(name));
  setAttribute(element, 'aria-label', label); setAttribute(element, 'data-tooltip', label); return element;
}
function setPane(pane: Pane) { panels.show(pane); }
bind('notice-close', () => { $('notice').hidden = true; });

const themeChoice = localStorage.getItem('verum.studio.theme') || 'dark';
function applyTheme(choice: string) {
  if (!['dark', 'light', 'system'].includes(choice)) choice = 'dark';
  const dark = choice === 'dark' || (choice === 'system' && matchMedia('(prefers-color-scheme: dark)').matches);
  document.documentElement.dataset.theme = dark ? 'dark' : 'light';
  localStorage.setItem('verum.studio.theme', choice);
  $('theme').replaceChildren(icon(choice === 'system' ? 'system' : choice === 'light' ? 'sun' : 'theme'));
  setAttribute($('theme'), 'data-tooltip', m('Theme: {theme}. Change color theme', { theme: m(choice as 'dark' | 'light' | 'system') }));
  setAttribute($('theme'), 'aria-label', m('Color theme: {theme}. Change theme', { theme: m(choice as 'dark' | 'light' | 'system') }));
  return dark;
}
applyTheme(themeChoice);
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => {
  if (localStorage.getItem('verum.studio.theme') === 'system') editor.theme(applyTheme('system'));
});

type FileRecord = { path: string; hash?: string };
type SourceFile = { path: string; source: string; hash: string };
let files: FileRecord[] = [];
let explorer: ReturnType<typeof installExplorer> | null = null;
let currentPath = 'experiment.vr';
const sourceModes = new Map<string, SourceMode>();
const libraryTab = () => isLibrarySource(currentPath);
const projectSource = () => !libraryTab() && currentPath.endsWith('.vr');
const sourceMode = (): SourceMode => sourceModes.get(currentPath) ?? 'source';
let savedSource: string | null = null;
let savedHash: string | null = null;
let currentHash: string | null = null;
let hashGeneration = 0;
let hashTimer = 0;
let receipts: Receipt[] = [];
let selectedReceipt: string | null = null;
let receiptNavigation = 0;
let isSaving = false;
let starting = false;
let switching = false;
let editVersion = 0;
const navigation = new NavigationHistory();
let currentSourceRevision = sourceRevision(STARTER);
const navigationRequests = new NavigationRequests();
let navigatingHistory = false;
const proofTargets = new ProofTargets();
const tabs = new TabManager<EditorSnapshot>(24);
const tacticDrafts = new TacticDrafts();
let cursorLine = 1;
let inspectTimer = 0;
const documentRevision = () => ({ path: currentPath, editVersion });
const editor = makeEditor($('editor'), STARTER, (source, mapPosition) => {
  tacticDrafts.forget(tabs.get(currentPath));
  const previous = currentSourceRevision; currentSourceRevision = sourceRevision(source);
  navigation.mapEdits(currentPath, previous, currentSourceRevision, mapPosition);
  editVersion++; updateDocumentState(); scheduleHash(); scheduleAnalysis(); scheduleInspectRefresh();
}, (line, column) => {
  cursorLine = line;
  setText($('cursor-position'), m('Ln {line}, Col {column}', { line, column }));
  if (!$('inspect-panel').hidden) scheduleInspectRefresh(180);
  if (isConnected() && projectSource()) {
    const head = editor.selection().head;
    const prev = head > 0 ? editor.source().charAt(head - 1) : '';
    if (prev === '(' || prev === ',') {
      void editor.refreshSignatureHelp();
    }
  }
});
const panels = installPanels(() => editor.view.requestMeasure());
explorer = installExplorer({ open: async path => { await openFile(path); }, review: reviewChanges, failure: fail, listed: (root, entries, directory) => {
  files = [...files.filter(file => parentPath(file.path) !== directory), ...entries.filter(entry => entry.kind === 'file')];
  setText($('workspace-root'), root); $('workspace-root').dataset.root = root;
} });
document.querySelector('.skip-link')?.addEventListener('click', event => { event.preventDefault(); setPane('editor'); editor.view.focus(); });
const scrolling = new WeakMap<HTMLElement, number>();
document.addEventListener('scroll', event => {
  if (!(event.target instanceof HTMLElement)) return;
  const target = event.target;
  window.clearTimeout(scrolling.get(target));
  target.dataset.scrolling = '';
  scrolling.set(target, window.setTimeout(() => { delete target.dataset.scrolling; scrolling.delete(target); }, 900));
}, { capture: true, passive: true });
function dirty() { return !libraryTab() && (savedSource === null || editor.fileSource() !== savedSource); }
function updateDocumentState() {
  $('execution-plan').hidden = true;
  const library = libraryPath(currentPath);
  setText($('current-path'), library ?? currentPath);
  setText($('agent-context'), library ?? currentPath);
  $('agent-context-info').hidden = !!library || !providers.get(selected.provider)?.capabilities?.workspaceContext;
  $('dirty-marker').hidden = !dirty();
  $<HTMLButtonElement>('save').disabled = isSaving || !dirty();
  $<HTMLButtonElement>('reload-source').disabled = savedHash === null || isSaving;
  setText($('source-status'), library ? m('Standard library · read-only') : currentHash ? m('{state} · {hash}', { state: m(dirty() ? 'Unsaved' : 'Saved'), hash: currentHash.slice(0, 10) }) : m('Calculating source revision…'));
  setAttribute($('source-status'), 'title', currentHash ? m('SHA-256 {hash}', { hash: currentHash }) : m('Source hashing in progress'));
  document.title = isConnected() ? `${dirty() ? '• ' : ''}${currentPath.split('/').pop()} · Verum Studio` : 'Verum Studio';
  tabs.setDirty(currentPath, dirty());
  renderTabs();
  explorer?.current(currentPath, dirty());
  updateNavigation();
  const verum = projectSource();
  $<HTMLSelectElement>('source-mode').disabled = !!library;
  $<HTMLButtonElement>('preview-run').disabled = !verum;
  for (const id of ['run', 'debug-run', 'check', 'prove']) $<HTMLButtonElement>(id).disabled = !verum || starting;
  $<HTMLButtonElement>('run-tests').disabled = starting;
  for (const id of ['run-settings', 'architecture-toggle', 'start-debugger', 'dbg-start']) $<HTMLButtonElement>(id).disabled = !verum;
  setText($('document-kind'), library ? 'SDK' : verum ? 'vr' : '·');
  setText($('document-language'), library ? 'Verum SDK' : verum ? sourceMode() === 'script' ? m('Verum script') : 'Verum' : m('Plain text'));
}
function scheduleHash() {
  const generation = ++hashGeneration;
  currentHash = null; updateDocumentState(); renderResults(); window.clearTimeout(hashTimer);
  hashTimer = window.setTimeout(() => {
    currentSourceRevision.digest().then(hash => {
      if (generation !== hashGeneration) return;
      currentHash = hash; updateDocumentState(); renderResults();
    }).catch(fail);
  }, 120);
}
function renderTabs() {
  const bar = $('editor-tabs');
  const openTabs = tabs.list();
  bar.replaceChildren();
  for (const entry of openTabs) {
    const tab = document.createElement('div');
    tab.className = 'editor-tab';
    tab.role = 'tab';
    tab.tabIndex = entry.path === currentPath ? 0 : -1;
    tab.setAttribute('aria-selected', String(entry.path === currentPath));
    const library = libraryPath(entry.path);
    tab.title = library ? `${t(m('Standard library · read-only'))} · ${library}` : entry.path;
    if (library) tab.append(node('span', 'library-badge', 'SDK'));
    const label = document.createElement('span');
    label.className = 'editor-tab-label';
    label.textContent = (library ?? entry.path).split('/').pop() || entry.path;
    tab.append(label);
    if (entry.dirty) {
      const dot = document.createElement('span');
      dot.className = 'editor-tab-dirty';
      dot.textContent = '●';
      dot.setAttribute('aria-label', t(m('Unsaved changes')));
      tab.append(dot);
    }
    const close = document.createElement('button');
    close.type = 'button';
    close.className = 'editor-tab-close';
    close.textContent = '×';
    close.setAttribute('aria-label', t(m('Close {path}', { path: entry.path })));
    close.addEventListener('click', event => {
      event.stopPropagation();
      void closeTab(entry.path).catch(fail);
    });
    tab.append(close);
    tab.addEventListener('click', () => {
      if (entry.path !== currentPath) void openFile(entry.path).catch(fail);
      else editor.view.focus();
    });
    bar.append(tab);
  }
}
function activateTab(path: string, snapshot: EditorSnapshot, saved: string | null, hash: string | null) {
  editVersion++;
  currentPath = path;
  savedSource = saved;
  savedHash = hash;
  $<HTMLSelectElement>('source-mode').value = sourceMode();
  editor.restoreSnapshot(snapshot);
  currentSourceRevision = sourceRevision(editor.source());
  scheduleHash(); scheduleAnalysis(); scheduleInspectRefresh(80); updateDocumentState();
  syncBreakpointsToEditor();
  if (!libraryTab()) explorer?.reveal(path).catch(fail);
  setPane('editor'); sourceView(); editor.view.focus();
}
async function closeTab(path: string) {
  const entry = tabs.get(path);
  if (!entry) return;
  const isActive = path === currentPath;
  const isDirty = isActive ? dirty() : entry.dirty;
  if (isDirty) {
    if (!isActive) await openFile(path);
    if (!(await mayReplace())) return;
  }
  const next = tabs.close(path);
  if (next && next !== currentPath) {
    const target = tabs.get(next);
    if (target?.snapshot) {
      activateTab(target.path, target.snapshot, target.savedSource, target.savedHash);
    } else if (target) {
      const file = await readEditorFile(target.path);
      loadDocument(file.path, file.source, file.hash);
    }
  } else {
    renderTabs();
  }
}
function loadDocument(path: string, source: string, hash: string | null) {
  if (hash !== null && lintReport?.files.some(file => file.path === path && file.source_hash !== hash)) {
    invalidateSavedLint([path]);
  }
  if (tabs.active && tabs.active !== path) {
    tabs.stashActive(editor.captureSnapshot(), dirty());
  }
  editVersion++;
  currentPath = path;
  savedSource = hash === null && !libraryTab() ? null : source; savedHash = hash;
  tacticDrafts.forget(tabs.open(path, savedSource, savedHash, savedSource === null));
  $<HTMLSelectElement>('source-mode').value = sourceMode();
  editor.document(path); editor.replace(source);
  currentSourceRevision = sourceRevision(editor.source());
  scheduleHash(); scheduleAnalysis(); scheduleInspectRefresh(80); updateDocumentState();
  if (!libraryTab()) explorer?.reveal(path).catch(fail);
  setPane('editor'); sourceView(); editor.view.focus();
}
async function refreshFiles() {
  await explorer!.refresh();
  connectionStatus(true);
}
function connectionStatus(connected: boolean) {
  $('connection').classList.toggle('online', connected);
  $('connection').replaceChildren(node('span', 'status-dot'), node('span', '', connected ? m('Connected') : m('Disconnected')));
  if (connected) delete $('settings').dataset.attention;
  else $('settings').dataset.attention = 'true';
}
async function reviewChanges(change: GitChange) {
  const content = node('div', 'change-review');
  content.append(node('p', 'muted', m('Git compares saved files. Unsaved editor changes are separate.')));
  if (change.original_path) content.append(node('p', 'result-meta', `${change.original_path} → ${change.path}`));
  const tabs = node('div', 'change-review-tabs'), patch = node('pre', 'git-patch'); content.append(tabs, patch);
  let generation = 0;
  async function show(side: 'index' | 'worktree') {
    const revision = ++generation; setText(patch, m('Loading changes…'));
    for (const tab of tabs.querySelectorAll('button')) tab.setAttribute('aria-pressed', String(tab.dataset.side === side));
    try {
      if (change.index === '?' && change.worktree === '?') {
        const file = await api<SourceFile>('document.read', { path: change.path });
        if (generation === revision) setText(patch, file.source);
      } else {
        const result = await api<{ patch: string }>('workspace.diff', { path: change.path, side });
        if (generation === revision) setText(patch, result.patch || m('No patch on this side. Refresh if the file changed.'));
      }
    } catch (error) { if (generation === revision) setText(patch, errorText(error)); }
  }
  for (const [side, label] of [['index', m('Staged')], ['worktree', m('Working tree')]] as const) {
    const tab = button(label, () => show(side), 'quiet-button'); tab.dataset.side = side;
    tab.disabled = change.index === '?' ? side === 'index' : change[side] === ' '; tabs.append(tab);
  }
  const stageBtn = button(m('Stage file'), async () => {
    await api('workspace.git_stage', { path: change.path });
    await refreshFiles();
    announce(m('Staged {path}', { path: change.path }));
    void show('index');
  }, 'quiet-button');
  const unstageBtn = button(m('Unstage file'), async () => {
    await api('workspace.git_unstage', { path: change.path });
    await refreshFiles();
    announce(m('Unstaged {path}', { path: change.path }));
    void show('worktree');
  }, 'quiet-button');
  tabs.append(stageBtn, unstageBtn);
  if (change.index === '?') content.prepend(node('p', 'muted', m('Untracked file · complete saved content')));
  void show(change.index !== ' ' && change.index !== '?' ? 'index' : 'worktree');
  await dialog(m('Changes · {path}', { path: change.path }), content, [{ value: 'close', label: m('Done'), primary: true }]);
  ++generation;
}
type Choice = { value: string; label: Content; primary?: boolean };
const presentDialog = dialogPresenter($<HTMLDialogElement>('dialog'), isConnected);
function dialog(title: Content, content: HTMLElement, choices: Choice[]): Promise<string> {
  return presentDialog(() => {
    setText($('dialog-title'), title); $('dialog-body').replaceChildren(content); $('dialog-actions').replaceChildren();
    for (const choice of choices) {
      const item = node('button', `button${choice.primary ? ' primary' : ''}`, choice.label);
      item.value = choice.value; item.type = 'submit'; $('dialog-actions').append(item);
    }
  });
}
async function mayReplace() {
  if (!dirty()) return true;
  const choice = await dialog(m('Keep your current experiment?'), node('p', '', m('{path} has unsaved changes. Save them before opening another source, or discard them explicitly.', { path: currentPath })), [
    { value: 'cancel', label: m('Cancel') }, { value: 'discard', label: m('Discard changes') }, { value: 'save', label: m('Save and continue'), primary: true },
  ]);
  if (choice === 'save') { await save(); return !dirty(); }
  return choice === 'discard';
}
function sourceBookmark(): SourceBookmark {
  // Background hashing releases captured source while preserving failures for awaiters.
  void currentSourceRevision.digest().catch(fail);
  const viewport = { top: editor.view.scrollDOM.scrollTop, left: editor.view.scrollDOM.scrollLeft };
  return { path: currentPath, revision: currentSourceRevision, ...editor.selection(), viewport };
}
function updateNavigation() {
  $<HTMLButtonElement>('navigate-back').disabled = navigatingHistory || switching || !navigation.back;
  $<HTMLButtonElement>('navigate-forward').disabled = navigatingHistory || switching || !navigation.forward;
}
function rememberNavigation(origin: SourceBookmark) { navigation.record(origin, sourceBookmark()); updateNavigation(); }
async function readEditorFile(path: string) {
  if (isLibrarySource(path)) return { path, source: await librarySource(path), hash: null };
  return api<SourceFile>('document.read', { path });
}
type Arrival = { accept: (source: string) => boolean; preview?: DocumentRevision };
async function openFile(path: string, track = true, ticket?: number, arrival?: Arrival): Promise<boolean> {
  const generation = ticket ?? navigationRequests.begin(switching || navigatingHistory);
  if (generation === null || !navigationRequests.current(generation)) return false;
  if (path === currentPath && (savedHash !== null || libraryTab())) { setPane('editor'); return true; }
  if (switching) return false;
  const origin = sourceBookmark(); switching = true; updateNavigation();
  try {
    // Explicit navigation can leave the initial editor before the first
    // workspace file has become a tab. Preserve that draft for Back, without
    // making it a second tab on automatic workspace startup.
    if (!tabs.active && currentPath !== path) tabs.open(currentPath, savedSource, savedHash, dirty());
    const existingTab = tabs.get(path);
    if (existingTab?.snapshot) {
      if (arrival && !arrival.accept(existingTab.snapshot.state.doc.toString())) return false;
      tabs.stashActive(editor.captureSnapshot(), dirty());
      tabs.open(path, existingTab.savedSource, existingTab.savedHash, existingTab.dirty);
      activateTab(path, existingTab.snapshot, existingTab.savedSource, existingTab.savedHash);
      if (track) rememberNavigation(origin);
      return true;
    }
    const result = await replaceDocument(async () => {
      // A versioned SDK source is immutable. Workspace files, by contrast,
      // can change on disk while the preview is open and need a fresh read.
      const file = arrival?.preview?.path === path && isLibrarySource(path)
        ? { path, source: arrival.preview.source, hash: null } : await readEditorFile(path);
      if (!navigationRequests.current(generation) || file.path !== path) return null;
      return !arrival || arrival.accept(file.source.replace(/\r\n?/g, '\n')) ? file : null;
    });
    if (result !== 'applied' || !navigationRequests.current(generation)) return false;
    if (track) rememberNavigation(origin);
    return true;
  } finally { switching = false; updateNavigation(); }
}
async function traverseNavigation(direction: -1 | 1) {
  if (navigatingHistory || switching) return;
  const step = navigation.plan(direction, sourceBookmark());
  if (!step) return;
  const generation = navigationRequests.begin(false)!; navigatingHistory = true; updateNavigation();
  try {
    if (step.target.path !== currentPath && !(await openFile(step.target.path, false, generation))) return;
    if (!navigationRequests.current(generation)) return;
    const revision = currentSourceRevision, selection = editor.selection();
    const [expected, actual] = await Promise.all([step.target.revision.digest(), revision.digest()]);
    if (!navigationRequests.current(generation) || revision !== currentSourceRevision
      || selection.anchor !== editor.selection().anchor || selection.head !== editor.selection().head) return;
    sourceView(); setPane('editor');
    if (expected !== actual) {
      notice(m('The file changed since this location was recorded. Its current source is open; the old selection was not applied.'));
    } else editor.restoreSelection(step.target.anchor, step.target.head, step.target.viewport);
    navigation.complete(step, sourceBookmark());
  } finally { navigatingHistory = false; updateNavigation(); }
}
bind('navigate-back', () => traverseNavigation(-1));
bind('navigate-forward', () => traverseNavigation(1));
async function replaceDocument(prepare: () => Promise<{ path: string; source: string; hash: string | null } | null>) {
  const result = await replaceDocumentRevision(documentRevision(), documentRevision, prepare,
    file => loadDocument(file.path, file.source, file.hash));
  if (result === 'stale') announce(m('Your draft changed while loading. It has been kept; try opening the file again.'));
  return result;
}
async function save() {
  if (isSaving || !dirty()) return;
  const source = editor.fileSource(), path = currentPath, expected_hash = savedHash;
  isSaving = true; updateDocumentState();
  try {
    const result = await api<SourceFile>('document.write', { path, source, expected_hash });
    invalidateSavedLint([path]);
    // Saving is versioned: typing while the request is in flight stays unsaved.
    if (path === currentPath) { savedSource = result.source; savedHash = result.hash; tabs.markSaved(path, result.source, result.hash); updateDocumentState(); }
    await refreshFiles(); announce(m('Saved {path}', { path }));
  } finally { isSaving = false; updateDocumentState(); }
}
async function reloadSource() {
  if (switching || savedHash === null) return; switching = true;
  try { await replaceDocument(async () => {
    const path = currentPath;
    const file = await api<SourceFile>('document.read', { path });
    if (dirty()) {
      const content = node('div', 'source-review');
      content.append(node('p', '', m('Compare your draft with the saved source. Replacing the editor discards this draft; copy it first if you want to preserve both versions.')), button(m('Copy editor draft'), async () => { await navigator.clipboard.writeText(editor.source()); announce(m('Editor draft copied')); }, 'quiet-button'));
      content.append(node('span', 'approval-source-label', m('Current editor draft')), node('pre', '', editor.source()), node('span', 'approval-source-label', m('Saved file')), node('pre', '', file.source));
      if (await dialog(m('Review saved source'), content, [{ value: 'cancel', label: m('Keep editor draft') }, { value: 'reload', label: m('Replace with saved source'), primary: true }]) !== 'reload') return null;
    }
    return file;
  });
  } finally { switching = false; }
}
async function newDocument(source = '', suggestion = 'experiment.vr') {
  if (switching) return; switching = true;
  try { const replaced = await replaceDocument(async () => {
    if (!(await mayReplace())) return null;
    const content = node('div'); content.append(node('p', '', m('Create a Verum source file in this workspace. Existing directories are supported.')));
    const label = node('label', '', m('File path')); const field = node('input'); field.value = suggestion; field.autocomplete = 'off'; field.spellcheck = false;
    label.append(field); content.append(label);
    if (await dialog(m('New experiment'), content, [{ value: 'cancel', label: m('Cancel') }, { value: 'create', label: m('Create draft'), primary: true }]) !== 'create') return null;
    const path = relativeVerumPath(field.value);
    if (!path) throw new Error(t(m('Use a relative .vr path without hidden traversal, for example experiment.vr.')));
    if (files.some(file => file.path === path)) throw new Error(t(m('{path} already exists. Open it from the explorer or choose a different name.', { path })));
    return { path, source, hash: null };
  });
    if (replaced === 'applied' && source === IDENTITY) {
      proofTargets.select(languageRevision(), { profile: 'verum-source-pi-id/1', declaration: '' });
      renderProofTargets(); openExecutionSettings();
    }
  } finally { switching = false; }
}
bind('save', save); bind('refresh-files', refreshFiles); bind('new-file', () => newDocument());
let analysisGeneration = 0;
let analysisTimer = 0, analysisBusy = false, analysisPending = false;
const languageRevision = (): DocumentRevision => ({ path: currentPath, source: editor.source(), source_mode: sourceMode() });
function sourceView() {
  $('architecture').hidden = true; $('editor').hidden = false;
  setAttribute($('architecture-toggle'), 'aria-label', m('Source architecture')); $('architecture-toggle').setAttribute('aria-expanded', 'false');
  setAttribute($('architecture-toggle'), 'data-tooltip', m('Source architecture'));
  editor.view.requestMeasure();
}
function navigateEditor(action: () => unknown) {
  const origin = sourceBookmark(); navigationRequests.invalidate(); action(); rememberNavigation(origin);
}
function showRange(range: Range, origin = sourceBookmark()) {
  navigationRequests.invalidate(); sourceView(); setPane('editor'); editor.select(range); rememberNavigation(origin);
}
async function peekDefinition(locations: SourceLocation[], current: () => boolean) {
  let chosen: { target: SourceLocation; preview: DocumentRevision } | undefined;
  const peek = definitionPeek(document, locations, {
    root: $('workspace-root').dataset.root || '',
    async read(path) {
      if (path === currentPath) return languageRevision();
      const source = tabs.get(path)?.snapshot?.state.doc.toString()
        ?? (await readEditorFile(path)).source.replace(/\r\n?/g, '\n');
      return { path, source, source_mode: sourceModes.get(path) ?? 'source' };
    },
    async documentation(revision, position) {
      // A preview can be the only reader of a closed workspace file. Never
      // turn that disk snapshot into a persistent language-server overlay.
      const method = isLibrarySource(revision.path) ? 'textDocument/hover' : 'peek';
      const reply = await languageRequest<{contents: unknown} | null>(revision, method, position);
      return reply.result?.contents;
    },
    open(target, preview) {
      chosen = { target, preview };
      $<HTMLDialogElement>('dialog').close('open');
    },
  });
  try {
    const choice = await dialog(locations.length > 1 ? m('Choose a definition') : m('Peek definition'),
      peek.panel, [{ value: 'cancel', label: m('Close') }]);
    if (!current()) return;
    if (choice === 'open' && chosen) {
      await navigateDefinition(chosen.target, undefined, undefined, { preview: chosen.preview, current });
    } else editor.view.focus();
  } finally { peek.dispose(); }
}
async function navigateDefinition(location: SourceLocation, expectedProject?: string, expectedSourceHash?: string,
  lookup?: { preview?: DocumentRevision; current?: () => boolean }) {
  const { preview, current } = lookup ?? {};
  const relative = definitionPath(location.uri, $('workspace-root').dataset.root || '');
  if (relative === null) throw new Error(t(m('Definition is outside this workspace.')));
  const generation = navigationRequests.begin(switching || navigatingHistory);
  if (generation === null) return;
  const origin = sourceBookmark(), crossedFile = relative !== currentPath;
  const accept = (source: string) => {
    if (current && !current()) return false;
    if (preview && (preview.path !== relative || preview.source !== source)) {
      throw new Error(t(m('The source changed. Request the definition again.')));
    }
    definitionSpan(source, location.range);
    return true;
  };
  if (crossedFile) {
    if (!(await openFile(relative, false, generation, { accept, preview }))) return;
  } else if (!accept(editor.source())) return;
  if (!navigationRequests.current(generation) || relative !== currentPath) return;
  const arrival = sourceBookmark();
  if (crossedFile) rememberNavigation(origin);
  if (!libraryTab() && (expectedProject || expectedSourceHash)) {
    const revision = languageRevision();
    const reply = await languageRequest<Analysis>(revision);
    if (!navigationRequests.current(generation) || !sameRevision(revision, languageRevision())
      || arrival.anchor !== editor.selection().anchor || arrival.head !== editor.selection().head) return;
    if ((expectedProject && reply.result.project_revision !== expectedProject)
      || (expectedSourceHash && reply.result.source_hash !== expectedSourceHash)) {
      throw new Error(t(m('The project changed. Refresh the topology before navigating.')));
    }
  }
  if (crossedFile) {
    navigationRequests.invalidate(); sourceView(); setPane('editor'); editor.select(location.range);
    navigation.reviseCurrent(arrival, sourceBookmark()); updateNavigation();
  } else showRange(location.range, origin);
}
let explainRequest = 0;
async function explainDiagnostic(code: string) {
  const modal = $<HTMLDialogElement>('explain-dialog');
  const title = $('explain-title');
  const body = $('explain-body');
  const request = ++explainRequest;
  setText(title, code);
  body.replaceChildren(node('p', 'muted', m('Loading explanation for {code}…', { code })));
  if (!modal.open) modal.showModal();
  $('explain-close').focus();
  try {
    const explanation = await api<DiagnosticExplanation>('diagnostic.explain', { code });
    if (request !== explainRequest) return;
    setText(title, explanation.title ? `${explanation.code} · ${explanation.title}` : explanation.code);
    body.replaceChildren(renderDiagnosticExplanation(document, explanation));
  } catch (error) {
    if (request !== explainRequest) return;
    if (modal.open) modal.close();
    fail(error);
  }
}

editor.connectLanguage({
  revision: languageRevision,
  workspaceRoot: () => $('workspace-root').dataset.root || '',
  failure: fail,
  navigate: (location, current) => navigateDefinition(location, undefined, undefined, { current }),
  peek: peekDefinition,
  explain: code => { void explainDiagnostic(code); },
});
bind('architecture-toggle', async () => {
  if (!$('architecture').hidden) { sourceView(); return; }
  $('architecture').hidden = false; $('editor').hidden = true;
  setAttribute($('architecture-toggle'), 'aria-label', m('Return to source')); $('architecture-toggle').setAttribute('aria-expanded', 'true');
  setAttribute($('architecture-toggle'), 'data-tooltip', m('Return to source'));
  showArchitecture();
  await inspectProject();
});
let projectRequest = 0;
let currentAnalysis: Analysis | null = null;
let architectureRendered = false;
function replaceAnalysis(next: Analysis | null) {
  currentAnalysis = next;
  architectureRendered = false;
  $('architecture-content').replaceChildren();
}
let lastProject: { root: string; analysis: ProjectAnalysis } | null = null;

function selectedProjectDocument(snapshot: Analysis) {
  if (!lastProject || !snapshot.project_revision || lastProject.analysis.project_revision !== snapshot.project_revision) return;
  const { analysis, root } = lastProject;
  return analysis.documents.find(doc => doc.project_revision === snapshot.project_revision &&
    doc.source_hash === snapshot.source_hash && workspaceFilePath(doc.uri, root) === currentPath);
}

function moduleName(path: string) {
  const name = node('code', 'module-name');
  const parts = path.split('.');
  for (const part of parts.slice(0, -1)) name.append(node('span', 'module-qualifier', part + '.'), document.createElement('wbr'));
  name.append(document.createTextNode(parts.at(-1) ?? path));
  return name;
}

function drawTopology() {
  const view = $('module-topology');
  view.replaceChildren();
  if (!lastProject || !currentAnalysis || $('architecture').hidden) return;
  const { root, analysis } = lastProject;
  const selected = selectedProjectDocument(currentAnalysis);
  const graph = selected ? moduleNeighborhood(analysis, selected.uri, currentAnalysis.source_hash) : null;
  if (!graph) {
    view.append(node('p', 'muted', m('No matching project topology for this revision.')));
    return;
  }
  const lanes = node('div', 'topology-lanes');
  function lane(label: Content, links: Map<string, ImportSite[]>) {
    const group = node('section', 'topology-lane');
    group.append(node('h4', '', label));
    if (!links.size) group.append(node('p', 'muted', m('No resolved imports in this snapshot.')));
    for (const [module, sites] of [...links].sort(([a], [b]) => a.localeCompare(b))) {
      const branch = node('details', 'topology-edge');
      const title = node('summary');
      title.append(icon('chevronRight'), moduleName(module), node('span', 'topology-count', String(sites.reduce((n, site) => n + site.names.length, 0))));
      branch.append(title);
      branch.addEventListener('toggle', () => {
        if (!branch.open || branch.childElementCount > 1) return;
        for (const site of sites) {
          const detail = node('div', 'topology-detail');
          detail.append(button(site.source, () => navigateDefinition(site.location, analysis.project_revision, site.origin.source_hash), 'topology-site'));
          for (const binding of site.names) {
            const target = binding.definition;
            const entry = target && definitionPath(target.uri, root) !== null
              ? button(binding.name, () => navigateDefinition(target, analysis.project_revision), 'declaration-name')
              : node('code', '', binding.name);
            detail.append(entry);
          }
          branch.append(detail);
        }
      });
      group.append(branch);
    }
    return group;
  }
  const center = node('div', 'topology-subject');
  center.append(icon('structure'), node('span', 'muted', m('Selected module')), moduleName(graph.owner));
  lanes.append(lane(m('Imported by'), graph.incoming), lane(m('Imports from'), graph.outgoing));
  const boundary = topologyCoverage(graph.coverage, {
    indexed: graph.indexed, analyzed: graph.analyzed, chevron: icon('chevronRight'),
    sourcePath: origin => definitionPath(origin.uri, root),
    navigate: ({ origin, location }) => navigateDefinition(location ?? {
      uri: origin.uri, range: { start: { line: 0, character: 0 }, end: { line: 0, character: 0 } },
    }, analysis.project_revision, origin.source_hash),
    failure: fail,
  });
  view.append(center, boundary, lanes);
  if (graph.dependents) {
    const indirect = [...graph.dependents].filter(([, link]) => link.distance > 1)
      .sort(([a, x], [b, y]) => x.distance - y.distance || a.localeCompare(b));
    const section = node('details', 'topology-edge topology-dependents');
    const title = node('summary');
    title.append(icon('chevronRight'), node('span', '', m('Indirect import dependents')),
      node('span', 'topology-count', String(indirect.length)));
    section.append(title);
    section.addEventListener('toggle', () => {
      if (!section.open || section.childElementCount > 1) return;
      section.append(node('p', 'topology-coverage', m('One shortest resolved import path per module. Import reachability does not prove behavioral impact; unresolved imports and unindexed sources can hide other paths.')));
      if (!indirect.length) section.append(node('p', 'muted', m('No indirect dependents in this snapshot.')));
      for (const [module, link] of indirect) {
        const branch = node('details', 'topology-edge');
        const heading = node('summary');
        heading.append(icon('chevronRight'), moduleName(module),
          node('span', 'topology-distance', m('{count} imports', { count: link.distance })));
        branch.append(heading);
        branch.addEventListener('toggle', () => {
          if (!branch.open || branch.childElementCount > 1) return;
          const path = node('ol', 'topology-path');
          for (const edge of importDependencyPath(graph.dependents!, module)) {
            const step = node('li');
            const from = node('div', 'topology-path-edge');
            from.append(moduleName(edge.importer), node('span', 'muted', '→'), moduleName(edge.provider));
            step.append(from, button(edge.source, () => navigateDefinition(edge.location, analysis.project_revision, edge.origin.source_hash), 'topology-site'));
            path.append(step);
          }
          branch.append(path);
        });
        section.append(branch);
      }
    });
    view.append(section);
  }
  function failureRow(site: ImportSite, reason?: string) {
    const row = node('div', 'topology-detail');
    const entry = definitionPath(site.location.uri, root) === null
      ? node('code', 'topology-site', site.source)
      : button(site.source, () => navigateDefinition(site.location, analysis.project_revision, site.origin.source_hash), 'topology-site');
    row.append(entry, node('span', 'muted', reason || m('Resolution unavailable')));
    return row;
  }
  if (graph.gaps.length) {
    const gaps = node('details', 'topology-gaps');
    const summary = node('summary');
    summary.append(icon('chevronRight'), node('span', '', m('Unresolved imports in this module')), node('span', 'topology-count', String(graph.gaps.length)));
    gaps.append(summary, ...graph.gaps.map(({ site, reason }) => failureRow(site, reason)));
    view.append(gaps);
  }
}
async function inspectProject() {
  const request = ++projectRequest;
  const list = $('project-content');
  list.setAttribute('aria-busy', 'true');
  try {
    const limit = 128;
    const project = await api<{ workspace: SourcePage; analysis: ProjectAnalysis }>('project.inspect', { limit });
    if (request !== projectRequest) return;
    lastProject = { root: project.workspace.root, analysis: project.analysis }; drawTopology();
    const index = projectSourceIndex(project.workspace.root, project.analysis.sources ?? [], project.analysis.documents);
    function appendPage(page: SourcePage, previous?: HTMLButtonElement) {
      const rows = document.createDocumentFragment();
      for (const file of page.files) {
        const digest = index.get(file.path);
        const status = digest === undefined ? m('Not analyzed') : digest === null ? m('Indexed source') : digest.slice(0, 10);
        const entry = button('', () => openFile(file.path), 'project-file');
        entry.append(node('span', '', file.path), node('span', 'muted', status));
        rows.append(entry);
      }
      const first = rows.firstElementChild as HTMLButtonElement | null;
      const after = page.next;
      if (after) {
        const more = button(m('Load more source files'), async () => {
          if (more.getAttribute('aria-busy') === 'true') return;
          more.setAttribute('aria-busy', 'true');
          try {
            const next = await continueSourcePage(page, cursor => api<SourcePage>('workspace.list', { after: cursor, limit }),
              () => request === projectRequest);
            if (next) appendPage(next, more);
          } finally { more.removeAttribute('aria-busy'); }
        });
        rows.append(more);
      }
      if (previous) {
        const focused = previous === document.activeElement;
        const target = first ?? previous.previousElementSibling;
        previous.replaceWith(rows);
        if (focused && target instanceof HTMLButtonElement) target.focus({ preventScroll: true });
      } else list.append(rows);
    }
    list.replaceChildren(...(project.analysis.issues ?? []).map(issue => node('p', 'muted', issue)));
    appendPage(project.workspace);
  } finally {
    if (request === projectRequest) list.removeAttribute('aria-busy');
  }
}
bind('project-refresh', async () => { scheduleAnalysis(); await inspectProject(); });
// The first keyboard interaction can focus a newly opened browser window.
// Only returning from another window can invalidate an already displayed project.
let leftWindow = false;
window.addEventListener('blur', event => { if (event.target === window) leftWindow = true; });
window.addEventListener('focus', event => {
  if (event.target !== window || !leftWindow) return;
  leftWindow = false;
  if (isConnected() && projectSource() && !analysisBusy && !analysisPending) void analyzeSource();
});
type ResultTab = 'operations' | 'diagnostics' | 'debug' | 'inspect' | 'search';
const RESULT_TABS: readonly { id: ResultTab; tabId: string; panelId: string }[] = [
  { id: 'operations', tabId: 'operations-tab', panelId: 'operations-panel' },
  { id: 'diagnostics', tabId: 'diagnostics-tab', panelId: 'diagnostics-panel' },
  { id: 'debug', tabId: 'debug-tab', panelId: 'debug-panel' },
  { id: 'inspect', tabId: 'inspect-tab', panelId: 'inspect-panel' },
  { id: 'search', tabId: 'search-tab', panelId: 'search-panel' },
];
function showResultTab(tab: ResultTab) {
  const focused = document.activeElement;
  const moveFocus = RESULT_TABS.some(entry => entry.id !== tab &&
    (focused === $(entry.tabId) || $(entry.panelId).contains(focused)));
  for (const entry of RESULT_TABS) {
    const selected = entry.id === tab;
    $(entry.panelId).hidden = !selected;
    $(entry.tabId).setAttribute('aria-selected', String(selected));
    $(entry.tabId).tabIndex = selected ? 0 : -1;
  }
  panels.revealResultTab(moveFocus);
  renderResultSummary();
  if (tab === 'inspect') void refreshInspectPanels().catch(fail);
}
function resultView(diagnostics: boolean) {
  showResultTab(diagnostics ? 'diagnostics' : 'operations');
}
for (const entry of RESULT_TABS) {
  bind(entry.tabId, () => showResultTab(entry.id));
  $(entry.tabId).addEventListener('keydown', event => {
    if (!isControlKey(event) || !['ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(event.key)) return;
    event.preventDefault();
    const index = RESULT_TABS.findIndex(item => item.id === entry.id);
    const nextIndex = event.key === 'Home'
      ? 0
      : event.key === 'End'
        ? RESULT_TABS.length - 1
        : (index + (event.key === 'ArrowRight' ? 1 : -1) + RESULT_TABS.length) % RESULT_TABS.length;
    const next = RESULT_TABS[nextIndex];
    showResultTab(next.id);
  });
}
const lintScope = $<HTMLSelectElement>('diagnostics-scope');
let lintReport: LintReport | null = null, lintLimit = 60;
let lintRun: { stale: boolean } | null = null;
const lintFilters = diagnosticFilterControls($('lint-filters'), () => { lintLimit = 60; renderLint(); });
const reportActions = { iconButton, notice, announce };
const lintSelection = visibleDiagnosticActions($('lint-filters'), 'lint-copy-visible', reportActions);
const moduleFilters = moduleDiagnosticFilters($('diagnostic-filters'), $('diagnostic-status'), reportActions);
let fileCount = '…', lintCount = '…';
function updateFindingCount(count = fileCount) {
  fileCount = count;
  setText($('diagnostics-count'), lintScope.value === 'project' ? lintCount : fileCount);
  if (!$('diagnostics-panel').hidden) renderResultSummary();
}
function showDiagnosticScope(project: boolean) {
  lintScope.value = project ? 'project' : 'file';
  moduleFilters.setProjectScope(project);
  $('file-findings').hidden = project; $('project-findings').hidden = !project;
  $('inspect-project').hidden = !project; lintSelection.setActive(project);
  updateFindingCount();
}
async function reviewEdits(title: Content, path: string, message: Content, source: string,
  changes: NonNullable<ReturnType<typeof textEditChanges>>) {
  const preview = node('div', 'lint-preview');
  preview.append(node('code', 'muted', path), node('p', '', message));
  for (const change of changes) {
    const fragment = node('div', 'lint-patch');
    const start = positionAt(source, change.from);
    fragment.append(node('code', 'muted', String(start.line + 1) + ':' + String(start.character + 1)));
    if (change.to > change.from) {
      const remove = node('pre', 'lint-remove', source.slice(change.from, change.to));
      setAttribute(remove, 'aria-label', m('Removed text')); fragment.append(remove);
    }
    if (change.insert) {
      const add = node('pre', 'lint-add', change.insert);
      setAttribute(add, 'aria-label', m('Inserted text')); fragment.append(add);
    }
    preview.append(fragment);
  }
  return await dialog(title, preview, [{ value: 'cancel', label: m('Cancel') },
    { value: 'apply', label: m('Apply to editor'), primary: true }]) === 'apply';
}
async function openFinding(file: LintFile, finding: LintFinding | null, review = false) {
  if (!isConnected() || lintRun || lintScope.value !== 'project' || !lintReport?.files.includes(file)) return;
  if (!(await openFile(file.path))) return;
  const revision = documentRevision(), source = editor.source();
  const current = () => isConnected() && sameDocumentRevision(revision, documentRevision());
  const stale = () => new Error(t(m('Source changed since inspection. Run project lint again.')));
  if (await sha256(editor.fileSource()) !== file.source_hash || !current()) throw stale();
  if (finding?.position) showRange({ start: finding.position, end: finding.position });
  if (!review || !finding) return;
  const changes = textEditChanges(source, finding.edits);
  if (!changes?.length) throw new Error(t(m('Invalid lint edit range')));
  if (!await reviewEdits(finding.rule, file.path, finding.message, source, changes)) return;
  if (!current() || editor.source() !== source) throw stale();
  editor.applyLintFix(changes);
}
function setLintReport(report: LintReport | null) {
  lintSelection.clear();
  lintReport = report;
  lintLimit = 60;
  lintCoverage($<HTMLDetailsElement>('lint-unparsed'), report,
    file => button(file.path, () => openFinding(file, null), 'diagnostic-related'));
  if (!report) $('lint-results').replaceChildren();
}
// Track confirmed writes and saved hash changes. Generic files_changed
// notifications can also be emitted for opening or staging unchanged files.
function invalidateSavedLint(paths: string[]) {
  if (!lintReport && !lintRun) return;
  if (!paths.some(path => path.endsWith('.vr') || ['verum.toml', 'Verum.toml'].includes(fileName(path)))) return;
  // Concurrent inspections share a child. Keep refresh disabled until an
  // older scan has drained, and discard both its successes and failures.
  if (lintRun) lintRun.stale = true;
  setLintReport(null);
  lintCount = '—'; updateFindingCount();
  setText($('lint-summary'), m('Source changed since inspection. Run project lint again.'));
}
function renderLint() {
  const report = lintReport;
  if (!report) return;
  const page = lintPage(report, lintFilters.query.value, lintLimit, Number(lintFilters.severity.value));
  lintCount = page.count; updateFindingCount();
  setText($('lint-summary'), page.summary);
  const list = $('lint-results'); list.replaceChildren();
  const entries: HTMLButtonElement[] = [];
  for (const { file, findings } of page.groups) {
    const group = node('section', 'lint-file'), heading = node('h3', '', file.path);
    group.append(heading);
    for (const finding of findings) {
      const entry = button('', () => openFinding(file, finding), 'diagnostic-item');
      entries.push(entry);
      const level = lintLevel(finding);
      const marker = node('span', 'diagnostic-marker lint-severity severity-' + level, m(diagnosticLevels[level - 1]));
      const description = node('span', 'diagnostic-message');
      if (finding) description.append(node('code', 'lint-rule', finding.rule));
      description.append(node('span', '', lintMessage(finding)));
      entry.append(marker, description);
      if (finding?.position) entry.append(node('span', 'muted', diagnosticPosition(finding.position)));
      group.append(lintRow(entry, finding, entries.length, () =>
        iconButton('changes', m('Review suggested edit'), () => openFinding(file, finding, true))));
    }
    list.append(group);
  }
  if (page.empty) list.append(node('p', 'muted', page.empty));
  if (page.matched > page.shown) list.append(button(m('Show more findings'), () => { lintLimit += 60; renderLint(); }));
  lintSelection.show(entries, () => isConnected() && !lintRun && lintReport === report && lintScope.value === 'project',
    () => lintReports(page, $('workspace-root').dataset.root || ''));
}
async function inspectProjectLint() {
  showDiagnosticScope(true); resultView(true); setPane('results');
  if (lintRun) return;
  const run = { stale: false };
  lintRun = run;
  setLintReport(null);
  lintCount = '…'; updateFindingCount();
  const refresh = $<HTMLButtonElement>('inspect-project'); refresh.disabled = true;
  setText($('lint-summary'), m('Inspecting saved sources…'));
  try {
    const report = await api<LintReport>('workspace.lint');
    if (run !== lintRun || run.stale) return;
    setLintReport(report); renderLint();
  } catch (error) {
    if (run === lintRun && !run.stale && !sessionFailure(error)) {
      lintCount = '—'; updateFindingCount(); setText($('lint-summary'), errorText(error));
    }
  } finally { if (run === lintRun) { lintRun = null; refresh.disabled = false; } }
}
bind('inspect-project', inspectProjectLint);
lintScope.addEventListener('change', () => {
  const project = lintScope.value === 'project'; showDiagnosticScope(project);
  if (project && !lintReport) void inspectProjectLint().catch(fail);
});
document.addEventListener('studio:language', renderLint);
bind('language-status', () => { showDiagnosticScope(false); resultView(true); setPane('results'); });
function scheduleAnalysis() {
  ++analysisGeneration; replaceAnalysis(null); moduleFilters.invalidate(); $('module-topology').replaceChildren();
  proofTargets.begin(languageRevision()); renderProofTargets();
  window.clearTimeout(analysisTimer);
  editor.clearDiagnostics();
  $('analysis-scope').replaceChildren();
  if (!projectSource()) {
    analysisPending = false;
    editor.setInlayHints([]);
    editor.setSemanticTokens([]);
    editor.setFoldingRanges([]);
    const status = libraryTab() ? m('Standard library · read-only') : m('Plain text · no Verum analysis');
    if (libraryTab()) void refreshEditorDecorations(languageRevision(), analysisGeneration);
    setText($('language-status'), status);
    updateFindingCount('0');
    $('diagnostics-list').replaceChildren(node('p', 'muted', status));
    closeSettings(); return;
  }
  setText($('language-status'), m('Analyzing…'));
  updateFindingCount('…');
  $('diagnostics-list').replaceChildren(node('p', 'muted', m('Waiting for current source analysis…')));
  $('architecture-content').replaceChildren(node('p', 'muted', m('Waiting for current source analysis…')));
  analysisPending = true; analysisTimer = window.setTimeout(analyzeSource, 100);
}
async function analyzeSource() {
  if (analysisBusy || !isConnected() || !projectSource()) return;
  analysisBusy = true; analysisPending = false;
  const revision = languageRevision(), generation = analysisGeneration;
  try {
    const reply = await languageRequest<Analysis>(revision);
    if (generation !== analysisGeneration || !sameRevision(revision, languageRevision())) return;
    const next = reply.result;
    // Revalidating an unchanged project must preserve keyboard focus, the
    // editor selection and expanded findings. Source edits clear currentAnalysis.
    if (!currentAnalysis || !next.project_revision ||
        next.project_revision !== currentAnalysis.project_revision ||
        next.source_hash !== currentAnalysis.source_hash || next.analysis_scope !== currentAnalysis.analysis_scope ||
        next.library_metadata?.sha256 !== currentAnalysis.library_metadata?.sha256) renderAnalysis(next);
    void refreshEditorDecorations(revision, generation, reply);
  } catch (error) {
    if (generation === analysisGeneration && sameRevision(revision, languageRevision())) {
      replaceAnalysis(null); moduleFilters.invalidate(); editor.clearDiagnostics();
      proofTargets.begin(revision); renderProofTargets();
      $('module-topology').replaceChildren(); $('analysis-scope').replaceChildren(); updateFindingCount('…');
      setText($('language-status'), m('Analysis unavailable'));
      const message = m('Analysis failed: {error}', { error: errorText(error) });
      $('diagnostics-list').replaceChildren(node('p', 'muted', message));
      $('architecture-content').replaceChildren(node('p', 'muted', message));
      setText($('proof-target-status'), message);
    }
  } finally { analysisBusy = false; if (analysisPending) analysisTimer = window.setTimeout(analyzeSource, 50); }
}
async function refreshEditorDecorations(revision: DocumentRevision, generation: number, analysis?: LanguageReply<Analysis>) {
  if (!isConnected() || !revision.path.endsWith('.vr')) return;
  const snapshot = currentAnalysis;
  const current = (reply: LanguageReply<unknown>) => generation === analysisGeneration &&
    snapshot === currentAnalysis && sameRevision(revision, languageRevision()) &&
    (analysis ? analysis.source_hash === reply.source_hash && analysis.version === reply.version : isLibrarySource(revision.path));
  // Start the fast requests first. Each result can arrive independently,
  // including after revalidation of a project with unchanged editor text.
  await Promise.allSettled([
    languageRequest<{ data?: number[] } | null>(revision, 'textDocument/semanticTokens/full').then(reply => {
      if (current(reply)) editor.setSemanticTokens(decodeSemanticTokens(revision.source, reply.result?.data));
    }),
    languageRequest<LspFoldingRange[] | null>(revision, 'textDocument/foldingRange').then(reply => {
      if (current(reply)) editor.setFoldingRanges(Array.isArray(reply.result) ? reply.result : []);
    }),
    analysis && languageRequest<unknown>(revision, 'textDocument/inlayHint', { range: documentRange(revision.source) }).then(reply => {
      if (current(reply)) editor.setInlayHints(decodeInlayHints(revision.source, reply.result));
    }),
  ]);
}
type EvidencePacket = {
  schema: string; path: string;
  analysis: Pick<Analysis, 'source_hash' | 'analysis_scope' | 'project_revision' | 'library_metadata' | 'parsed'>
    & { document_diagnostics: { total: number; errors: number }; declaration: { name: string; kind: string } | null };
  operation: { id: string; kind: Receipt['kind']; status: string } | null;
};
async function inspectEvidence(revision: DocumentRevision, hash: string, project?: string | null, declaration?: string, operation?: string) {
  if (!sameRevision(revision, languageRevision())) throw new Error(t(m('Source changed. Select a declaration from the current analysis.')));
  const packet = await api<EvidencePacket>('evidence.packet', {
    path: revision.path, source: revision.source, source_mode: revision.source_mode, expected_source_hash: hash,
    expected_project_revision: project, declaration_id: declaration, operation_id: operation,
  });
  if (!sameRevision(revision, languageRevision())) throw new Error(t(m('Source changed. Select a declaration from the current analysis.')));
  const { analysis } = packet, subject = analysis.declaration;
  const details = node('div', 'evidence-packet');
  details.append(node('p', '', subject ? `${packet.path} · ${subject.name}` : packet.path),
    node('p', 'muted', analysisScopeLabel(analysis.analysis_scope)),
    node('p', '', m('Document diagnostics: {errors} errors, {total} total', analysis.document_diagnostics)),
    node('p', 'result-meta', m('Source SHA-256: {hash}', { hash: analysis.source_hash })));
  if (packet.operation) details.append(node('p', '', m('Operation {id} · {status}', { id: packet.operation.id, status: m(packet.operation.status as Receipt['status']) })),
    node('p', 'muted', m('The operation records its input source. Its project revision was not captured.')));
  appendDetails(details, m('Machine-readable evidence'), packet, 'packet');
  if (await dialog(m('Evidence packet'), details, [{ value: 'close', label: m('Done') }, { value: 'copy', label: m('Copy packet'), primary: true }]) === 'copy') {
    await navigator.clipboard.writeText(pretty(packet)); announce(m('Evidence packet copied'));
  }
}
function renderAnalysis(snapshot: Analysis) {
  replaceAnalysis(snapshot);
  if (!$('architecture').hidden) {
    drawTopology();
    if (snapshot.project_revision && !selectedProjectDocument(snapshot)) void inspectProject().catch(fail);
  }
  const revision = languageRevision();
  proofTargets.accept(revision, snapshot); renderProofTargets();
  const current = () => currentAnalysis === snapshot && sameRevision(revision, languageRevision());
  const dependencyDiagnostics = snapshot.dependency_diagnostics ?? [];
  const count = snapshot.diagnostics.length + dependencyDiagnostics.length;
  setText($('language-status'), count === 1 ? m('1 diagnostic') : count ? m('{count} diagnostics', { count }) : m('No module diagnostics'));
  const scope = $('analysis-scope'), label = analysisScopeLabel(snapshot.analysis_scope);
  if (snapshot.library_metadata && snapshot.analysis_scope === 'project-sources-with-library-metadata') {
    const { sha256, format_version } = snapshot.library_metadata;
    const details = node('details');
    details.append(node('summary', '', label), node('code', '', m('Metadata v{version} · SHA-256 {digest}', { version: format_version, digest: sha256 })));
    scope.replaceChildren(details);
  } else {
    scope.replaceChildren(node('span', '', label));
  }
  const list = $('diagnostics-list'); list.replaceChildren();
  const rows: ReturnType<typeof diagnosticRow>[] = [];
  const workspaceRoot = $('workspace-root').dataset.root || '';
  let contextIndex = 0;
  // A queued click can outlive the row. The code explanation button also
  // invokes its listener directly, outside the generic button error handler.
  const checked = <Args extends unknown[]>(action: (...args: Args) => unknown) => (...args: Args) => {
    if (!current()) {
      notice(m('Diagnostics changed. Select a current finding.'));
      return;
    }
    return action(...args);
  };
  const appendDiagnostic = (diagnostic: Analysis['diagnostics'][number], navigate: () => unknown, path?: string) => {
    const diagnostics = node('div');
    list.append(diagnostics);
    const ownerPath = path ?? revision.path;
    const entry = button('', checked(navigate), 'diagnostic-item');
    const row = diagnosticRow(diagnostics, entry, diagnostic, ownerPath, path === undefined, workspaceRoot);
    rows.push(row);
    const message = node('span', 'diagnostic-message');
    message.append(diagnostic.message);
    const marker = node('span', 'diagnostic-marker lint-severity severity-' + row.level, row.label);
    setAttribute(marker, 'title', row.label);
    entry.append(marker, message, node('span', 'muted', diagnosticPosition(diagnostic.range.start, path)));
    const actionable = row.local && revision.path.endsWith('.vr');
    const disclosure = diagnosticDisclosure(row, actionable ? fix =>
      button(fix.message, checked(() => showCodeActions({ diagnostic, current, fix })), 'diagnostic-related') : undefined);
    const codeButton = diagnostic.code != null
      ? diagnosticCodeButton(document, diagnostic.code, checked(explainDiagnostic))
      : null;
    const group = node('div', 'diagnostic-finding');
    if (codeButton) group.append(codeButton);
    group.append(entry);
    if (actionable) {
      const actions = iconButton('changes', m('Quick fix / Code actions'),
        checked(() => showCodeActions({ diagnostic, current })));
      setAttribute(actions, 'aria-label', m('Code actions for {message}', { message: diagnostic.message }));
      group.append(actions);
    }
    group.append(diagnosticCopyButton(row, workspaceRoot, { ...reportActions, current }));
    if (disclosure) {
      const { context } = disclosure;
      context.id = `diagnostic-context-${contextIndex++}`;
      const toggle = iconButton('chevronRight', m('Compiler details'), checked(() => {
        toggle.setAttribute('aria-expanded', String(disclosure.toggle()));
      }));
      toggle.setAttribute('aria-controls', context.id); toggle.setAttribute('aria-expanded', 'false');
      setAttribute(toggle, 'aria-label', m('Compiler details for {message}', { message: diagnostic.message }));
      group.append(toggle, context);
    }
    diagnostics.append(group);
    for (const related of diagnostic.relatedInformation ?? []) {
      const link = button(related.message, checked(() => navigateDefinition(related.location, snapshot.project_revision ?? undefined)), 'diagnostic-related');
      link.append(node('span', 'muted', formatRelatedLocation(related.location.uri, related.location.range, ownerPath, workspaceRoot)));
      diagnostics.append(link);
    }
  };
  for (const diagnostic of snapshot.diagnostics) appendDiagnostic(diagnostic, () => showRange(diagnostic.range));
  for (const finding of dependencyDiagnostics) {
    const location = { uri: finding.uri, range: finding.diagnostic.range };
    const path = workspaceFilePath(finding.uri, workspaceRoot) ?? finding.uri;
    appendDiagnostic(finding.diagnostic,
      () => navigateDefinition(location, snapshot.project_revision ?? undefined, finding.source_hash), path);
  }
  let marked: typeof snapshot.diagnostics | undefined;
  moduleFilters.show(rows, workspaceRoot, current, (count, local) => {
    updateFindingCount(count);
    // Refining a dependency search need not rebuild unchanged editor decorations.
    if (marked?.length === local.length && marked.every((item, index) => item === local[index])) return;
    editor.diagnostics(revision.source, local, checked);
    marked = local;
  });
  showArchitecture();
}

// The source editor needs diagnostics and target metadata, not a hidden DOM
// tree for every declaration, contract, record field and resolved import.
function showArchitecture() {
  const snapshot = currentAnalysis;
  if (!snapshot || architectureRendered || $('architecture').hidden) return;
  const revision = languageRevision();
  const assertCurrent = () => {
    if (snapshot !== currentAnalysis || !sameRevision(revision, languageRevision())) {
      throw new Error(t(m('Source changed. Select a declaration from the current analysis.')));
    }
  };
  const reveal = (range: Range) => { assertCurrent(); showRange(range); };
  const evidence = (declaration?: string) => {
    assertCurrent();
    return inspectEvidence(revision, snapshot.source_hash, snapshot.project_revision, declaration);
  };
  const structure = document.createDocumentFragment();
  const receipt = node('div', 'architecture-receipt');
  receipt.append(node('h3', '', m('Declarations and contexts')));
  receipt.append(iconButton('source', m('Inspect document evidence'), () => evidence()));
  structure.append(receipt);
  renderArchitectureAnnotations(structure, snapshot.architecture ?? [], reveal);
  if (!snapshot.declarations.length) structure.append(node('p', 'muted', m('No declarations available for this revision.')));
  for (const declaration of snapshot.declarations) {
    const card = node('article', 'declaration-card');
    const heading = button(declaration.name, () => reveal(declaration.selection_range), 'declaration-name');
    const bar = node('header', 'declaration-heading');
    bar.append(node('span', 'badge', declaration.kind), heading,
      iconButton('source', m('Inspect evidence for {name}', { name: declaration.name }), () => evidence(declaration.id)));
    card.append(bar);
    renderArchitectureAnnotations(card, declaration.architecture ?? [], reveal);
    if (declaration.type_display) card.append(node('code', 'muted', declaration.type_display));
    const fields = declaration.record_fields;
    if (fields?.length) {
      const group = node('details', 'record-members');
      group.append(node('summary', '', m('Fields ({count})', { count: fields.length })));
      for (const field of fields) {
        const row = node('div', 'record-member');
        row.append(button(field.name, () => reveal(field.selection_range), 'declaration-name'),
          button(field.annotation.source, () => reveal(field.annotation.range), 'record-annotation'));
        for (const index of field.depends_on ?? []) {
          const carrier = fields[index];
          if (carrier) row.append(button(m('Depends on {field}', { field: carrier.name }),
            () => reveal(carrier.selection_range), 'record-dependency'));
        }
        group.append(row);
      }
      card.append(group);
    }
    if (declaration.requirements.length) {
      card.append(node('p', 'muted', m('Context requirements')));
      for (const requirement of declaration.requirements) card.append(button(requirement.source, () => reveal(requirement.range), 'context-requirement'));
    }
    for (const [label, clauses] of [[m('Preconditions'), declaration.preconditions], [m('Postconditions'), declaration.postconditions]] as const) {
      if (!clauses?.length) continue;
      card.append(node('p', 'muted', label));
      for (const clause of clauses) card.append(button(clause.source, () => reveal(clause.range), 'context-requirement'));
    }
    const profile = declarationProfile(declaration);
    if (profile) bar.append(iconButton('proof', m(profile === 'verum-source-finite/1' ? 'Check finite function contract' : 'Check logical theorem'), () => {
      assertCurrent();
      proofTargets.select(revision, { profile, declaration: declaration.name }); renderProofTargets();
      return startOperation('proof');
    }));
    structure.append(card);
  }
  const provides = snapshot.provides ?? [];
  const consumerMap = new Map<string, Array<{ declaration: string; range: Range }>>();
  for (const decl of snapshot.declarations) {
    for (const req of decl.requirements) {
      const ctxName = req.source.replace(/^using\s*\[?/, '').replace(/\]$/, '').trim();
      for (const token of ctxName.split(',').map(s => s.trim().replace(/^!/, '').split(/\s+as\s+/)[0].trim()).filter(Boolean)) {
        const list = consumerMap.get(token) ?? [];
        list.push({ declaration: decl.name, range: req.range });
        consumerMap.set(token, list);
      }
    }
  }
  if (provides.length > 0 || consumerMap.size > 0) {
    const diSection = node('section', 'declaration-card context-di-section');
    diSection.append(node('h3', '', m('Context injection (provide → using)')));
    const providedNames = new Set(provides.map(p => p.context));
    if (provides.length > 0) {
      diSection.append(node('p', 'muted', m('Provided contexts')));
      for (const site of provides) {
        const row = node('div', 'context-di-row');
        const label = site.alias ? `${site.context} as ${site.alias}` : site.context;
        row.append(
          button(label, () => reveal(site.range), 'declaration-name'),
          node('span', 'badge', m(site.scoped ? 'Scoped provide' : 'Block provide')),
          node('span', 'muted', m('in {enclosing}', { enclosing: site.enclosing })),
        );
        diSection.append(row);
      }
    }
    if (consumerMap.size > 0) {
      diSection.append(node('p', 'muted', m('Consumed contexts')));
      for (const [ctx, consumers] of [...consumerMap.entries()].sort(([a], [b]) => a.localeCompare(b))) {
        const row = node('div', 'context-di-row');
        const local = providedNames.has(ctx);
        row.append(
          node('code', '', ctx),
          node('span', `badge${local ? ' succeeded' : ''}`, m(local ? 'Provided locally' : 'Required from caller')),
        );
        for (const consumer of consumers) {
          row.append(button(consumer.declaration, () => reveal(consumer.range), 'quiet-button'));
        }
        diSection.append(row);
      }
    }
    structure.append(diSection);
  }
  if (snapshot.bindings?.length) {
    structure.append(node('h3', '', m('Resolved imports')));
    for (const binding of snapshot.bindings) {
      const definition = binding.definition;
      const entry = definition
        ? button(binding.name, () => {
          assertCurrent();
          return navigateDefinition(definition, snapshot.project_revision ?? undefined);
        }, 'context-requirement')
        : node('span', 'context-requirement', binding.name);
      entry.title = `${binding.type_display} · ${definition?.uri ?? binding.source_module ?? ''}`;
      structure.append(entry);
    }
  }
  if (snapshot.mounts.length) {
    structure.append(node('h3', '', m('Mounts')));
    for (const mount of snapshot.mounts) structure.append(button(mount.source, () => reveal(mount.range), 'context-requirement'));
  }
  $('architecture-content').replaceChildren(structure);
  architectureRendered = true;
}
function renderArchitectureAnnotations(parent: HTMLElement | DocumentFragment, annotations: ArchitectureAnnotation[], reveal: (range: Range) => void) {
  for (const annotation of annotations) {
    const block = node('section', 'architecture-annotation');
    const header = node('header', 'declaration-heading');
    header.append(button('@arch_module', () => reveal(annotation.attribute.range), 'declaration-name'),
      node('span', 'badge', m(annotation.state === 'declared' ? 'Declared architecture' : 'Invalid architecture declaration')));
    block.append(header);
    if (annotation.state === 'invalid') block.append(node('p', 'architecture-invalid', annotation.message));
    const argumentsList = node('dl', 'architecture-arguments');
    for (const argument of annotation.supplied) {
      const value = node('dd');
      value.append(button(argument.value.source, () => reveal(argument.value.range), 'architecture-value'));
      argumentsList.append(node('dt', '', argument.name ?? m('Argument')), value);
    }
    block.append(argumentsList, node('p', 'muted', m('Source declarations only; inference and proof are not evaluated here.')));
    if (annotation.state === 'declared') appendDetails(block, m('Kernel interpretation and defaults'), annotation.canonical, 'architecture-canonical');
    parent.append(block);
  }
}
bind('reload-source', reloadSource);
bind('lesson-script', () => newDocument(STARTER, 'first-experiment.vr'));
bind('lesson-proof', () => newDocument(IDENTITY, 'identity.vr'));
$<HTMLSelectElement>('language').value = currentLocale();
$('language').addEventListener('change', () => { setLocale($<HTMLSelectElement>('language').value as Locale); editor.language(); editor.view.requestMeasure(); });
function openExecutionSettings() { $('execution-settings').hidden = false; $('run-settings').setAttribute('aria-expanded', 'true'); }
// The inspector and editor analysis may arrive in either order. Only enable
// checks for a unique, independently discovered target of this same revision.
function syncInspectorChecks() {
  const revision = languageRevision();
  const profiles = new Map<ProofProfile, Set<string> | null>();
  for (const button of $('proof-infoview-body').querySelectorAll<HTMLButtonElement>('button[data-check-profile]')) {
    const profile = button.dataset.checkProfile as ProofProfile;
    if (!profiles.has(profile)) {
      const options = proofTargets.options(revision, profile);
      profiles.set(profile, options ? new Set(options.map(d => d.name)) : null);
    }
    const names = profiles.get(profile);
    button.disabled = !names?.has(button.dataset.checkDeclaration!);
    setAttribute(button, 'title', !names ? m('Waiting for current source analysis…')
      : button.disabled ? m('The selected declaration is no longer available. Choose a current declaration.') : m('Check declaration'));
  }
}
function renderProofTargets() {
  syncInspectorChecks();
  const revision = languageRevision(), selection = proofTargets.selection(revision.path);
  const options = proofTargets.options(revision, selection.profile), field = $<HTMLSelectElement>('declaration');
  $<HTMLSelectElement>('proof-profile').value = selection.profile;
  $('requires-option').hidden = selection.profile !== 'verum-source-finite/1';
  const placeholder = node('option', '', m('Select a declaration')); placeholder.value = '';
  field.replaceChildren(placeholder);
  for (const target of options ?? []) {
    const option = node('option', '', target.name); option.value = target.name; field.append(option);
  }
  const valid = options?.some(target => target.name === selection.declaration);
  field.value = valid ? selection.declaration : ''; field.disabled = !options?.length;
  setText($('proof-target-status'), options === null ? m('Waiting for current source analysis…')
    : !options.length ? m('No declarations for this proof scope in the current source.')
    : selection.declaration && !valid ? m('The selected declaration is no longer available. Choose a current declaration.')
    : m('Targets come from current source analysis. Proof support is checked by the selected verifier.'));
}
for (const id of ['proof-profile', 'declaration']) $(id).addEventListener('change', () => {
  proofTargets.select(languageRevision(), { profile: $<HTMLSelectElement>('proof-profile').value as ProofProfile,
    declaration: id === 'proof-profile' ? '' : $<HTMLSelectElement>('declaration').value });
  renderProofTargets();
});
bind('run-settings', () => { if ($('execution-settings').hidden) openExecutionSettings(); else closeSettings(); });
function closeSettings() { $('execution-settings').hidden = true; $('run-settings').setAttribute('aria-expanded', 'false'); }
document.addEventListener('pointerdown', event => {
  if (event.target instanceof Node && !$('execution-settings').contains(event.target) && !$('run-settings').contains(event.target)) closeSettings();
});
document.addEventListener('keydown', event => {
  if (event.key === 'Escape' && !$('execution-settings').hidden) { event.preventDefault(); closeSettings(); $('run-settings').focus(); }
});
window.addEventListener('beforeunload', event => { if (dirty()) { event.preventDefault(); event.returnValue = ''; } });

function operationRequest(kind: Receipt['kind'], diagnostics = input('runtime-diagnostics').checked, testFilter?: string) {
  if (kind !== 'test' && !projectSource()) throw new Error(t(m('Select a Verum source file to run, check or prove.')));
  const source = kind === 'test' ? '' : editor.source(), path = kind === 'test' ? '.' : currentPath;
  const seconds = Number(input('timeout').value);
  if (!Number.isFinite(seconds) || seconds < 1 || seconds > 300) throw new Error(t(m('Choose a time budget between 1 and 300 seconds.')));
  const target = proofTargets.request(languageRevision());
  if (kind === 'proof' && !target) {
    openExecutionSettings();
    ($<HTMLSelectElement>('declaration').disabled ? $('proof-profile') : $('declaration')).focus();
    throw new Error(t(m('Select a declaration from the current source analysis.')));
  }
  const permissions = $<HTMLSelectElement>('run-permissions').value as RunPermissions;
  if (kind === 'proof' && sourceMode() === 'script') throw new Error(t(m('Proof replay requires source-declared parsing.')));
  return {
    kind, source, path, source_mode: kind === 'test' ? 'source' as SourceMode : sourceMode(),
    ...(kind === 'proof' && target ? { declaration: target.declaration, proof_profile: target.profile } : {}),
    ...(kind === 'proof' && target?.profile === 'verum-source-finite/1' && input('check-requires').checked ? { check_requires: true } : {}),
    ...(kind === 'run' ? { permissions, runtime_diagnostics: diagnostics } : {}),
    ...(kind === 'test' && testFilter ? { test_filter: testFilter } : {}),
    timeout_ms: Math.round(seconds * 1000),
  };
}
function selectSourceMode(mode: SourceMode) {
  if (libraryTab()) return;
  if (mode !== sourceMode()) tacticDrafts.forget(tabs.get(currentPath));
  sourceModes.set(currentPath, mode);
  $<HTMLSelectElement>('source-mode').value = mode;
  editVersion++; scheduleAnalysis(); scheduleInspectRefresh(0); updateDocumentState(); renderResults();
}
$('source-mode').addEventListener('change', () => selectSourceMode($<HTMLSelectElement>('source-mode').value as SourceMode));
for (const id of ['run-permissions', 'runtime-diagnostics', 'timeout', 'declaration', 'proof-profile', 'check-requires']) $(id).addEventListener('input', () => { $('execution-plan').hidden = true; });
bind('preview-run', async () => {
  const request = operationRequest('run'), revision = documentRevision();
  const plan = await api<ExecutionPlan>('operation.plan', request);
  if (!sameDocumentRevision(revision, documentRevision()) || JSON.stringify(request) !== JSON.stringify(operationRequest('run'))) {
    throw new Error(t(m('Source or execution settings changed. Preview again.')));
  }
  $('execution-plan-content').textContent = pretty(plan); $('execution-plan').hidden = false;
  announce(m('Run plan ready; no process started.'));
});
let operationSession = 0;
async function startOperation(kind: Receipt['kind'], diagnostics?: boolean, testFilter?: string) {
  if (starting) return;
  const session = operationSession;
  const request = operationRequest(kind, diagnostics, testFilter);
  starting = true; ['run', 'check', 'prove', 'run-tests'].forEach(id => { $<HTMLButtonElement>(id).disabled = true; });
  try {
    const plan = await api<ExecutionPlan>('operation.plan', request);
    if (session !== operationSession) return;
    if (plan.source_mode !== request.source_mode) throw new Error(t(m('This Studio host did not preserve the requested source mode.')));
    if (kind === 'proof' && request.check_requires && plan.check_requires !== true)
      throw new Error(t(m('This Studio host does not support checking for admissible inputs.')));
    if (kind === 'run' && request.runtime_diagnostics && plan.runtime_diagnostics !== true) throw new Error(t(m('This Studio host does not support runtime diagnostics. Restart with the matching Studio build.')));
    const result = await api<{ id: string }>('operation.start', request);
    if (session !== operationSession) return;
    revealReceipt(result.id);
    await refreshOperations();
    if (session !== operationSession) return;
    resultView(false); setPane('results'); announce(m('{kind} started for {path}', { kind: operationLabel(kind), path: request.path }));
  } finally { starting = false; updateDocumentState(); }
}
bind('run', () => startOperation('run')); bind('check', () => startOperation('check')); bind('prove', () => startOperation('proof')); bind('run-tests', () => startOperation('test'));
const refreshOperations = historyRefresh(async () => {
  if (!isConnected()) return;
  const session = operationSession;
  const requested = pendingReceipt;
  const previous = new Map(receipts.map(receipt => [receipt.id, receipt.status]));
  const known = knownReceiptVersions(receipts);
  const {changes, removed} = await api<{changes: Receipt[]; removed: string[]}>(
    'operation.list', { known, include_removed: true });
  if (session !== operationSession) return;
  const priorReceipts = receipts;
  receipts = mergeReceipts(receipts, changes, removed);
  for (const receipt of receipts) if (previous.get(receipt.id) === 'running' && receipt.status !== 'running') announce(m('{kind} {status}: {path}', { kind: operationLabel(receipt.kind), status: m(receipt.status), path: receipt.path }));
  if (proofReceiptsChanged(priorReceipts, receipts, currentPath)) refreshProofReceipt();
  if (pendingReceipt && receipts.some(r => r.id === pendingReceipt)) pendingReceipt = null;
  if (requested && pendingReceipt === requested) {
    pendingReceipt = null;
    notice(m('This operation is no longer in the history.'));
  }
  renderResults();
});
const elapsed = (receipt: Receipt) => receipt.status === 'running' && receipt.started_unix_ms ? Math.max(0, Date.now() - receipt.started_unix_ms) : receipt.elapsed_ms;
let detailSignature = '';
const operationQuery = input('operation-query');
const operationScope = $<HTMLSelectElement>('operation-scope');
const historyList = $('operation-rows');
const updateHistory = historyRows(historyList, selectReceipt);
const initialResults = $('result-detail').firstElementChild!;
let pendingReceipt: string | null = null;
function changeFilter() {
  receiptNavigation++; pendingReceipt = null;
  renderResults();
  historyList.scrollTop = 0;
}
function clearFilters() {
  operationQuery.value = ''; operationScope.value = 'all';
}
operationQuery.addEventListener('input', changeFilter);
operationScope.addEventListener('change', changeFilter);
operationQuery.addEventListener('keydown', event => {
  if (event.isComposing) return;
  if (event.key === 'ArrowDown' || event.key === 'Enter') {
    event.preventDefault();
    (historyList.firstElementChild as HTMLButtonElement | null)?.focus();
  } else if (event.key === 'Escape' && (operationQuery.value || operationScope.value !== 'all')) {
    event.preventDefault(); event.stopPropagation();
    clearFilters(); changeFilter();
  }
});
document.addEventListener('studio:language', () => { if (operationQuery.value) renderResults(); });
function revealReceipt(id: string) {
  clearFilters();
  pendingReceipt = receipts.some(r => r.id === id) ? null : id;
  receiptNavigation++; selectedReceipt = id; renderResults();
  historyList.scrollTop = 0;
}
function selectReceipt(id: string) {
  pendingReceipt = null; receiptNavigation++; selectedReceipt = id; renderResults();
}
async function openReviewedReceipt(id: string, review: AgentReview, active: () => boolean) {
  if (!active()) return;
  const request = ++receiptNavigation;
  const receipt = await api<Receipt>('operation.read', { id });
  if (request !== receiptNavigation || !active()) return;
  const unavailable = () => new Error(t(m('The recorded receipt could not be matched to this review.')));
  if (reviewedOperationId(receipt, review) !== id) throw unavailable();
  const history = mergeReceipts(receipts, [receipt]);
  if (reviewedOperationId(history.find(item => item.id === id), review) !== id) throw unavailable();
  receipts = history;
  revealReceipt(id); resultView(false); setPane('results');
  if (receipt.kind === 'proof' && receipt.path === currentPath) refreshProofReceipt();
  $('history').querySelector<HTMLButtonElement>('[aria-current="true"]')?.focus();
}
function restoreFocusAfterRender(container: HTMLElement) {
  const active = document.activeElement;
  if (!(active instanceof HTMLElement) || !container.contains(active)) return () => {};
  const key = active.dataset.focusKey;
  return () => {
    const replacement = [...container.querySelectorAll<HTMLElement>('[data-focus-key]')].find(item => item.dataset.focusKey === key);
    if (replacement) replacement.focus({ preventScroll: true });
    else { container.tabIndex = -1; container.focus({ preventScroll: true }); }
  };
}
async function revealRecordedSource(receipt: Receipt,
  locate: (path: string, hash: string, source: string) => Range | null | Promise<Range | null>, path = receipt.path) {
  if (relativeVerumPath(path) !== path || selectedReceipt !== receipt.id || !isConnected()) return;
  const ticket = navigationRequests.begin(switching || navigatingHistory);
  if (ticket === null) return;
  const current = () => navigationRequests.current(ticket) && selectedReceipt === receipt.id && isConnected();
  const unavailable = () => new Error(t(m('The recorded location does not match this source revision.')));
  let checkedHash: string | undefined;
  if (path !== currentPath) {
    const before = documentRevision();
    const source = tabs.get(path)?.snapshot?.state.doc.toString()
      ?? (await api<SourceFile>('document.read', { path })).source.replace(/\r\n?/g, '\n');
    checkedHash = await sha256(source);
    const target = await locate(path, checkedHash, source);
    if (!current() || !sameDocumentRevision(before, documentRevision())) return;
    if (!target) throw unavailable();
    if (!await openFile(path, true, ticket) || !current() || currentPath !== path) return;
  }
  const revision = documentRevision(), source = editor.source(), hash = await sha256(source);
  const range = await locate(path, hash, source);
  if (!current() || !sameDocumentRevision(revision, documentRevision())) return;
  if (!range || (checkedHash !== undefined && checkedHash !== hash)) throw unavailable();
  showRange(range);
}
function appendProofLocation(parent: HTMLElement, receipt: Receipt, span: unknown, key: string) {
  if (typeof parseArguments(span).start !== 'number') return;
  const reveal = iconButton('source', m('Reveal proof location'), () => revealRecordedSource(receipt,
    (path, hash, source) => proofSourceRange(receipt, span, path, hash, source)));
  reveal.dataset.focusKey = key;
  reveal.disabled = !relativeVerumPath(receipt.path) || !['succeeded', 'failed', 'unsupported'].includes(receipt.status);
  parent.classList.add('proof-location'); parent.append(reveal);
}
function renderResultSummary(receipt = receipts.find(receipt => receipt.id === selectedReceipt)) {
  const diagnostics = !$('diagnostics-panel').hidden;
  const count = diagnostics ? (lintScope.value === 'project' ? lintCount : fileCount) : String(receipts.length);
  const summary = $('result-summary');
  summary.classList.toggle('collapsed-only', diagnostics || !receipt);
  const stale = receipt && receipt.kind !== 'test' && isStale(receipt, currentPath, currentHash, sourceMode());
  const state = receipt && {kind: operationLabel(receipt.kind), status: m(receipt.status)};
  setText(summary, diagnostics ? m('Diagnostics · {count}', { count })
    : state && receipt ? stale ? m('{kind} · {status} · {revision}', { ...state, revision: revisionLabel(receipt) })
      : m('{kind} · {status}', state)
    : pendingReceipt ? m('Waiting for operation details…') : receipts.length ? m('No matches found.') : m('No operations yet'));
  setText($('mobile-result-count'), count.includes('/') || Number(count) > 0 ? count : '');
}
function revisionLabel(receipt: Receipt) {
  return currentHash === null && currentPath === receipt.path ? m('Checking revision') : m('Different revision');
}
function renderResults() {
  const visible = visibleReceipts(receipts, currentPath, operationScope.value, operationQuery.value);
  const receipt = pendingReceipt ? undefined : visible.find(r => r.id === selectedReceipt) ?? visible[0];
  selectedReceipt = receipt?.id ?? pendingReceipt;
  $('history').hidden = receipts.length === 0;
  updateHistory(visible, selectedReceipt, elapsed);
  setText($('result-count'), visible.length === receipts.length ? String(receipts.length) : visible.length + '/' + receipts.length);
  renderResultSummary(receipt);
  const running = receipts.filter(r => r.status === 'running').length;
  setText($('running-count'), running ? m('{count} running', { count: running }) : '');
  if (!receipt) {
    const empty = pendingReceipt ? 'pending' : receipts.length ? 'filtered' : 'empty';
    if (detailSignature === empty) return;
    detailSignature = empty;
    const detail = $('result-detail');
    delete detail.dataset.receipt;
    if (empty === 'empty') { detail.replaceChildren(initialResults); return; }
    const state = node('div', 'empty-state');
    state.append(node('p', '', pendingReceipt ? m('Waiting for operation details…') : m('No matches found.')));
    if (!pendingReceipt) state.append(button(m('Reset filters'), () => {
      clearFilters(); changeFilter(); setPane('results'); operationQuery.focus();
    }));
    detail.replaceChildren(state);
    return;
  }
  const nextDetail = receiptDetailSignature(receipt, currentPath, currentHash, sourceMode(), Math.floor(elapsed(receipt) / 1000));
  if (detailSignature === nextDetail) return;
  detailSignature = nextDetail;
  const detail = $('result-detail');
  // Preserve scroll and inspection expansion across receipt polls and edits.
  const oldId = detail.dataset.receipt;
  const expanded = new Set([...detail.querySelectorAll<HTMLDetailsElement>('details[open]')].map(item => item.dataset.key));
  const scroll = detail.scrollTop;
  const restoreFocus = restoreFocusAfterRender(detail);
  detail.replaceChildren(); detail.dataset.receipt = receipt.id;
  const heading = node('div', 'result-heading'); heading.append(node('strong', '', operationLabel(receipt.kind)), node('span', `badge ${receipt.status}`, m(receipt.status)));
  if (receipt.kind === 'test') {
    heading.append(node('span', 'badge', m('Project test suite')));
  } else if (isStale(receipt, currentPath, currentHash, sourceMode())) {
    const badge = node('span', 'badge stale', revisionLabel(receipt));
    setAttribute(badge, 'title', m('This result does not describe the current editor source.')); heading.append(badge);
  } else heading.append(node('span', 'badge', m('Current source')));
  if (receipt.status === 'running') {
    const cancel = iconButton('close', m('Cancel'), async () => { await api('operation.cancel', { id: receipt.id }); await refreshOperations(); });
    cancel.dataset.focusKey = 'cancel'; heading.append(cancel);
  }
  if (!isStale(receipt, currentPath, currentHash, sourceMode())) {
    const revision = languageRevision();
    heading.append(iconButton('source', m('Inspect operation evidence'), () =>
      inspectEvidence(revision, receipt.source_hash, undefined, undefined, receipt.id)));
  }
  const copy = iconButton('copy', m('Copy receipt'), async () => { await navigator.clipboard.writeText(pretty(receipt)); announce(m('Receipt copied')); });
  copy.dataset.focusKey = 'copy'; heading.append(copy);
  detail.append(heading, node('p', 'result-meta', receipt.exit_code == null ? m('{path} · {seconds}s · {hash}', { path: receipt.path, seconds: elapsed(receipt) / 1000, hash: receipt.source_hash.slice(0, 12) }) : m('{path} · {seconds}s · exit {code} · {hash}', { path: receipt.path, seconds: elapsed(receipt) / 1000, code: receipt.exit_code, hash: receipt.source_hash.slice(0, 12) })));
  const context = node('details'); context.dataset.key = 'context';
  const contextHeading = node('summary', '', m('Execution context')); contextHeading.dataset.focusKey = 'context'; context.append(contextHeading);
  if (receipt.timeout_ms) context.append(node('p', 'muted', m(receipt.evidence_path ? 'Wall budget {seconds}s · source and receipt retained locally' : 'Wall budget {seconds}s', { seconds: receipt.timeout_ms / 1000 })));
  if (receipt.kind === 'run') {
    context.append(node('p', 'result-meta', m('Script permissions: {policy}', { policy: permissionLabel(receipt.permissions) })));
  }
  if (receipt.termination) context.append(node('p', 'termination', receipt.termination));
  if (receipt.kind === 'proof') {
    const proof = node('div', 'proof-outcome');
    const report = parseArguments(receipt.proof), diagnostic = parseArguments(report.diagnostic);
    proof.append(node('h3', '', m('Proof evidence')));
    if (receipt.declaration) {
      const declaration = node('p', '', m('Declaration: {declaration}', { declaration: receipt.declaration }));
      appendProofLocation(declaration, receipt, parseArguments(report.source).span, 'proof-declaration'); proof.append(declaration);
    }
    if (typeof diagnostic.message === 'string') {
      const message = node('p', '', diagnostic.message);
      appendProofLocation(message, receipt, report.diagnostic_span, 'proof-diagnostic'); proof.append(message);
    }
    proof.append(node('p', '', m(receipt.proof_profile === 'verum-source-finite/1' ? 'Finite function contract' : receipt.proof_profile === 'verum-source-pi-id/1' ? 'Logical theorem' : 'Not recorded')));
    const implementation = parseArguments(report.implementation);
    const precondition = preconditionMessage(receipt);
    const action = inputAction(receipt);
    if (precondition) proof.append(node('p', receipt.status === 'failed' ? 'error' : '', precondition));
    if (action) {
      const guidance = node('p', '', action);
      if (!diagnostic.message) {
        const hint = parseArguments(receipt.input_diagnostic);
        if (typeof hint.reason === 'string') proof.append(node('p', 'muted', hint.reason));
        appendProofLocation(guidance, receipt, hint.span, 'proof-input');
      }
      proof.append(guidance);
    }
    if (receipt.saved_requires && receipt.declaration && receipt.proof_profile === 'verum-source-finite/1'
      && !isStale(receipt, currentPath, currentHash, sourceMode())) {
      const declaration = receipt.declaration;
      const recheck = node('button', 'quiet-button', m('Check inputs again'));
      recheck.type = 'button';
      recheck.addEventListener('click', () => {
        if (isStale(receipt, currentPath, currentHash, sourceMode())) return;
        proofTargets.select(languageRevision(), { profile: 'verum-source-finite/1', declaration });
        input('check-requires').checked = true;
        renderProofTargets();
        void startOperation('proof').catch(fail);
      });
      proof.append(recheck);
    }
    if (!receipt.saved_requires && (receipt.status === 'succeeded' || precondition) && Array.isArray(implementation.obligations)) {
      const obligations = node('details'); obligations.dataset.key = 'obligations';
      const summary = node('summary', '', m('Checked obligations: {count}', { count: implementation.obligations.length })); summary.dataset.focusKey = 'obligations'; obligations.append(summary);
      const labels: Record<string, Content> = { function_contract: m('Function contract'), body_call: m('Call in function body'), precondition_call: m('Call in precondition'), postcondition_call: m('Call in postcondition') };
      for (const [index, raw] of implementation.obligations.entries()) {
        const obligation = parseArguments(raw), owner = parseArguments(obligation.owner), callee = parseArguments(obligation.callee);
        const label = labels[String(obligation.kind)] ?? m('Proof obligation');
        const row = node('p', 'muted', `${String(owner.declaration ?? '')} · `);
        row.append(node('span', '', label), document.createTextNode(typeof callee.declaration === 'string' ? ` → ${callee.declaration}` : ''));
        appendProofLocation(row, receipt, obligation.call ?? owner.span, `proof-obligation-${index}`); obligations.append(row);
      }
      proof.append(obligations);
    }
    proof.append(node('p', '', m('This judgment applies to the selected declaration, proof scope and source revision. Native implementation correspondence is separate.'))); detail.append(proof);
    if (receipt.proof !== undefined && receipt.proof !== null) appendDetails(detail, m('Full checker report'), receipt.proof, 'proof');
  } else if (receipt.kind === 'run') context.append(node('p', 'muted', m('Observed execution for this source revision; not a proof of all behaviors.')));
  if (receipt.kind === 'test' && receipt.test_summary) {
    const ts = receipt.test_summary;
    const summaryCard = node('div', 'test-summary-card');
    const pills = node('div', 'inspect-card-head');
    pills.append(
      node('span', 'badge succeeded', m('Passed: {count}', { count: ts.passed })),
      node('span', `badge${ts.failed > 0 ? ' failed' : ''}`, m('Failed: {count}', { count: ts.failed })),
      node('span', 'badge', m('Skipped: {count}', { count: ts.skipped })),
      node('span', 'muted', m('Total: {count}', { count: ts.total })),
    );
    summaryCard.append(pills);
    for (const tc of ts.cases ?? []) {
      const row = node('div', 'test-case-row');
      const statusCls = tc.status === 'passed' || tc.status === 'pass' || tc.status === 'ok'
        ? 'succeeded'
        : tc.status === 'failed' || tc.status === 'fail'
          ? 'failed'
          : '';
      row.append(
        node('span', `badge ${statusCls}`, tc.status),
        node('code', '', tc.name),
      );
      if (typeof tc.duration_ms === 'number') row.append(node('span', 'muted', `${tc.duration_ms}ms`));
      if (tc.message) row.append(node('span', 'muted', tc.message));
      summaryCard.append(row);
    }
    detail.append(summaryCard);
  }
  if (receipt.stdout) {
    if (receipt.kind === 'proof' && receipt.proof) {
      const stream = node('details'); stream.dataset.key = 'raw-proof'; const summary = node('summary', '', m('Raw checker output')); summary.dataset.focusKey = 'raw-proof'; stream.append(summary, node('pre', '', receipt.stdout)); detail.append(stream);
    } else appendStream(detail, m('Standard output'), receipt, 'stdout');
  }
  if (onlyLaunchStatus(receipt)) {
    const launch = node('details'); launch.dataset.key = 'launch-status';
    const summary = node('summary', '', m('Launch details'));
    summary.dataset.focusKey = 'launch-status';
    launch.append(summary, node('pre', '', receipt.stderr));
    detail.append(launch);
  } else if (receipt.stderr) {
    appendStream(detail, m('Diagnostics / standard error'), receipt, 'stderr');
  }
  if (!receipt.stdout && !receipt.stderr) detail.append(node('p', 'muted', receipt.status === 'running' ? m('Waiting for process output…') : m('The process produced no text output.')));
  const runtime = runtimeView(receipt,
    event => relativeVerumPath(receipt.path) !== null && runtimeSourceLine(receipt, event) !== null,
    event => { void revealRecordedSource(receipt, (path, hash, source) =>
      runtimeSourceRange(receipt, event, path, hash, source)).catch(fail); });
  if (runtime) detail.append(runtime);
  detail.append(context); appendDetails(detail, m('Full operation receipt'), receipt, 'receipt');
  if (oldId === receipt.id) { detail.querySelectorAll<HTMLDetailsElement>('details').forEach(item => { item.open = expanded.has(item.dataset.key); }); detail.scrollTop = scroll; }
  restoreFocus();
}
function appendStream(parent: HTMLElement, label: Content, receipt: Receipt, channel: 'stdout' | 'stderr') {
  const text = receipt[channel];
  const stream = node('div', `result-stream ${channel}`);
  stream.append(node('span', 'stream-label', label));
  if (channel === 'stderr') {
    // A streaming line may still acquire another suffix. Wait for the complete
    // output before offering locations, while keeping code help available.
    const workspaceRoot = $('workspace-root').dataset.root || '';
    const links = stderrDiagnosticLinks(document, text, explainDiagnostic, receipt.status === 'running' ? undefined : {
      workspaceRoot, receipt,
      navigate(location) {
        if (workspaceRoot !== $('workspace-root').dataset.root || !stream.isConnected) return;
        void revealRecordedSource(receipt, (path, hash, source) =>
          stderrSourceRange(receipt, location, path, hash, source), location.path).catch(fail);
      },
    });
    if (links) stream.append(links);
  }
  stream.append(node('pre', '', text));
  parent.append(stream);
}
function appendDetails(parent: HTMLElement, label: Content, value: unknown, key: string, open = false) {
  const details = node('details'); details.dataset.key = key; details.open = open;
  const summary = node('summary', '', label); summary.dataset.focusKey = key;
  details.append(summary, node('pre', '', pretty(value))); parent.append(details);
}

type AgentModel = { id?: string; model?: string; displayName?: string };
type ProviderSession = { id: string; account: unknown; authenticated: boolean; models: AgentModel[]; accountCursor: number };
const providers = new Map<string, Provider>();
const providerSessions = new Map<string, ProviderSession>();
const connecting = new Set<string>();
const retiredReviewTargets = new Set<(id: string) => void>();
const archive = { sharedMessages:[] as Handoff[], nextShared:null as string | null, mailboxLoaded:false, mailboxRequest:0 };
let mailboxScope = 'conversation';
let eventBusy = false;
const conversations = new Set<Conversation>();
const picker = $<HTMLSelectElement>('agent-conversation');
const composer = $<HTMLTextAreaElement>('agent-input');
const providerName = (provider: string) => providers.get(provider)?.name ?? provider;
async function loadProviders() {
  const known = new Map(providerSessions);
  const catalog = providerCatalog(await api('agent.providers'));
  providers.clear();
  const select = $<HTMLSelectElement>('agent-provider'); select.replaceChildren();
  for (const provider of catalog) { providers.set(provider.id, provider); select.add(new Option(provider.name, provider.id)); }
  for (const [id, previous] of known) {
    if (previous === providerSessions.get(id) && providers.get(id)?.connectionId !== previous.id) retireProvider(id, previous.id);
  }
  if (!selected.thread && !providers.has(selected.provider)) selected.provider = catalog[0]?.id ?? '';
  select.value = selected.provider; agentState();
}
function sessionFor(c: Conversation) {
  const session = providerSessions.get(c.provider);
  return session && c.connectionId === session.id ? session : null;
}
function addressOf(c: Conversation): ConversationAddress | null {
  return c.thread && c.connectionId && sessionFor(c) ? { connectionId: c.connectionId, threadId: c.thread } : null;
}
function createConversation(provider = '') {
  const conversation = new Conversation(provider, providerSessions.get(provider)?.id ?? null);
  conversations.add(conversation);
  picker.add(conversation.option);
  $('agent-messages').append(conversation.log);
  return conversation;
}
let selected = createConversation();
const reviewNavigator = new ReviewNavigator();
function nextReview() {
  reviewNavigator.visit(conversations, selected, owner => {
    setPane('agent');
    if (owner !== selected) selectConversation(owner);
  });
}
const reviewBar = node('div', 'agent-review-bar');
const nextReviewButton = button(m('Next review'), nextReview, 'quiet-button agent-next-review');
nextReviewButton.id = 'agent-next-review';
nextReviewButton.hidden = true;
nextReviewButton.setAttribute('aria-controls', 'agent-messages');
setAttribute(nextReviewButton, 'data-tooltip', m('Go to next pending agent request'));
const progress = $('agent-progress');
progress.before(reviewBar);
reviewBar.append(progress, nextReviewButton);

function renderEvents(conversation: Conversation) {
  setText($('event-count'), String(conversation.events.length));
  const prefix = conversation.truncated ? t(m('Recent event excerpts. Earlier or large payloads were omitted.')) + '\n\n' : '';
  setText($('event-content'), prefix + conversation.events.join('\n\n'));
}
function selectConversation(conversation: Conversation) {
  selected.draft = composer.value;
  selected.scroll = $('agent-messages').scrollTop;
  selected.log.hidden = true;
  selected = conversation;
  selected.option.selected = true;
  selected.log.hidden = false;
  composer.value = selected.draft;
  $<HTMLSelectElement>('agent-provider').value = selected.provider;
  $<HTMLSelectElement>('agent-role').value = selected.role;
  renderModels();
  $('agent-messages').scrollTop = selected.scroll;
  renderEvents(selected);
  renderSequence($<HTMLDetailsElement>('agent-sequence'), selected.actionSequence);
  renderMailbox(selected);
  if ($<HTMLDetailsElement>('agent-mailbox').open) void loadMailbox(selected);
  agentState();
}
function addMessage(role: 'user' | 'agent' | 'system', text: Content, id?: string, conversation = selected) {
  const container = $('agent-messages');
  const nearBottom = container.scrollHeight - container.scrollTop - container.clientHeight < 90;
  const message = node('div', `message ${role}`); message.append(node('div', 'message-label', role === 'agent' ? providerName(conversation.provider) : role === 'user' ? m('You') : m('Studio')));
  const body = node('div', 'message-body', text); message.append(body); conversation.log.append(message);
  if (role === 'user' && !conversation.title && typeof text === 'string') conversation.title = text.split('\n')[0].slice(0, 60);
  if (id) conversation.messageBodies.set(id, body);
  if (selected === conversation) {
    $('agent-welcome').hidden = true;
    if (nearBottom || role === 'user') container.scrollTop = container.scrollHeight;
  }
  return body;
}
function agentState() {
  let totalReviews = 0, pending = 0, anyBusy = false;
  const session = sessionFor(selected);
  const driver = providers.get(selected.provider), caps = driver?.capabilities;
  const live = [...conversations].filter(c => addressOf(c));
  for (const c of conversations) {
    const count = awaitingReviewCount(c);
    totalReviews += count;
    if (c === selected) pending = count;
    anyBusy ||= c.busy || c.reviews.size > count;
    const title = c.title || t(m('New conversation'));
    const role = t(c.role === 'reviewer' ? m('Reviewer') : m('Author'));
    const state = count ? t(m('Awaiting review: {count}', {count})) : c.reviews.size ? t(m('Sending decision…')) : c.busy ? t(m('Working')) : '';
    const label = [providerName(c.provider), providers.get(c.provider)?.capabilities.reviewedTools ? role : '', title, state].filter(Boolean).join(' · ');
    if (c.option.text !== label) c.option.text = label;
    c.log.toggleAttribute('data-can-forward', live.includes(c) && live.length > 1);
  }
  const busy = selected.busy;
  nextReviewButton.hidden = totalReviews === 0;
  $('conversation-switcher').hidden = conversations.size < 2;
  $('agent-welcome').hidden = selected.log.childElementCount !== 0;
  $<HTMLButtonElement>('agent-send').disabled = !session?.authenticated || busy;
  composer.disabled = !session?.authenticated;
  $<HTMLButtonElement>('new-thread').disabled = !session?.authenticated;
  $('agent-controls').hidden = !session;
  $('agent-role').hidden = !caps?.reviewedTools;
  $('agent-model').hidden = !caps?.modelSelection;
  $('agent-context-info').hidden = libraryTab() || !caps?.workspaceContext;
  $('agent-suggestion').hidden = !caps?.workspaceContext;
  const scopeSelect = $<HTMLSelectElement>('mailbox-scope');
  scopeSelect.options[0].disabled = !addressOf(selected);
  if (scopeSelect.value !== visibleMailboxScope(selected)) {
    renderMailbox(selected);
    if ($<HTMLDetailsElement>('agent-mailbox').open) void loadMailbox(selected);
  }
  $('agent-login').hidden = !session || session.authenticated;
  const control = $<HTMLButtonElement>('agent-connect');
  control.disabled = connecting.has(selected.provider);
  setText(control, control.disabled ? m('Connecting…') : session ? m('Refresh') : m('Connect'));
  setText($('agent-account'), session ? accountLabel(session.account, selected.provider) : driver && !driver.executableAvailable ?
    m('Executable unavailable for {provider}', {provider:driver.name}) : m('Your account, your workspace'));
  $<HTMLSelectElement>('agent-role').disabled = selected.thread !== null || busy;
  $<HTMLSelectElement>('agent-model').disabled = selected.thread !== null || busy;
  setAttribute($('agent-model'), 'title', selected.thread ? m('Model is fixed for this conversation. Start a new conversation to choose another model.') : m('Choose the model for a new conversation'));
  setAttribute($('agent-context-info'), 'title', selected.role === 'reviewer' ? m('Only the selected path and saved revision accompany the review task.') : m('The current editor source is included with each message'));
  $('agent-stop').hidden = !busy;
  const status = pending ? m('Awaiting review: {count}', { count: pending })
    : totalReviews ? m('Other conversations awaiting review: {count}', {count: totalReviews})
    : selected.reviews.size ? m('Sending decision…')
    : busy ? m('{provider} is working…', {provider:providerName(selected.provider)})
    : session ? session.authenticated ? caps?.reviewedTools ? m('Connected · edits and tools require review') : m('Connected · text only') : m('Local provider ready · sign in to start a conversation') : '';
  // Streaming deltas do not need to repeat an unchanged live announcement.
  if (progress.textContent !== t(status)) setText(progress, status);
  setText($('approval-count'), totalReviews ? String(totalReviews) : '');
  setText($('agent-rail-status'), totalReviews ? m('{count} review', { count: totalReviews }) : anyBusy ? m('Working') : session?.authenticated ? m('Ready') : session ? m('Sign in') : m('Offline'));
  $('agent-rail').dataset.attention = String(totalReviews > 0);
}
picker.addEventListener('change', () => {
  const conversation = [...conversations].find(c => c.option.selected);
  if (conversation) selectConversation(conversation);
});
document.addEventListener('studio:language', () => { renderEvents(selected); renderMailbox(selected); agentState(); });
function accountLabel(value: unknown, provider: string): Content {
  const record = parseArguments(value);
  const account = parseArguments(record.account ?? record);
  const email = typeof account.email === 'string' ? account.email : '';
  const plan = typeof account.planType === 'string' ? account.planType : '';
  if (email || plan) return [email, plan].filter(Boolean).join(' · ');
  return record.requiresOpenaiAuth === true || record.account === null ? m('Sign in to {provider}', {provider:providerName(provider)}) :
    m('{provider} session connected', {provider:providerName(provider)});
}
async function connectAgent() {
  if (!providers.has(selected.provider)) await loadProviders();
  const provider = selected.provider;
  if (!providers.has(provider) || connecting.has(provider)) return;
  connecting.add(provider); agentState();
  try {
    const account = await api('agent.connect', { provider });
    const data = parseArguments(account);
    if (typeof data.connectionId !== 'string' || data.provider !== provider) throw new Error(t(m('Missing provider connection identity.')));
    const old = providerSessions.get(provider);
    if (old && old.id !== data.connectionId) retireProvider(provider, old.id);
    const session = providerSessions.get(provider) ?? { id:data.connectionId, account, authenticated:false, models:[], accountCursor:0 };
    session.account = account; session.authenticated = data.account != null || data.requiresOpenaiAuth === false;
    providerSessions.set(provider, session);
    for (const c of conversations) if (c.provider === provider && !c.thread && !c.connectionId) c.connectionId = session.id;
    agentState();
    if (providers.get(provider)?.capabilities.modelSelection) await loadModels(provider, session);
  } finally { connecting.delete(provider); agentState(); }
}
function renderModels() {
  const select = $<HTMLSelectElement>('agent-model');
  const defaultOption = new Option('', ''); setText(defaultOption, m('Account default model')); select.replaceChildren(defaultOption);
  for (const model of sessionFor(selected)?.models || []) {
    const id = model.id || model.model; if (id) select.add(new Option(model.displayName || id, id));
  }
  select.value = selected.model;
}
async function loadModels(provider: string, session: ProviderSession) {
  try {
    const result = await api<{ data?: AgentModel[] }>('agent.request', { method:'model/list', connectionId:session.id, params:{} });
    if (providerSessions.get(provider) !== session) return;
    session.models = result.data ?? [];
    if (sessionFor(selected) === session) renderModels();
  } catch (error) { if (sessionFor(selected) === session) addMessage('system', m('Model discovery unavailable: {error}', {error:errorText(error)})); }
}
async function loginAgent() {
  const c = selected, session = sessionFor(c);
  if (!session) return;
  const result = await api<{ authUrl?: string; interactive?: boolean }>('agent.login', { connectionId:session.id });
  if (sessionFor(c) !== session || c !== selected) return;
  if (result.interactive) { notice(m('Complete sign-in in the browser opened by {provider}.', {provider:providerName(c.provider)})); return; }
  const url = safeAuthUrl(result.authUrl);
  if (!url) throw new Error(t(m('The agent returned an unsupported authentication URL.')));
  const content = node('div'); content.append(node('p', '', m('Continue in your provider’s secure sign-in page. Studio does not receive your password. Return here and refresh the connection after signing in.')));
  const link = node('a', 'button primary', m('Open {provider} sign-in', {provider:providerName(c.provider)})); link.href = url; link.target = '_blank'; link.rel = 'noopener noreferrer'; content.append(link);
  await dialog(m('Connect your account'), content, [{ value: 'close', label: m('Done') }]);
}
async function sendMessage() {
  const c = selected, session = sessionFor(c);
  const caps = providers.get(c.provider)?.capabilities;
  const text = caps?.workspaceContext ? composer.value.trim() : composer.value;
  if (!text.trim() || c.busy) return;
  if (!session?.authenticated) throw new Error(t(m('Sign in to {provider}', {provider:providerName(c.provider)})));
  const connection = session.id;
  const source = !libraryTab() && caps?.workspaceContext && c.role !== 'reviewer' ? editor.source() : '', path = currentPath, snapshotSavedHash = savedHash;
  const live = () => conversations.has(c) && sessionFor(c) === session;
  c.sending = true; c.draft = ''; composer.value = ''; agentState();
  try {
    if (!c.thread) {
      const result = await api<{ thread?: { id: string }; id?: string }>('agent.request', { method: 'thread/start', connectionId: connection, ...(caps?.reviewedTools ? {role:c.role} : {}), params: caps?.modelSelection && c.model ? { model: c.model } : {} });
      if (!live()) return;
      const id = result.thread?.id || result.id;
      if (!id) throw new Error(t(m('The provider did not return a conversation ID.')));
      c.thread = id;
    }
    const context = isLibrarySource(path) || !caps?.workspaceContext ? text : c.role === 'reviewer'
      ? `${text}\n\nSelected workspace path: ${path}\nSaved file SHA-256: ${snapshotSavedHash ?? '(unsaved file)'}`
      : `${text}\n\nCurrent Verum editor source (may contain unsaved edits):\nPath: ${path}\nSource SHA-256: ${await sha256(source)}\nSaved file SHA-256: ${snapshotSavedHash ?? '(new file; not saved)'}\n<verum_source>\n${source}\n</verum_source>`;
    if (!live()) return;
    addMessage('user', text, undefined, c); agentState();
    const result = await api<{ turn?: { id: string; status?: string } }>('agent.request', { method: 'turn/start', connectionId: connection, params: { threadId: c.thread, input: [{ type: 'text', text: context }], ...(caps?.modelSelection && c.model ? { model: c.model } : {}) } });
    if (!live()) return;
    if (result.turn?.id && !['completed', 'failed', 'interrupted'].includes(result.turn.status || '')) c.start(result.turn.id);
  } catch (error) {
    if (!live()) return;
    addMessage('system', m('Message could not be sent: {error}', { error: errorText(error) }), undefined, c);
    if (selected === c && !composer.value) composer.value = text;
    else if (selected !== c && !c.draft) c.draft = text;
  } finally { c.sending = false; agentState(); }
}
$('agent-role').addEventListener('change', () => { selected.role = $<HTMLSelectElement>('agent-role').value; agentState(); });
$('agent-model').addEventListener('change', () => { selected.model = $<HTMLSelectElement>('agent-model').value; });
bind('agent-connect', connectAgent); bind('agent-login', loginAgent);
$('agent-provider').addEventListener('change', () => {
  const provider = $<HTMLSelectElement>('agent-provider').value;
  if (!providers.has(provider)) return;
  const c = [...conversations].find(c => c.provider === provider);
  selectConversation(c ?? createConversation(provider));
});
bind('new-thread', () => {
  const blank = [...conversations].find(c => c.provider === selected.provider && !c.thread && !c.busy && !c.title && !(selected === c ? composer.value : c.draft));
  selectConversation(blank ?? createConversation(selected.provider)); composer.focus();
});
bind('agent-suggestion', () => { composer.value = t(m('Explain this Verum source and suggest one useful experiment. Use Verum tools to check your claims.')); if (sessionFor(selected)) composer.focus(); else notice(m('Connect {provider} to start this conversation.', {provider:providerName(selected.provider)})); });
$('agent-form').addEventListener('submit', event => { event.preventDefault(); sendMessage().catch(fail); });
bind('agent-stop', async () => {
  const c = selected;
  if (!c.thread || !c.turn) throw new Error(t(m('The turn is still starting. Try Stop again when its identifier arrives.')));
  const session = sessionFor(c);
  if (!session) return;
  await api('agent.request', { method: 'turn/interrupt', connectionId: session.id, params: { threadId: c.thread, turnId: c.turn } });
  if (selected === c && c.turn) setText($('agent-progress'), m('Stopping the current turn…'));
});

type RpcMessage = { id?: string | number; method?: string; params?: Record<string, unknown>; error?: unknown; result?: unknown };
type AgentEvent = { seq: number; reviewId?: string; reviewKind?: unknown; handoffSource?: boolean; message: RpcMessage };
function removeConversations(provider?: string) {
  const previous = selected, draft = composer.value;
  for (const c of conversations) {
    if (provider && provider !== c.provider) continue;
    for (const review of c.reviews.values()) review.expire();
    c.log.remove(); c.option.remove();
    conversations.delete(c);
  }
  if (!conversations.has(previous)) {
    const replacement = createConversation(provider ?? '');
    replacement.draft = draft; selectConversation(replacement);
  }
}
function retireProvider(provider: string, id: string) {
  if (providerSessions.get(provider)?.id !== id) return;
  for (const invalidate of retiredReviewTargets) invalidate(id);
  providerSessions.delete(provider); removeConversations(provider); agentState();
}
async function pollEvents() {
  if (!providerSessions.size || eventBusy) return;
  eventBusy = true;
  try {
    // A background turn may be waiting for a review while the author is typing
    // elsewhere. Keep its cursor moving independently of the visible transcript.
    const available = [...conversations].filter(c => sessionFor(c));
    const watched = available.filter(c => c === selected || c.busy || c.reviews.size);
    for (const c of available) if (!watched.some(other => other.provider === c.provider)) watched.push(c);
    const results = await Promise.allSettled(watched.map(pollConversation));
    for (const result of results) if (result.status === 'rejected') throw result.reason;
  } finally { eventBusy = false; }
}
async function pollConversation(c: Conversation) {
  const owner = c.thread, session = sessionFor(c);
  if (!session) return;
  const connection = session.id;
  const live = () => sessionFor(c) === session && owner === c.thread && conversations.has(c);
  const result = await api<{ connectionId: string; cursor: number; events: AgentEvent[]; gap: boolean; pendingReviews: string[]; recoveredReviews: AgentEvent[]; actionSequence?: ActionSequence | null }>('agent.events', { after: c.cursor, threadId: owner, connectionId:connection }).catch(async error => {
    if (live() && !sessionFailure(error)) await loadProviders();
    if (live()) throw error;
    return null;
  });
  if (!result || !live()) return;
  if (result.connectionId !== connection) {
    retireProvider(c.provider, connection); return;
  }
  const pending = new Set(result.pendingReviews);
  const sequence = result.actionSequence ?? null;
  if (JSON.stringify(c.actionSequence) !== JSON.stringify(sequence)) {
    c.actionSequence = sequence;
    if (c === selected) renderSequence($<HTMLDetailsElement>('agent-sequence'), sequence);
  }
  for (const [id, review] of c.reviews) if (!pending.has(id)) review.expire();
  if (result.gap && owner) addMessage('system', m('Some session events are no longer available. This conversation history is incomplete; inspect source and results before continuing.'), undefined, c);
  for (const event of [...result.recoveredReviews, ...result.events]) {
    if (!live()) return;
    if (event.reviewId && !pending.has(event.reviewId)) continue;
    if (['account/updated', 'account/login/completed', 'studio/disconnected'].includes(event.message.method || '')) {
      if (event.seq <= session.accountCursor) continue;
      session.accountCursor = event.seq;
    }
    await receiveEvent(c, event);
  }
  if (!live()) return;
  c.cursor = result.cursor;
  if (c === selected && (result.events.length || result.recoveredReviews.length)) renderEvents(c);
}
async function receiveEvent(c: Conversation, event: AgentEvent) {
  const { message, reviewId, reviewKind:hostKind } = event;
  c.record(pretty(message));
  const method = message.method, params = message.params || {};
  if (message.id !== undefined && method) { if (reviewId) showApproval(c, reviewId, method, params, hostKind); return; }
  if (method === 'item/agentMessage/delta') {
    const id = JSON.stringify([params.turnId, params.itemId || 'stream']);
    const body = c.messageBodies.get(id) || addMessage('agent', '', id, c);
    body.parentElement?.querySelector('.forward-message')?.remove();
    const container = $('agent-messages'); const stick = container.scrollHeight - container.scrollTop - container.clientHeight < 90;
    body.textContent += typeof params.delta === 'string' ? params.delta : '';
    if (stick && c === selected) container.scrollTop = container.scrollHeight;
  } else if (method === 'item/completed') {
    const item = parseArguments(params.item);
    if (item.type === 'agentMessage' && typeof item.text === 'string') {
      const id = JSON.stringify([params.turnId, item.id || 'stream']);
      const body = c.messageBodies.get(id) || addMessage('agent', '', id, c);
      body.replaceChildren(renderMarkdown(item.text, document, 'agent-markdown'));
      const parent = body.parentElement!;
      parent.querySelector('.forward-message')?.remove();
      const turn = params.turnId, itemId = item.id, text = item.text;
      if (event.handoffSource === true && typeof turn === 'string' && typeof itemId === 'string' && text.length) {
        const forward = button(m('Forward message…'), () => forwardMessage(c, event.seq, turn, itemId, text), 'quiet-button forward-message');
        parent.append(forward);
      }
    }
  } else if (method === 'turn/started') {
    const turn = parseArguments(params.turn); if (typeof turn.id === 'string') c.start(turn.id);
  } else if (method === 'turn/completed') {
    const turn = parseArguments(params.turn);
    if (typeof turn.id === 'string') c.finish(turn.id);
    if (turn.status === 'failed' || turn.error) addMessage('system', m('Turn failed: {error}', { error: pretty(turn.error || turn.status) }), undefined, c);
    else if (turn.status === 'interrupted') addMessage('system', m('Turn interrupted. Completed evidence remains in Results.'), undefined, c);
  } else if (method === 'studio/disconnected') {
    if (c.connectionId) retireProvider(c.provider, c.connectionId);
    if (selected.provider === c.provider) addMessage('system', m('Provider disconnected. Reconnect to start a new conversation.'));
  } else if (method === 'account/updated' || method === 'account/login/completed') {
    const session = sessionFor(c); if (!session) return;
    const account = await api('agent.request', { method:'account/read', connectionId:session.id, params:{} });
    if (sessionFor(c) !== session || !conversations.has(c)) return;
    const data = parseArguments(account); session.authenticated = data.account != null || data.requiresOpenaiAuth === false;
    session.account = account;
    if (params.success === false) addMessage('system', m('Sign-in failed: {error}', {error:errorText(params.error ?? '')}), undefined, c);
  } else if (method === 'error') addMessage('system', pretty(params), undefined, c);
  agentState();
}
function conversationLabel(c: Conversation): string {
  const title = c.title || t(m('New conversation'));
  const role = providers.get(c.provider)?.capabilities.reviewedTools ? t(c.role === 'reviewer' ? m('Reviewer') : m('Author')) : '';
  const label = [providerName(c.provider), role, title].filter(Boolean).join(' · ');
  const similar = [...conversations].filter(other => other.provider === c.provider && other.role === c.role && other.title === c.title);
  return similar.length > 1 ? label + ' · ' + (similar.indexOf(c) + 1) : label;
}
function addressLabel(address: ConversationAddress, compact = false): string {
  for (const c of conversations) {
    const current = addressOf(c);
    if (current && sameAddress(current, address)) return conversationLabel(c);
  }
  return t(m('Conversation {thread} on connection {connection}', {thread:address.threadId, connection:compact ? address.connectionId.slice(0, 8) : address.connectionId}));
}
let forwarding = false;
function handoffPreview(packet: Handoff) {
  const view = node('div', 'handoff-review'), to = addressLabel(packet.to);
  view.append(node('p', '', m('From {sender}', {sender:addressLabel(packet.from)})),
    node('p', '', m('To {recipient}', {recipient:to})), node('pre', 'handoff-text', packet.text));
  const peer = [...conversations].find(c => c.thread === packet.to.threadId && c.connectionId === packet.to.connectionId);
  view.append(node('p', 'muted', peer && providers.get(peer.provider)?.capabilities.reviewedTools ?
    m('The recipient can request this inbox with verum_inbox in its next turn.') :
    m('Delivery adds this message to the inbox. Insert its quote into a draft to include it in a new prompt.')));
  return view;
}
async function forwardMessage(sender: Conversation, seq: number, turnId: string, itemId: string, text: string) {
  const from = addressOf(sender);
  const peers = [...conversations].filter(c => c !== sender && addressOf(c));
  if (forwarding || selected !== sender || !from || !peers.length) return;
  forwarding = true;
  try {
    const form = node('div', 'handoff-review');
    const label = node('label', '', m('Recipient')), select = node('select');
    select.id = 'handoff-recipient'; label.htmlFor = select.id;
    for (const [i, peer] of peers.entries()) select.add(new Option(conversationLabel(peer), String(i)));
    form.append(node('p', '', m('From {sender}', {sender:conversationLabel(sender)})), label, select);
    if (await dialog(m('Forward message'), form, [{value:'cancel',label:m('Cancel')},{value:'preview',label:m('Review message'),primary:true}]) !== 'preview') return;
    const recipient = peers[select.selectedIndex], to = recipient && addressOf(recipient);
    if (!to || selected !== sender || !addressOf(sender)) throw new Error(t(m('The sender or recipient connection has changed.')));
    const request = { from, to, seq };
    const live = () => {
      const a = addressOf(sender), b = addressOf(recipient);
      return selected === sender && !!a && !!b && sameAddress(a, from) && sameAddress(b, to);
    };
    const raw = await api('agent.handoff.preview', request).catch(error => { throw new Error(t(m('Message preview unavailable. {error}', {error:errorText(error)}))); });
    const packet = await verifiedHandoff(raw, request);
    if (!live()) throw new Error(t(m('The sender or recipient connection has changed.')));
    if (!packet || packet.turnId !== turnId || packet.itemId !== itemId || packet.text !== text) throw new Error(t(m('The host could not verify this exact message.')));
    if (await dialog(m('Send this message?'), handoffPreview(packet), [{value:'cancel',label:m('Cancel')},{value:'send',label:m('Send to inbox'),primary:true}]) !== 'send') return;
    if (!live()) throw new Error(t(m('The sender or recipient connection has changed.')));
    const result = await api('agent.handoff.send', {id:packet.id}).catch(error => { throw new Error(t(m('Delivery could not be confirmed: {error}', {error:errorText(error)}))); });
    const delivered = await verifiedHandoff(result, request);
    if (!delivered || delivered.id !== packet.id || delivered.itemId !== itemId || delivered.turnId !== turnId || delivered.text !== text)
      throw new Error(t(m('Delivery could not be verified. Refresh shared messages to check the inbox.')));
    if (live()) {
      notice(m('Delivered to {recipient}.', {recipient:conversationLabel(recipient)}));
      if ($<HTMLDetailsElement>('agent-mailbox').open) await loadMailbox(sender);
    }
  } finally { forwarding = false; }
}
function visibleMailboxScope(c: Conversation) {
  return mailboxScope === 'conversation' && addressOf(c) ? 'conversation' : 'project';
}
function renderMailbox(c: Conversation, error?: string) {
  if (c !== selected) return;
  const body = $('mailbox-body'), owner = addressOf(c);
  const scope = visibleMailboxScope(c), project = scope === 'project', state = project ? archive : c;
  $<HTMLSelectElement>('mailbox-scope').value = scope;
  body.replaceChildren();
  body.append(button(m('Refresh'), () => loadMailbox(c), 'quiet-button'));
  if (error) body.append(node('p', 'preview-error', m('Shared messages unavailable: {error}', {error})));
  else if (!state.sharedMessages.length) body.append(node('p', 'muted', state.mailboxLoaded ? m('No shared messages.') : m('Loading shared messages…')));
  for (const message of state.sharedMessages) {
    const incoming = !!owner && sameAddress(message.to, owner);
    const row = node('details', 'shared-message');
    const summary = project ? m('{sender} → {recipient}', {sender:addressLabel(message.from, true),recipient:addressLabel(message.to, true)}) :
      incoming ? m('From {sender}', {sender:addressLabel(message.from)}) : m('To {recipient}', {recipient:addressLabel(message.to)});
    row.append(node('summary', '', summary),
      node('pre', 'handoff-text', message.text));
    if (project || incoming) row.append(button(m('Insert quote into draft'), () => {
      const current = addressOf(selected);
      if (selected !== c || visibleMailboxScope(c) !== scope || (!project && (!current || !sameAddress(current, message.to)))) return;
      const quote = quotedHandoff(message, t(m('Quoted message from {sender}', {sender:addressLabel(message.from)})));
      composer.value += (composer.value ? '\n\n' : '') + quote; c.draft = composer.value; composer.focus();
    }, 'quiet-button'));
    body.append(row);
  }
  if (state.nextShared) body.append(button(m('Load more'), () => loadMailbox(c, true), 'quiet-button'));
}
async function loadMailbox(c: Conversation, more = false) {
  const owner = addressOf(c);
  const scope = visibleMailboxScope(c), project = scope === 'project', state = project ? archive : c;
  if (selected !== c) return;
  const revision = ++state.mailboxRequest, after = more ? state.nextShared : null;
  const live = () => selected === c && visibleMailboxScope(c) === scope && revision === state.mailboxRequest;
  try {
    const page = await api<{messages:unknown[]; next:string|null}>(project ? 'agent.handoff.history' : 'agent.handoff.list',
      { ...(project ? {} : owner), ...(after ? {after} : {}) });
    if (!Array.isArray(page.messages) || (page.next !== null && typeof page.next !== 'string')) throw new Error(t(m('The host could not verify these shared messages.')));
    const messages = await Promise.all(page.messages.map(message => verifiedHandoff(message)));
    if (!live()) return;
    const checked: Handoff[] = [];
    for (const message of messages) {
      if (!message || (!project && (!owner || !(sameAddress(owner, message.from) || sameAddress(owner, message.to))))) throw new Error(t(m('The host could not verify these shared messages.')));
      checked.push(message);
    }
    state.sharedMessages = more ? [...state.sharedMessages, ...checked] : checked; state.nextShared = page.next; state.mailboxLoaded = true;
    renderMailbox(c);
  } catch (error) {
    if (!live()) return;
    renderMailbox(c, errorText(error));
  }
}
$('agent-mailbox').addEventListener('toggle', () => { if ($<HTMLDetailsElement>('agent-mailbox').open) void loadMailbox(selected); });
$('mailbox-scope').addEventListener('change', () => {
  mailboxScope = $<HTMLSelectElement>('mailbox-scope').value;
  renderMailbox(selected); void loadMailbox(selected);
});
function showApproval(c: Conversation, reviewId: string, method: string, params: Record<string, unknown>, hostKind: unknown) {
  if (c.reviews.has(reviewId)) return;
  const owner = typeof params.threadId === 'string' ? params.threadId : null;
  if (owner !== null && owner !== c.thread) return;
  const connection = c.connectionId;
  const kind = approvalKind(method, hostKind);
  const needsPreview = kind === 'execution' || kind === 'handoff' || kind === 'source';
  const readHeading = params.tool === 'verum_inbox' ? m('Review inbox access') : params.tool === 'verum_action_sequence' ? m('Review action-order inspection') :
    params.tool === 'verum_analyze' ? m('Review language analysis') : m('Review a workspace read');
  const readAction = params.tool === 'verum_action_sequence' ? m('Allow inspection') :
    params.tool === 'verum_analyze' ? m('Allow analysis') : m('Allow read');
  const args = kind === 'execution' ? {} : parseArguments(params.arguments);
  const card = node('section', 'approval'); setAttribute(card, 'aria-label', m('Agent request awaiting review'));
  card.append(node('div', 'approval-heading', kind === 'source' ? m('Review a source proposal') : kind === 'execution' ? m('Review a Verum operation') : kind === 'handoff' ? m('Review message transfer') : kind === 'read' ? readHeading : m('Unsupported agent request')));
  const content = node('div', 'approval-content');
  let reviewAvailable = owner !== null && !needsPreview && kind !== 'unsupported';
  if (needsPreview && !owner) {
    content.append(node('p', 'preview-error', kind === 'handoff' ? m('The sender or recipient connection has changed.')
      : kind === 'source' ? m('The source proposal is missing its conversation ID.') : m('The execution request is missing its conversation ID.')));
  } else if (!needsPreview || kind === 'source') {
    content.append(node('p', '', kind === 'unsupported' ? m('This request is outside the Verum tool boundary. Decline it to let the agent continue.') : `${String(params.tool || method)}${typeof args.path === 'string' ? ` · ${args.path}` : ''}`));
  }
  let gateBlocked = false;
  let gateOverride = false;
  if (!needsPreview) appendDetails(content, m('Request details'), params, 'request', kind === 'read');
  const actions = node('div', 'approval-actions');
  const waiting = m('Awaiting your decision. No requested action has been approved.');
  const loading = kind === 'source' ? m('Checking the proposed edit…')
    : kind === 'handoff' ? m('Loading message preview…') : m('Loading execution plan…');
  const status = node('div', 'approval-status', needsPreview && owner ? loading : waiting);
  let handoffTarget: Conversation | undefined;
  let targetRetired = false;
  const targetIsLive = () => !targetRetired && (!handoffTarget || !!addressOf(handoffTarget));
  const entry: PendingAgentReview = { card, expire, responding: false };
  const current = () => conversations.has(c) && connection === sessionFor(c)?.id && (owner === null || owner === c.thread);
  const pending = () => current() && c.reviews.get(reviewId) === entry;
  function invalidateTarget(id: string) {
    if (kind !== 'handoff' || args.connectionId !== id) return;
    targetRetired = true;
    reviewAvailable = false; approve.remove();
    content.replaceChildren(node('p', 'preview-error', m('The sender or recipient connection has changed.')));
    retiredReviewTargets.delete(invalidateTarget);
  }
  function expire() {
    retiredReviewTargets.delete(invalidateTarget);
    if (c.reviews.get(reviewId) === entry) c.reviews.delete(reviewId);
    actions.querySelectorAll('button').forEach(button => { button.disabled = true; });
    if (!entry.responding) setText(status, m('This review is no longer pending.'));
    agentState();
  }
  async function respond(approved: boolean) {
    if (entry.responding || c !== selected || !pending() || (approved && (!reviewAvailable || !targetIsLive() || (gateBlocked && !gateOverride)))) return;
    entry.responding = true;
    agentState();
    actions.querySelectorAll('button').forEach(button => { button.disabled = true; });
    setText(status, approved ? m('Approved · waiting for the tool result…') : m('Declining request…'));
    let result: unknown;
    try { result = await api('agent.respond', { connectionId:connection, reviewId, threadId:owner, result:approvalReply(method, approved, gateOverride) }); }
    catch (error) {
      entry.responding = false;
      if (pending()) {
        setText(status, m('Request response failed: {error}', { error: errorText(error) }));
        actions.querySelectorAll('button').forEach(button => { button.disabled = false; });
        approve.disabled = gateBlocked && !gateOverride;
      } else setText(status, m('This review is no longer pending.'));
      agentState();
      return;
    }
    if (!current()) return;
    try {
      const response = parseArguments(result);
      setText(status, !approved ? m('Request declined.') : response.success === true ? m('Tool completed. Its result is available below.') : response.success === false ? m('The tool reported a failure. Inspect the response below.') : m('Approval delivered. Inspect the tool result and evidence before treating the request as successful.'));
      if (result !== undefined && result !== null) appendDetails(content, m('Tool response'), result, 'response');
      retiredReviewTargets.delete(invalidateTarget);
      if (c.reviews.get(reviewId) === entry) c.reviews.delete(reviewId);
      agentState();
      if (approved && kind === 'execution' && connection && owner && typeof params.turnId === 'string') {
        const review = { connection, conversation: owner, turn: params.turnId, review_id: reviewId };
        const id = reviewedOperationId(response.tool_result, review);
        if (id) actions.replaceChildren(button(m('Open operation receipt'),
          () => openReviewedReceipt(id, review, () => current() && c === selected), 'quiet-button'));
      }
      if (approved && kind === 'source' && typeof args.path === 'string') {
        if (response.success === true) invalidateSavedLint([args.path]);
        await refreshFiles();
        if (!switching && args.path === currentPath && !dirty()) {
          await replaceDocument(() => api<SourceFile>('workspace.read', { path: args.path }));
        }
      }
      if (approved && kind === 'handoff' && response.success === true && $<HTMLDetailsElement>('agent-mailbox').open) await loadMailbox(c);
      await refreshOperations();
    } catch (error) { status.append(node('p', '', m('Refresh unavailable: {error}', { error: errorText(error) }))); }
  }
  const approve = button(kind === 'source' ? m('Accept edit') : kind === 'read' ? readAction : kind === 'handoff' ? m('Send to inbox') : m('Approve operation'), () => respond(true), 'button primary');
  actions.append(button(m('Decline'), () => respond(false)));
  if (reviewAvailable) actions.append(approve);
  if (!current()) return;
  c.reviews.set(reviewId, entry);
  if (kind === 'handoff') retiredReviewTargets.add(invalidateTarget);
  card.append(content, actions, status); c.log.append(card); agentState();
  announce(m('Agent request awaiting your review'));
  // Keep polling while the host resolves the plan. A recovered request can
  // expire, be declined, or lose its connection before its preview arrives.
  if (needsPreview && owner) void loadPreview(owner);
  async function sourcePreview() {
    const { path, source, expected_hash: expected } = args;
    if (params.tool !== 'verum_propose' || typeof path !== 'string' || !path || typeof source !== 'string' ||
        !(expected === null || (typeof expected === 'string' && expected.length))) {
      throw new Error(t(m('Incomplete source proposal.')));
    }
    let before: string | undefined;
    if (expected !== null) {
      const file = await api<SourceFile>('workspace.read', { path });
      if (!pending()) return null;
      if (file.hash !== expected) throw new Error(t(m('The saved file no longer matches the proposed revision.')));
      before = file.source;
    }
    const verdict = await api<ProposalVerdict>('proposal.verify', { path, source, before });
    if (!pending()) return null;
    if (!['pass', 'warn', 'block'].includes(verdict.verdict)) throw new Error(t(m('Unknown verification verdict.')));
    const view = document.createDocumentFragment();
    if (path === currentPath && dirty()) view.append(node('p', '', m('You have unsaved editor changes. Accepting writes the file on disk; your editor draft will be preserved.')));
    if (expected === null) view.append(node('p', '', m('(A new file is proposed; the server will check that it does not already exist.)')));
    view.append(renderVerdictCard(verdict));
    const diff = computeLineDiff(before ?? '', source);
    view.append(node('span', 'approval-source-label', m('Unified diff (+{added} / −{removed})', { added: diff.added, removed: diff.removed })));
    view.append(renderUnifiedDiff(diff, document));
    view.append(node('p', '', m('Expected file revision: {revision}', { revision: expected ?? m('new file') })));
    const check = verdict.type_check;
    gateBlocked = verdict.verdict === 'block' || !!(check && !check.ok && check.errors_after > check.errors_before);
    if (gateBlocked) {
      approve.disabled = true;
      const overrideWrap = node('label', 'verify-gate-override');
      const checkbox = document.createElement('input');
      checkbox.type = 'checkbox';
      checkbox.addEventListener('change', () => {
        gateOverride = checkbox.checked;
        approve.disabled = !gateOverride || entry.responding || !pending();
      });
      overrideWrap.append(checkbox, node('span', '', m('Override verification gate and accept anyway')));
      view.append(overrideWrap);
    }
    return view;
  }
  async function loadPreview(threadId: string) {
    try {
      let view: HTMLElement | DocumentFragment;
      if (kind === 'source') {
        const preview = await sourcePreview();
        if (!preview) return;
        view = preview;
      } else if (kind === 'handoff') {
        if (params.tool !== 'verum_handoff' || !connection || typeof args.connectionId !== 'string' || typeof args.threadId !== 'string' ||
            typeof args.seq !== 'number' || !Number.isSafeInteger(args.seq) || args.seq < 1 || Object.keys(args).length !== 3)
          throw new Error(t(m('The host could not verify this exact message.')));
        const selection = { from:{connectionId:connection, threadId}, to:{connectionId:args.connectionId,threadId:args.threadId}, seq:args.seq };
        handoffTarget = [...conversations].find(peer => peer.thread === args.threadId && peer.connectionId === args.connectionId);
        const packet = await verifiedHandoff(await api('agent.handoff.preview', selection), selection);
        if (!packet || !targetIsLive()) throw new Error(t(m('The host could not verify this exact message.')));
        view = handoffPreview(packet);
      } else {
        const preview = await api<ExecutionPreview>('agent.preview', { connectionId:connection, reviewId, threadId });
        if (!pending()) return;
        view = await executionPreviewView(preview);
      }
      if (!pending()) return;
      if (kind === 'source') content.append(view); else content.replaceChildren(view);
      reviewAvailable = true;
      approve.disabled = entry.responding || gateBlocked;
      actions.append(approve);
    } catch (error) {
      if (!pending()) return;
      if (kind === 'source') content.append(node('p', 'preview-error', m('Verification gate unavailable: {error}', { error: errorText(error) })));
      else content.replaceChildren(node('p', 'preview-error', kind === 'handoff' ? m('Message preview unavailable. {error}', {error:errorText(error)}) : m('Execution plan unavailable. {error}', { error: errorText(error) })));
    }
    if (!entry.responding) setText(status, waiting);
  }
}

bind('theme', () => {
  const modes = ['system', 'light', 'dark'];
  const next = modes[(modes.indexOf(localStorage.getItem('verum.studio.theme') || 'dark') + 1) % modes.length];
  editor.theme(applyTheme(next));
});
$('help').before(stdlibReportSection());
bind('settings', () => { setText($('connection-endpoint'), location.origin); $<HTMLDialogElement>('settings-dialog').showModal(); });
bind('settings-close', () => $<HTMLDialogElement>('settings-dialog').close());
bind('explain-close', () => $<HTMLDialogElement>('explain-dialog').close());
$('explain-dialog').addEventListener('click', event => {
  if (event.target === $('explain-dialog')) $<HTMLDialogElement>('explain-dialog').close();
});
function findProjectFile() { setPane('files'); input('file-filter').focus(); input('file-filter').select(); }
bind('command-palette', () => commands.palette());
bind('help', () => {
  $<HTMLDialogElement>('settings-dialog').close();
  commands.preferences();
});
const everywhere: CommandContext[] = ['workspace', 'editor', 'agent'];
function command(id: string, label: Content, shortcut: string, run: StudioCommand['run'], contexts = everywhere, enabled = () => true, controls?: string): StudioCommand {
  return { id, label: () => t(label), shortcut, run, contexts, enabled, controls };
}
function control(id: string, label: Content, shortcut = '', contexts = everywhere, available = () => true): StudioCommand {
  const run = actions.get(id); if (!run) throw new Error(`Missing command action: ${id}`);
  return command(id, label, shortcut, run, contexts, () => available() && !$<HTMLButtonElement>(id).disabled, `#${id}`);
}
function editorAction(run: StudioCommand['run']): StudioCommand['run'] {
  return () => { setPane('editor'); sourceView(); return run(); };
}
type DocumentSymbolItem = { name: string; detail?: string; kind?: number; range?: Range; selectionRange?: Range; location?: { uri: string; range: Range }; children?: DocumentSymbolItem[] };
function flattenSymbols(items: DocumentSymbolItem[], depth = 0): Array<{ name: string; detail: string; range: Range; depth: number }> {
  const out: Array<{ name: string; detail: string; range: Range; depth: number }> = [];
  for (const item of items) {
    const range = item.selectionRange ?? item.range ?? item.location?.range;
    if (range) out.push({ name: item.name, detail: item.detail || '', range, depth });
    if (item.children?.length) out.push(...flattenSymbols(item.children, depth + 1));
  }
  return out;
}
async function showDocumentSymbols() {
  if (!currentPath.endsWith('.vr')) return;
  const revision = languageRevision();
  const reply = await languageRequest<DocumentSymbolItem[] | null>(revision, 'textDocument/documentSymbol', {});
  if (!sameRevision(revision, languageRevision())) return;
  const symbols = flattenSymbols(Array.isArray(reply.result) ? reply.result : []);
  const box = node('div', 'studio-picker');
  const filter = document.createElement('input');
  filter.type = 'search'; filter.placeholder = t(m('Filter symbols…')); filter.autocomplete = 'off';
  const list = node('div', 'studio-picker-list');
  let chosen: Range | null = null;
  const render = () => {
    const q = filter.value.trim().toLowerCase();
    list.replaceChildren();
    const filtered = q ? symbols.filter(s => s.name.toLowerCase().includes(q) || s.detail.toLowerCase().includes(q)) : symbols;
    if (!filtered.length) { list.append(node('p', 'muted', m('No symbols found in this document.'))); return; }
    for (const sym of filtered) {
      const row = document.createElement('button');
      row.type = 'button'; row.className = 'studio-picker-item';
      const name = document.createElement('span');
      name.textContent = `${'  '.repeat(sym.depth)}${sym.name}`;
      const meta = document.createElement('span');
      meta.className = 'studio-picker-meta';
      meta.textContent = `${sym.detail ? `${sym.detail} · ` : ''}Ln ${sym.range.start.line + 1}`;
      row.append(name, meta);
      row.addEventListener('click', () => { chosen = sym.range; $<HTMLDialogElement>('dialog').close('select'); });
      list.append(row);
    }
  };
  filter.addEventListener('input', render);
  render();
  box.append(filter, list);
  const res = await dialog(m('Go to symbol · {path}', { path: currentPath }), box, [{ value: 'cancel', label: m('Close') }]);
  if (res === 'select' && chosen) showRange(chosen);
}
function editSession(currentFinding?: () => boolean) {
  const revision = languageRevision(), document = documentRevision();
  const root = $('workspace-root').dataset.root || '';
  function check() {
    if (!isConnected() || !sameDocumentRevision(document, documentRevision()) ||
        !sameRevision(revision, languageRevision()) || root !== ($('workspace-root').dataset.root || '')) {
      throw new Error(t(m('The document changed. Request the edit again.')));
    }
    if (currentFinding && !currentFinding()) {
      throw new Error(t(m('Diagnostics changed. Select a current finding.')));
    }
  }
  async function checkResponse(hash: string) {
    if (await sha256(revision.source) !== hash) throw new Error(t(m('The document changed. Request the edit again.')));
    check();
  }
  async function apply(edit: unknown, title: Content, message: Content, event: string) {
    check();
    const changes = documentEditChanges(revision, root, edit);
    if (!changes?.length) {
      notice(m('Studio can only apply a complete edit for the current file. Nothing changed.'));
      return 0;
    }
    if (!await reviewEdits(title, revision.path, message, revision.source, changes)) return 0;
    check();
    editor.applyEdits(changes, event);
    return changes.length;
  }
  return { revision, root, check, checkResponse, apply };
}
async function showCodeActions(finding?: { diagnostic: Analysis['diagnostics'][number]; current: () => boolean; fix?: SuggestedEdit }) {
  if (!projectSource()) return;
  const session = editSession(finding?.current), { revision } = session;
  const sel = editor.selection();
  const from = Math.min(sel.anchor, sel.head), to = Math.max(sel.anchor, sel.head);
  // Two findings can overlap or have identical messages. A row addresses
  // only its own diagnostic, even when the editor selection is elsewhere.
  const range: Range = finding?.diagnostic.range ??
    { start: positionAt(revision.source, from), end: positionAt(revision.source, to) };
  const diagnostics = finding ? [finding.diagnostic] : diagnosticsAt(currentAnalysis?.diagnostics ?? [], range);
  const reply = await languageRequest<CodeActionItem[] | null>(revision, 'textDocument/codeAction', { range, diagnostics });
  await session.checkResponse(reply.source_hash);
  const items = Array.isArray(reply.result) ? reply.result : [];
  let chosen: CodeActionItem;
  if (finding?.fix) {
    const item = currentSuggestedAction(revision, session.root, finding.fix, items);
    if (!item) {
      notice(m('Diagnostics changed. Select a current finding.'));
      return;
    }
    chosen = item;
  } else {
    if (!items.length) {
      announce(finding ? m('No code actions available for this diagnostic.') : m('No code actions available at cursor.'));
      return;
    }
    const box = node('div', 'studio-picker');
    const list = node('div', 'studio-picker-list');
    const picked: { value: CodeActionItem | null } = { value: null };
    for (const item of items) {
      const row = document.createElement('button');
      row.type = 'button'; row.className = 'studio-picker-item';
      const title = document.createElement('span'); title.textContent = item.title;
      const meta = document.createElement('span'); meta.className = 'studio-picker-meta'; meta.textContent = item.kind || 'action';
      row.append(title, meta);
      row.addEventListener('click', () => { picked.value = item; $<HTMLDialogElement>('dialog').close('apply'); });
      list.append(row);
    }
    box.append(list);
    const res = await dialog(m('Code actions'), box, [{ value: 'cancel', label: m('Cancel') }]);
    if (res !== 'apply' || !picked.value) return;
    chosen = picked.value;
  }
  if (chosen.command != null || chosen.disabled != null || !chosen.edit) {
    notice(m('This action cannot be applied as a text edit.'));
    return;
  }
  if (await session.apply(chosen.edit, m('Code actions'), chosen.title, 'input.codeAction')) {
    announce(m('Applied: {title}', { title: chosen.title }));
  }
}
async function showReferences() {
  if (!projectSource()) return;
  const revision = languageRevision();
  const pos = positionAt(revision.source, editor.selection().head);
  const reply = await languageRequest<Array<{ uri: string; range: Range }> | null>(revision, 'textDocument/references', { position: pos, includeDeclaration: true });
  if (!sameRevision(revision, languageRevision())) return;
  const refs = Array.isArray(reply.result) ? reply.result : [];
  const box = node('div', 'studio-picker');
  const list = node('div', 'studio-picker-list');
  let chosen: { uri: string; range: Range } | null = null;
  if (!refs.length) {
    list.append(node('p', 'muted', m('No references found at cursor.')));
  } else {
    const root = $('workspace-root').dataset.root || '';
    for (const loc of refs) {
      const rel = workspaceFilePath(loc.uri, root) ?? loc.uri;
      const row = document.createElement('button');
      row.type = 'button'; row.className = 'studio-picker-item';
      const pathSpan = document.createElement('span'); pathSpan.textContent = rel;
      const meta = document.createElement('span'); meta.className = 'studio-picker-meta';
      meta.textContent = `Ln ${loc.range.start.line + 1}, Col ${loc.range.start.character + 1}`;
      row.append(pathSpan, meta);
      row.addEventListener('click', () => { chosen = loc; $<HTMLDialogElement>('dialog').close('go'); });
      list.append(row);
    }
  }
  box.append(list);
  const res = await dialog(m('References ({count})', { count: refs.length }), box, [{ value: 'cancel', label: m('Close') }]);
  if (res === 'go' && chosen) await navigateDefinition(chosen);
}
type HierarchyItem = { name: string; detail?: string; uri: string; range: Range; selectionRange: Range };
async function showCallHierarchy() {
  if (!projectSource()) return;
  const revision = languageRevision();
  const pos = positionAt(revision.source, editor.selection().head);
  const prep = await languageRequest<HierarchyItem[] | null>(revision, 'textDocument/prepareCallHierarchy', pos);
  if (!sameRevision(revision, languageRevision())) return;
  const roots = Array.isArray(prep.result) ? prep.result : [];
  if (!roots.length) { announce(m('No callable symbol found at cursor.')); return; }
  const item = roots[0];
  const [inc, out] = await Promise.all([
    languageRequest<Array<{ from: HierarchyItem; fromRanges: Range[] }> | null>(revision, 'callHierarchy/incomingCalls', { item }).catch(() => null),
    languageRequest<Array<{ to: HierarchyItem; fromRanges: Range[] }> | null>(revision, 'callHierarchy/outgoingCalls', { item }).catch(() => null),
  ]);
  if (!sameRevision(revision, languageRevision())) return;
  const box = node('div', 'studio-picker');
  const list = node('div', 'studio-picker-list');
  let chosen: { uri: string; range: Range } | null = null;
  const root = $('workspace-root').dataset.root || '';
  const appendSection = (heading: string, entries: HierarchyItem[]) => {
    const h = document.createElement('p'); h.className = 'muted'; h.textContent = heading; list.append(h);
    if (!entries.length) { list.append(node('p', 'muted', m('None.'))); return; }
    for (const entry of entries) {
      const row = document.createElement('button');
      row.type = 'button'; row.className = 'studio-picker-item';
      const title = document.createElement('span'); title.textContent = entry.name;
      const meta = document.createElement('span'); meta.className = 'studio-picker-meta';
      const rel = workspaceFilePath(entry.uri, root) ?? entry.uri;
      meta.textContent = `${rel}:${entry.selectionRange.start.line + 1}`;
      row.append(title, meta);
      row.addEventListener('click', () => { chosen = { uri: entry.uri, range: entry.selectionRange }; $<HTMLDialogElement>('dialog').close('go'); });
      list.append(row);
    }
  };
  appendSection(t(m('Incoming callers')), (Array.isArray(inc?.result) ? inc.result : []).map(c => c.from));
  appendSection(t(m('Outgoing callees')), (Array.isArray(out?.result) ? out.result : []).map(c => c.to));
  box.append(list);
  const res = await dialog(m('Call hierarchy: {name}', { name: item.name }), box, [{ value: 'cancel', label: m('Close') }]);
  if (res === 'go' && chosen) await navigateDefinition(chosen);
}
async function showTypeHierarchy() {
  if (!projectSource()) return;
  const revision = languageRevision();
  const pos = positionAt(revision.source, editor.selection().head);
  const prep = await languageRequest<HierarchyItem[] | null>(revision, 'textDocument/prepareTypeHierarchy', pos);
  if (!sameRevision(revision, languageRevision())) return;
  const roots = Array.isArray(prep.result) ? prep.result : [];
  if (!roots.length) { announce(m('No type or protocol found at cursor.')); return; }
  const item = roots[0];
  const [supers, subs] = await Promise.all([
    languageRequest<HierarchyItem[] | null>(revision, 'typeHierarchy/supertypes', { item }).catch(() => null),
    languageRequest<HierarchyItem[] | null>(revision, 'typeHierarchy/subtypes', { item }).catch(() => null),
  ]);
  if (!sameRevision(revision, languageRevision())) return;
  const box = node('div', 'studio-picker');
  const list = node('div', 'studio-picker-list');
  let chosen: { uri: string; range: Range } | null = null;
  const root = $('workspace-root').dataset.root || '';
  const appendSection = (heading: string, entries: HierarchyItem[]) => {
    const h = document.createElement('p'); h.className = 'muted'; h.textContent = heading; list.append(h);
    if (!entries.length) { list.append(node('p', 'muted', m('None.'))); return; }
    for (const entry of entries) {
      const row = document.createElement('button');
      row.type = 'button'; row.className = 'studio-picker-item';
      const title = document.createElement('span'); title.textContent = entry.name;
      const meta = document.createElement('span'); meta.className = 'studio-picker-meta';
      const rel = workspaceFilePath(entry.uri, root) ?? entry.uri;
      meta.textContent = `${rel}:${entry.selectionRange.start.line + 1}`;
      row.append(title, meta);
      row.addEventListener('click', () => { chosen = { uri: entry.uri, range: entry.selectionRange }; $<HTMLDialogElement>('dialog').close('go'); });
      list.append(row);
    }
  };
  appendSection(t(m('Supertypes / Protocols')), Array.isArray(supers?.result) ? supers.result : []);
  appendSection(t(m('Subtypes / Implementors')), Array.isArray(subs?.result) ? subs.result : []);
  box.append(list);
  const res = await dialog(m('Type hierarchy: {name}', { name: item.name }), box, [{ value: 'cancel', label: m('Close') }]);
  if (res === 'go' && chosen) await navigateDefinition(chosen);
}
async function renameSymbol() {
  if (!projectSource()) return;
  const session = editSession(), { revision } = session;
  const pos = positionAt(revision.source, editor.selection().head);
  const box = node('div');
  const label = node('label', '', m('New symbol name'));
  const field = document.createElement('input'); field.autocomplete = 'off'; field.spellcheck = false;
  label.append(field); box.append(label);
  const res = await dialog(m('Rename symbol'), box, [{ value: 'cancel', label: m('Cancel') }, { value: 'rename', label: m('Rename'), primary: true }]);
  const newName = field.value.trim();
  if (res !== 'rename' || !newName) return;
  session.check();
  const reply = await languageRequest<unknown>(revision, 'textDocument/rename', { position: pos, newName });
  await session.checkResponse(reply.source_hash);
  if (reply.result == null) { announce(m('No editable occurrences found in current file.')); return; }
  const workspaceEdits = workspaceEditChanges(session.root, reply.result);
  if (!workspaceEdits || !workspaceEdits.length) {
    announce(m('No editable occurrences found in current file.'));
    return;
  }
  if (workspaceEdits.length === 1 && workspaceEdits[0].path === revision.path) {
    const applied = await session.apply(reply.result, m('Rename symbol'), m('New name · {name}', { name: newName }), 'input.rename');
    if (applied) announce(m('Renamed {count} occurrences to {name}.', { count: applied, name: newName }));
    return;
  }
  if (dirty() && workspaceEdits.some(entry => entry.path === currentPath)) {
    notice(m('Save current changes before applying a multi-file rename.'));
    return;
  }
  const batch: Array<{ path: string; source: string; expected: string }> = [];
  const preview = node('div', 'lint-preview');
  let totalEdits = 0;
  for (const entry of workspaceEdits) {
    const disk = await api<SourceFile>('document.read', { path: entry.path });
    const changes = textEditChanges(disk.source, entry.edits);
    if (!changes?.length) {
      notice(m('Invalid or stale rename edits for {path}.', { path: entry.path }));
      return;
    }
    let next = disk.source;
    for (let i = changes.length - 1; i >= 0; i--) {
      const ch = changes[i];
      next = next.slice(0, ch.from) + ch.insert + next.slice(ch.to);
    }
    totalEdits += changes.length;
    batch.push({ path: entry.path, source: next, expected: disk.hash });
    const heading = node('p', '', `${entry.path} (${changes.length})`);
    const diff = computeLineDiff(disk.source, next);
    preview.append(heading, renderUnifiedDiff(diff, document));
  }
  preview.prepend(node('p', 'muted', m('Rename to {name}: {count} occurrences across {files} files', {
    name: newName,
    count: totalEdits,
    files: batch.length,
  })));
  const confirm = await dialog(m('Multi-file rename'), preview, [
    { value: 'cancel', label: m('Cancel') },
    { value: 'apply', label: m('Apply across {files} files', { files: batch.length }), primary: true },
  ]);
  if (confirm !== 'apply') return;
  const resp = await api<{ files: SourceFile[]; count: number }>('workspace.apply_edits', {
    edits: batch,
    label: `Rename symbol → ${newName}`,
  });
  const touched = batch.map(item => item.path);
  invalidateSavedLint(touched);
  for (const updated of resp.files ?? []) {
    if (updated.path === currentPath) {
      loadDocument(updated.path, updated.source, updated.hash);
    } else {
      const tab = tabs.get(updated.path);
      if (tab) {
        tab.snapshot = null;
        tabs.markSaved(updated.path, updated.source, updated.hash);
      }
    }
  }
  await refreshFiles();
  announce(m('Renamed {count} occurrences across {files} files to {name}.', {
    count: totalEdits,
    files: batch.length,
    name: newName,
  }));
}
async function inferRefinementAtCursor() {
  if (!projectSource()) return;
  const revision = languageRevision();
  const pos = positionAt(revision.source, editor.selection().head);
  const reply = await languageRequest<{ refinement?: string; predicate?: string; message?: string } | null>(revision, 'verum/inferRefinement', { position: pos });
  const box = node('div', 'studio-picker');
  const payload = reply.result;
  const text = payload?.refinement ?? payload?.predicate ?? payload?.message ?? pretty(payload ?? {});
  box.append(node('pre', 'inspect-obligation', text));
  await dialog(m('Inferred refinement'), box, [{ value: 'close', label: m('Done'), primary: true }]);
}
async function showWorkspaceSymbols() {
  const box = node('div', 'studio-picker');
  const queryInput = document.createElement('input');
  queryInput.type = 'search';
  queryInput.placeholder = t(m('Filter symbols…'));
  queryInput.autocomplete = 'off';
  const list = node('div', 'studio-picker-list');
  let chosen: SourceLocation | null = null;
  type WsSymbol = { name: string; containerName?: string; location?: SourceLocation };
  async function search(q: string) {
    const rev = languageRevision();
    const reply = await languageRequest<WsSymbol[] | null>(rev, 'workspace/symbol', { query: q });
    const items = Array.isArray(reply.result) ? reply.result : [];
    list.replaceChildren();
    if (!items.length) {
      list.append(node('p', 'muted', m('No workspace symbols found.')));
      return;
    }
    const root = $('workspace-root').dataset.root || '';
    for (const sym of items.slice(0, 100)) {
      if (!sym.location) continue;
      const row = document.createElement('button');
      row.type = 'button'; row.className = 'studio-picker-item';
      const title = document.createElement('span');
      title.textContent = sym.containerName ? `${sym.containerName} · ${sym.name}` : sym.name;
      const rel = workspaceFilePath(sym.location.uri, root) ?? sym.location.uri;
      const meta = document.createElement('span');
      meta.className = 'studio-picker-meta';
      meta.textContent = `${rel}:${sym.location.range.start.line + 1}`;
      row.append(title, meta);
      row.addEventListener('click', () => { chosen = sym.location!; $<HTMLDialogElement>('dialog').close('go'); });
      list.append(row);
    }
  }
  let timer = 0;
  queryInput.addEventListener('input', () => {
    window.clearTimeout(timer);
    timer = window.setTimeout(() => { void search(queryInput.value.trim()).catch(fail); }, 120);
  });
  void search('').catch(fail);
  box.append(queryInput, list);
  const res = await dialog(m('Go to symbol in workspace'), box, [{ value: 'cancel', label: m('Close') }]);
  if (res === 'go' && chosen) await navigateDefinition(chosen);
}
async function runFilteredTests() {
  const box = node('div');
  const label = node('label', '', m('Test filter'));
  const field = document.createElement('input');
  field.placeholder = 'test_name';
  field.autocomplete = 'off';
  field.spellcheck = false;
  label.append(field); box.append(label);
  if (await dialog(m('Run filtered tests…'), box, [{ value: 'cancel', label: m('Cancel') }, { value: 'run', label: m('Run test suite'), primary: true }]) !== 'run') return;
  await startOperation('test', false, field.value.trim() || undefined);
}
async function inspectCbgrEscapeAnalysis() {
  if (!projectSource()) return;
  const revision = languageRevision();
  const pos = positionAt(revision.source, editor.selection().head);
  const reply = await languageRequest<{ markdown?: string; tier?: string; derefCostNs?: number; promotable?: boolean }>(revision, 'verum/getEscapeAnalysis', pos);
  const box = node('div', 'studio-picker');
  box.append(renderMarkdown(reply.result?.markdown || 'No CBGR reference at cursor.', document, 'agent-markdown'));
  await dialog(m('CBGR escape analysis'), box, [{ value: 'close', label: m('Done'), primary: true }]);
}
type GrepResp = { matches: Array<{ path: string; line: number; column: number; text: string }>; files_searched: number; truncated: boolean };
function searchToggleActive(id: string) {
  return $(id).getAttribute('aria-pressed') === 'true';
}
async function runWorkspaceSearch() {
  if (!isConnected()) return;
  const q = input('search-query').value.trim();
  const results = $('search-results');
  if (!q) {
    setText($('search-count'), '0');
    setText($('search-status'), m('Enter a query and press Search.'));
    results.replaceChildren();
    return;
  }
  const caseSensitive = searchToggleActive('search-case');
  const regex = searchToggleActive('search-regex');
  const wholeWord = searchToggleActive('search-word');
  const pathFilter = input('search-path').value.trim();
  setText($('search-status'), m('Searching…'));
  const resp = await api<GrepResp>('workspace.grep', {
    query: q,
    caseSensitive,
    regex,
    wholeWord,
    ...(pathFilter ? { path: pathFilter } : {}),
    max_matches: 250,
  });
  setText($('search-count'), String(resp.matches.length));
  setText($('search-status'), m('{count} matches across {files} files{trunc}', {
    count: resp.matches.length,
    files: resp.files_searched,
    trunc: resp.truncated ? ' (truncated)' : '',
  }));
  results.replaceChildren();
  if (!resp.matches.length) {
    results.append(node('p', 'muted', m('No matches found.')));
    return;
  }
  for (const match of resp.matches) {
    const item = document.createElement('button');
    item.type = 'button';
    item.className = 'search-result-row';
    const meta = node('span', 'studio-picker-meta', `${match.path}:${match.line}:${match.column}`);
    const preview = node('code', 'search-result-text', match.text);
    item.append(meta, preview);
    item.addEventListener('click', () => {
      void openFile(match.path).then(opened => {
        if (!opened) return;
        const line = Math.max(0, match.line - 1);
        const col = Math.max(0, match.column - 1);
        showRange({ start: { line, character: col }, end: { line, character: col } });
      }).catch(fail);
    });
    results.append(item);
  }
}
for (const toggleId of ['search-case', 'search-regex', 'search-word']) {
  bind(toggleId, () => {
    const next = !searchToggleActive(toggleId);
    $(toggleId).setAttribute('aria-pressed', String(next));
    if (input('search-query').value.trim()) void runWorkspaceSearch().catch(fail);
  });
}
bind('search-run', runWorkspaceSearch);
input('search-query').addEventListener('keydown', event => {
  if (event.key === 'Enter') { event.preventDefault(); void runWorkspaceSearch().catch(fail); }
});
input('search-path').addEventListener('keydown', event => {
  if (event.key === 'Enter') { event.preventDefault(); void runWorkspaceSearch().catch(fail); }
});
async function grepWorkspace() {
  showResultTab('search');
  setPane('results');
  const sel = editor.selection();
  const from = Math.min(sel.anchor, sel.head), to = Math.max(sel.anchor, sel.head);
  if (to > from) {
    const selectedText = editor.source().slice(from, to);
    if (!selectedText.includes('\n') && selectedText.trim().length > 0 && selectedText.length <= 120) {
      input('search-query').value = selectedText.trim();
      void runWorkspaceSearch().catch(fail);
    }
  }
  input('search-query').focus();
  input('search-query').select();
}
async function createFolder() {
  const box = node('div');
  const label = node('label', '', m('Folder path'));
  const field = document.createElement('input'); field.placeholder = 'src/module'; field.autocomplete = 'off';
  label.append(field); box.append(label);
  if (await dialog(m('New folder'), box, [{ value: 'cancel', label: m('Cancel') }, { value: 'create', label: m('Create'), primary: true }]) !== 'create') return;
  const target = field.value.trim();
  if (!target) return;
  await api('workspace.mkdir', { path: target });
  await refreshFiles();
  announce(m('Created folder {path}', { path: target }));
}
async function renameCurrentFile() {
  if (!currentPath || savedHash === null) return;
  const box = node('div');
  const label = node('label', '', m('New path for {path}', { path: currentPath }));
  const field = document.createElement('input'); field.value = currentPath; field.autocomplete = 'off';
  label.append(field); box.append(label);
  if (await dialog(m('Rename file'), box, [{ value: 'cancel', label: m('Cancel') }, { value: 'rename', label: m('Rename'), primary: true }]) !== 'rename') return;
  const next = field.value.trim();
  if (!next || next === currentPath) return;
  const from = currentPath;
  await api('workspace.rename', { from, to: next });
  invalidateSavedLint([from, next]);
  tacticDrafts.forget(tabs.get(from));
  tabs.rename(from, next);
  currentPath = next;
  editor.document(next);
  scheduleAnalysis(); scheduleInspectRefresh(80);
  updateDocumentState();
  await refreshFiles();
  announce(m('Renamed {from} → {to}', { from, to: next }));
}
async function deleteCurrentFile() {
  if (!currentPath || savedHash === null) return;
  const target = currentPath;
  if (await dialog(m('Delete {path}?', { path: target }), node('p', '', m('This removes the file from disk immediately.')), [{ value: 'cancel', label: m('Cancel') }, { value: 'delete', label: m('Delete'), primary: true }]) !== 'delete') return;
  await api('workspace.delete', { path: target });
  invalidateSavedLint([target]);
  await closeTab(target);
  await refreshFiles();
  announce(m('Deleted {path}', { path: target }));
}
async function commitStagedChanges() {
  const box = node('div');
  const label = node('label', '', m('Commit message'));
  const field = document.createElement('input'); field.placeholder = 'feat: describe your change'; field.autocomplete = 'off';
  label.append(field); box.append(label);
  if (await dialog(m('Git commit staged changes'), box, [{ value: 'cancel', label: m('Cancel') }, { value: 'commit', label: m('Commit'), primary: true }]) !== 'commit') return;
  const message = field.value.trim();
  if (!message) return;
  await api('workspace.git_commit', { message });
  await refreshFiles();
  announce(m('Committed staged changes.'));
}
type ProposalTypeCheckDelta = {
  ok: boolean;
  errors_before: number;
  errors_after: number;
  elapsed_ms: number;
  new_diagnostics: Array<{ line: number; column: number; code: string | null; message: string }>;
};
type ProposalVerdict = {
  verdict: 'pass' | 'warn' | 'block';
  findings: Array<{ code: string; severity: 'block' | 'warn'; symbol: string; message: string; detail: string }>;
  summary: { declarations_before: number; declarations_after: number; contracts_before: number; contracts_after: number; theorems_before: number; theorems_after: number; parse_errors: number };
  type_check?: ProposalTypeCheckDelta;
};
function renderVerdictCard(verdict: ProposalVerdict): HTMLElement {
  const card = node('div', `verify-gate verify-gate-${verdict.verdict}`);
  const header = node('div', 'verify-gate-header');
  const title = node('span', '', m('Anti-Reward-Hacking Gate'));
  const badgeLabel = verdict.verdict === 'pass' ? m('PASS') : verdict.verdict === 'warn' ? m('WARN') : m('BLOCKED');
  const badge = node('span', 'verify-gate-badge', badgeLabel);
  header.append(title, badge);
  card.append(header);
  card.append(node('p', 'muted', m('Contracts: {before} → {after} · Theorems: {tbefore} → {tafter}', {
    before: verdict.summary.contracts_before,
    after: verdict.summary.contracts_after,
    tbefore: verdict.summary.theorems_before,
    tafter: verdict.summary.theorems_after,
  })));
  if (verdict.type_check) {
    const tc = verdict.type_check;
    const delta = Math.max(0, tc.errors_after - tc.errors_before);
    card.append(node('p', tc.ok ? 'muted' : 'preview-error', tc.ok
      ? m('Type check: PASS ({ms} ms)', { ms: tc.elapsed_ms })
      : m('Type check: {errors} error(s) ({delta} new, {ms} ms)', { errors: tc.errors_after, delta, ms: tc.elapsed_ms })));
    for (const d of tc.new_diagnostics.slice(0, 8)) {
      const row = node('div', 'verify-gate-finding');
      const code = d.code ? `[${d.code}] ` : '';
      row.textContent = `Ln ${d.line}:${d.column} ${code}${d.message}`;
      card.append(row);
    }
  }
  if (verdict.findings.length === 0) {
    card.append(node('p', 'muted', m('No anti-reward-hacking violations found.')));
  } else {
    for (const f of verdict.findings) {
      const row = node('div', 'verify-gate-finding');
      const line = document.createElement('div');
      const code = document.createElement('span'); code.className = 'verify-gate-code'; code.textContent = `[${f.code}]`;
      const sym = document.createElement('strong'); sym.textContent = `${f.symbol}: `;
      line.append(code, sym, document.createTextNode(f.message));
      row.append(line);
      if (f.detail) row.append(node('span', 'muted', f.detail));
      card.append(row);
    }
  }
  return card;
}
async function verifyCurrentFileHonesty() {
  if (!projectSource()) return;
  const verdict = await api<ProposalVerdict>('proposal.verify', {
    path: currentPath,
    source: editor.source(),
    before: savedSource ?? undefined,
  });
  await dialog(m('Honesty check · {path}', { path: currentPath }), renderVerdictCard(verdict), [{ value: 'close', label: m('Done'), primary: true }]);
}
async function createManualCheckpoint() {
  if (!currentPath || libraryTab()) return;
  const box = node('div');
  const label = node('label', '', m('Checkpoint label'));
  const field = document.createElement('input');
  field.value = `Snapshot of ${currentPath}`;
  field.autocomplete = 'off';
  label.append(field); box.append(label);
  if (await dialog(m('Create checkpoint'), box, [{ value: 'cancel', label: m('Cancel') }, { value: 'create', label: m('Create'), primary: true }]) !== 'create') return;
  const text = field.value.trim();
  if (!text) return;
  const paths = tabs.list().map(entry => entry.path).filter(path => !isLibrarySource(path));
  if (!paths.includes(currentPath)) paths.push(currentPath);
  await api('checkpoint.create', { label: text, paths });
  announce(m('Saved checkpoint: {label}', { label: text }));
}
async function restoreCheckpointDialog() {
  type CpSummary = { id: string; created_unix_ms: number; label: string; file_count: number; paths: string[] };
  const list = await api<CpSummary[]>('checkpoint.list', {});
  const box = node('div', 'studio-picker');
  const container = node('div', 'studio-picker-list');
  const picked: { value: CpSummary | null } = { value: null };
  const preview = document.createElement('div');
  preview.className = 'source-review';
  if (!list.length) {
    container.append(node('p', 'muted', m('No checkpoints retained yet.')));
  } else {
    for (const cp of list) {
      const row = document.createElement('button');
      row.type = 'button'; row.className = 'studio-picker-item';
      const title = document.createElement('span'); title.textContent = cp.label;
      const meta = document.createElement('span'); meta.className = 'studio-picker-meta';
      const ts = new Date(cp.created_unix_ms).toLocaleTimeString();
      meta.textContent = `${cp.paths.join(', ')} · ${ts}`;
      row.append(title, meta);
      row.addEventListener('click', () => {
        picked.value = cp;
        preview.replaceChildren(node('p', 'muted', m('Loading diff preview…')));
        void api<{ files: Array<{ path: string; checkpoint_source: string | null; current_source: string | null; changed: boolean }> }>('checkpoint.diff', { id: cp.id })
          .then(diff => {
            if (picked.value?.id !== cp.id) return;
            preview.replaceChildren();
            const changedFiles = diff.files.filter(f => f.changed);
            if (!changedFiles.length) {
              preview.append(node('p', 'muted', m('Workspace already matches this checkpoint.')));
              return;
            }
            for (const f of changedFiles.slice(0, 6)) {
              const heading = document.createElement('strong');
              heading.textContent = f.path;
              const hunks = computeLineDiff(f.current_source ?? '', f.checkpoint_source ?? '');
              preview.append(heading, renderUnifiedDiff(hunks, document));
            }
          })
          .catch(() => { preview.replaceChildren(); });
      });
      container.append(row);
    }
  }
  box.append(container, preview);
  const res = await dialog(m('Restore checkpoint'), box, [
    { value: 'cancel', label: m('Cancel') },
    { value: 'restore', label: m('Restore selected'), primary: true },
  ]);
  const chosen = picked.value;
  if (res !== 'restore' || !chosen) return;
  await api('checkpoint.restore', { id: chosen.id });
  invalidateSavedLint(chosen.paths);
  await refreshFiles();
  // Studio Wave 3 fix: reload EVERY open tab snapshot touched by the checkpoint,
  // not just `currentPath`, so background tabs never retain stale pre-restore buffers.
  for (const restoredPath of chosen.paths) {
    if (restoredPath === currentPath) {
      try {
        const file = await api<SourceFile>('document.read', { path: currentPath });
        loadDocument(file.path, file.source, file.hash);
      } catch {
        closeTab(currentPath);
      }
    } else if (tabs.has(restoredPath)) {
      try {
        const file = await api<SourceFile>('document.read', { path: restoredPath });
        const tab = tabs.get(restoredPath);
        if (tab) {
          tab.snapshot = null;
          tabs.markSaved(file.path, file.source, file.hash);
        }
      } catch {
        tabs.close(restoredPath);
      }
    }
  }
  renderTabs();
  announce(m('Restored checkpoint: {label}', { label: chosen.label }));
}
// ── Studio S3: Interactive VBC Debugger ─────────────────────────────────────
const breakpointsByPath = new Map<string, number[]>();
let debugSnapshot: DebugSnapshot | null = null;
let debugSelectedFrame = 0;

function syncBreakpointsToEditor() {
  editor.setBreakpoints(breakpointsByPath.get(currentPath) ?? []);
  const activeLine = debugSnapshot?.status === 'stopped' && debugSnapshot.path === currentPath
    ? debugSnapshot.line
    : null;
  editor.setDebugLine(activeLine);
}

async function toggleBreakpointAtLine(line: number) {
  if (!projectSource() || !isConnected()) return;
  const next = toggleBreakpointLine(breakpointsByPath.get(currentPath) ?? [], line);
  breakpointsByPath.set(currentPath, next);
  editor.setBreakpoints(next);
  try {
    const resolved = await api<BreakpointInfo[]>('debug.breakpoints', { path: currentPath, lines: next });
    const actual = resolved.map(bp => bp.verified ? bp.actual_line : bp.line);
    breakpointsByPath.set(currentPath, [...new Set(actual)].sort((a, b) => a - b));
    editor.setBreakpoints(breakpointsByPath.get(currentPath) ?? []);
  } catch (error) {
    fail(error);
  }
}

editor.onToggleBreakpoint(line => { void toggleBreakpointAtLine(line); });

function renderDebugPanel(snap: DebugSnapshot | null) {
  debugSnapshot = snap;
  const stopped = snap?.status === 'stopped';
  const active = snap !== null && snap.status !== 'idle';
  $<HTMLButtonElement>('dbg-continue').disabled = !stopped;
  $<HTMLButtonElement>('dbg-next').disabled = !stopped;
  $<HTMLButtonElement>('dbg-in').disabled = !stopped;
  $<HTMLButtonElement>('dbg-out').disabled = !stopped;
  $<HTMLButtonElement>('dbg-stop').disabled = !active;
  $<HTMLInputElement>('dbg-eval-input').disabled = !stopped;
  $<HTMLButtonElement>('dbg-eval-run').disabled = !stopped;
  setText($('debug-status-badge'), !snap || snap.status === 'idle' ? m('Idle') : snap.status);

  if (!snap || snap.status === 'idle') {
    setText($('dbg-summary'), m('Click the editor gutter to set breakpoints, then press Start.'));
    $('dbg-cbgr-bar').hidden = true;
    $('dbg-console').hidden = true;
    $('dbg-eval-result').textContent = '';
    $('dbg-frames').replaceChildren(Object.assign(document.createElement('p'), { className: 'muted', textContent: t(m('No active stack frames.')) }));
    $('dbg-vars').replaceChildren(Object.assign(document.createElement('p'), { className: 'muted', textContent: t(m('No local variables or active registers in this frame.')) }));
    editor.setDebugLine(null);
    return;
  }

  if (snap.status === 'stopped') {
    const reason = snap.stop_reason ?? 'step';
    setText($('dbg-summary'), snap.line !== null
      ? m('Stopped at line {line} ({reason}) · {count} instrs', { line: snap.line, reason, count: snap.instructions_executed })
      : m('Stopped ({reason}) · {count} instrs', { reason, count: snap.instructions_executed }));
  } else if (snap.status === 'terminated') {
    setText($('dbg-summary'), m('Terminated · result: {value} · {count} instrs', { value: snap.return_value ?? '()', count: snap.instructions_executed }));
  } else {
    setText($('dbg-summary'), m('Debugger error: {error}', { error: snap.error ?? 'Unknown error' }));
  }

  const cbgrBar = $('dbg-cbgr-bar');
  cbgrBar.hidden = false;
  setText(cbgrBar, m('CBGR runtime · checks: {checks} · Tier 0: {t0} · Tier 1: {t1} · Tier 2: {t2} · violations: {violations}', {
    checks: snap.cbgr.cbgr_checks,
    t0: snap.cbgr.tier0_refs,
    t1: snap.cbgr.tier1_refs,
    t2: snap.cbgr.tier2_refs,
    violations: snap.cbgr.cbgr_violations,
  }));

  const framesEl = $('dbg-frames');
  framesEl.replaceChildren();
  if (!snap.frames.length) {
    const empty = document.createElement('p'); empty.className = 'muted'; empty.textContent = t(m('No active stack frames.'));
    framesEl.append(empty);
  } else {
    for (const frame of snap.frames) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = `dbg-frame-btn${frame.id === snap.selected_frame ? ' active' : ''}`;
      const nameSpan = document.createElement('span');
      nameSpan.textContent = frame.name;
      const locSpan = document.createElement('span');
      locSpan.className = 'muted';
      locSpan.textContent = frame.line !== null ? `Ln ${frame.line} · pc=${frame.pc}` : `pc=${frame.pc}`;
      btn.append(nameSpan, locSpan);
      btn.addEventListener('click', () => {
        debugSelectedFrame = frame.id;
        void api<DebugSnapshot>('debug.state', { frame_id: frame.id }).then(next => {
          renderDebugPanel(next);
          if (frame.line !== null && snap.path === currentPath) editor.setDebugLine(frame.line);
        }).catch(fail);
      });
      framesEl.append(btn);
    }
  }

  const varsEl = $('dbg-vars');
  varsEl.replaceChildren();
  if (!snap.variables.length) {
    const empty = document.createElement('p'); empty.className = 'muted'; empty.textContent = t(m('No local variables or active registers in this frame.'));
    varsEl.append(empty);
  } else {
    for (const variable of snap.variables) {
      const row = document.createElement('div');
      row.className = 'dbg-var-row';
      const nameEl = document.createElement('strong');
      nameEl.textContent = variable.is_parameter ? `${variable.name} (arg)` : variable.name;
      const typeEl = document.createElement('span');
      typeEl.className = 'muted';
      typeEl.textContent = variable.ty;
      const valEl = document.createElement('code');
      valEl.textContent = variable.value;
      row.append(nameEl, typeEl, valEl);
      if (variable.cbgr) {
        const pill = document.createElement('span');
        const cls = ['dbg-cbgr-pill'];
        if (variable.cbgr.valid === false) cls.push('invalid');
        if (variable.cbgr.tier === 2) cls.push('tier2');
        pill.className = cls.join(' ');
        const parts = [`T${variable.cbgr.tier}`, variable.cbgr.kind];
        if (variable.cbgr.generation != null) parts.push(`gen=${variable.cbgr.generation}`);
        if (variable.cbgr.epoch != null) parts.push(`ep=${variable.cbgr.epoch}`);
        if (variable.cbgr.capabilities) parts.push(variable.cbgr.capabilities);
        if (variable.cbgr.valid === false) parts.push('INVALID');
        pill.textContent = parts.join(' · ');
        row.append(pill);
      }
      varsEl.append(row);
    }
  }

  const consoleEl = $('dbg-console');
  const outParts = [
    snap.stdout ? snap.stdout : '',
    snap.stderr ? `[stderr]\n${snap.stderr}` : '',
  ].filter(Boolean);
  if (outParts.length) {
    consoleEl.hidden = false;
    consoleEl.textContent = outParts.join('\n');
  } else {
    consoleEl.hidden = true;
    consoleEl.textContent = '';
  }

  if (snap.status === 'stopped' && snap.path === currentPath) editor.setDebugLine(snap.line);
  else editor.setDebugLine(null);
}
async function evaluateDebugExpression() {
  if (!isConnected() || debugSnapshot?.status !== 'stopped') return;
  const expr = $<HTMLInputElement>('dbg-eval-input').value.trim();
  if (!expr) return;
  const out = $('dbg-eval-result');
  try {
    const res = await api<{ expression: string; value: string; ty: string; cbgr?: { tier: number; kind: string; generation?: number; valid?: boolean } | null }>('debug.evaluate', {
      expression: expr,
      frame_id: debugSelectedFrame,
    });
    const cbgrSuffix = res.cbgr ? ` [T${res.cbgr.tier} ${res.cbgr.kind}${res.cbgr.valid === false ? ' INVALID' : ''}]` : '';
    out.textContent = `${res.value} : ${res.ty}${cbgrSuffix}`;
  } catch (error) {
    out.textContent = errorText(error);
  }
}

async function startDebugger() {
  if (!projectSource() || !isConnected()) return;
  closeSettings();
  debugSelectedFrame = 0;
  const bps = breakpointsByPath.get(currentPath) ?? [];
  const snap = await api<DebugSnapshot>('debug.start', {
    path: currentPath,
    source: editor.source(),
    breakpoints: bps,
    stop_on_entry: true,
  });
  showResultTab('debug');
  setPane('results');
  renderDebugPanel(snap);
}

async function stepDebugger(action: 'continue' | 'next' | 'step_in' | 'step_out') {
  if (!isConnected()) return;
  const snap = await api<DebugSnapshot>('debug.step', { action, frame_id: debugSelectedFrame });
  renderDebugPanel(snap);
}

async function stopDebugger() {
  if (!isConnected()) return;
  const snap = await api<DebugSnapshot>('debug.stop', {});
  renderDebugPanel(snap);
}

bind('debug-run', () => void startDebugger().catch(fail));
bind('start-debugger', () => void startDebugger().catch(fail));
bind('dbg-start', () => void startDebugger().catch(fail));
bind('dbg-continue', () => void stepDebugger('continue').catch(fail));
bind('dbg-next', () => void stepDebugger('next').catch(fail));
bind('dbg-in', () => void stepDebugger('step_in').catch(fail));
bind('dbg-out', () => void stepDebugger('step_out').catch(fail));
bind('dbg-stop', () => void stopDebugger().catch(fail));
bind('dbg-eval-run', () => void evaluateDebugExpression().catch(fail));
$('dbg-eval-input').addEventListener('keydown', event => {
  if (event.key === 'Enter') { event.preventDefault(); void evaluateDebugExpression().catch(fail); }
});

// ── Studio S4: Live Proof Infoview & CBGR Reference Heatmap ─────────────────
let latestCbgrReport: CbgrHeatmapReport | null = null;
let proofCards: ProofCard[] = [];
let inspectRequestSeq = 0;
let cbgrGutterEnabled = localStorage.getItem('verum.studio.cbgrGutter') !== 'false';
const cbgrGutterSetting = input('setting-cbgr-gutter');
cbgrGutterSetting.checked = cbgrGutterEnabled;
cbgrGutterSetting.addEventListener('change', () => {
  cbgrGutterEnabled = cbgrGutterSetting.checked;
  localStorage.setItem('verum.studio.cbgrGutter', cbgrGutterEnabled ? 'true' : 'false');
  editor.setCbgrBadges(cbgrGutterEnabled && latestCbgrReport ? buildCbgrGutterBadges(latestCbgrReport) : []);
});

let inspectRevision: ReturnType<typeof documentRevision> | null = null;
function refreshProofReceipt() {
  // A newly started or finished check supersedes the displayed judgment
  // even when the user did not edit the source.
  // Retire a hidden panel too. It may become visible while the next host
  // request is pending, and the previous receipt must no longer be clickable.
  ++inspectRequestSeq;
  for (const card of proofCards) card.invalidate();
  setText($('inspect-summary'), m('Waiting for current source analysis…'));
  if (!$('inspect-panel').hidden) scheduleInspectRefresh(0);
}

function scheduleInspectRefresh(delayMs = 350) {
  window.clearTimeout(inspectTimer);
  if (!inspectRevision || !sameDocumentRevision(inspectRevision, documentRevision())) {
    ++inspectRequestSeq;
    inspectRevision = documentRevision();
    proofCards = [];
    latestCbgrReport = null;
    $('proof-infoview-body').replaceChildren();
    $('cbgr-heatmap-body').replaceChildren();
    $<HTMLButtonElement>('cbgr-promote-all').disabled = true;
    setText($('inspect-count'), '0');
    setText($('inspect-summary'), projectSource() ? m('Waiting for current source analysis…') : '');
  }
  if (!isConnected() || !projectSource()) {
    editor.setCbgrBadges([]);
    return;
  }
  inspectTimer = window.setTimeout(() => {
    void refreshInspectPanels().catch(fail);
  }, delayMs);
}

async function refreshInspectPanels() {
  // Opening or manually refreshing the inspector supersedes the pending
  // automatic refresh for this tab.
  window.clearTimeout(inspectTimer);
  if (!isConnected() || !projectSource()) {
    editor.setCbgrBadges([]);
    return;
  }
  const seq = ++inspectRequestSeq;
  const revision = documentRevision();
  const source = editor.source();
  const panelVisible = !$('inspect-panel').hidden;
  if (!panelVisible) {
    const cbgr = await api<CbgrHeatmapReport>('inspect.cbgr_heatmap', { path: revision.path, source });
    if (seq !== inspectRequestSeq || !sameDocumentRevision(revision, documentRevision())) return;
    latestCbgrReport = cbgr;
    editor.setCbgrBadges(cbgrGutterEnabled ? buildCbgrGutterBadges(cbgr) : []);
    return;
  }
  const [cbgr, proof] = await Promise.all([
    api<CbgrHeatmapReport>('inspect.cbgr_heatmap', { path: revision.path, source }),
    api<ProofInfoviewReport>('inspect.proof_infoview', { path: revision.path, source, line: cursorLine }),
  ]);
  if (seq !== inspectRequestSeq || !sameDocumentRevision(revision, documentRevision())) return;
  latestCbgrReport = cbgr;
  if (!inspectRevision || !sameDocumentRevision(inspectRevision, revision)) proofCards = [];
  inspectRevision = revision;
  editor.setCbgrBadges(cbgrGutterEnabled ? buildCbgrGutterBadges(cbgr) : []);
  renderInspectPanels(proof, cbgr);
}

function jumpToSourceLine(line: number) {
  if (line < 1 || line > editor.view.state.doc.lines) return;
  const pos = editor.view.state.doc.line(line).from;
  editor.view.dispatch({ selection: { anchor: pos }, scrollIntoView: true });
  setPane('editor');
  sourceView();
  editor.view.focus();
}

function promoteCbgrEntries(entries: readonly import('./debug-view').CbgrRefEntry[]) {
  const source = editor.source();
  const edits = buildCbgrPromotionEdits(source, entries);
  if (!edits.length) {
    notice(m('No promotable Tier-0 references found in this file.'));
    return;
  }
  editor.applyEdits(edits, 'input.cbgr_promote');
  notice(m('Promoted {count} reference(s) to &checked (0ns).', { count: edits.length }));
  scheduleInspectRefresh(80);
}

function renderInspectPanels(proof: ProofInfoviewReport, cbgr: CbgrHeatmapReport) {
  const totalCount = proof.items.length + cbgr.refs.length;
  setText($('inspect-count'), String(totalCount));
  $<HTMLButtonElement>('cbgr-promote-all').disabled = cbgr.summary.promotable_count === 0;
  setText($('inspect-summary'), m('Theorems: {theorems} · Axioms: {axioms} · Contracts: {contracts} · Refs: {refs} ({promotable} promotable)', {
    theorems: proof.summary.theorems,
    axioms: proof.summary.axioms,
    contracts: proof.summary.contract_fns,
    refs: cbgr.summary.total_refs,
    promotable: cbgr.summary.promotable_count,
  }));

  const proofBody = $('proof-infoview-body');
  const reuse = proof.parsed && proof.items.length > 0 && proofCards.length === proof.items.length
    && proofCards.every((card, i) => card.matches(proof.items[i]));
  if (!reuse) {
    proofCards = [];
    proofBody.replaceChildren();
  }
  if (reuse) {
    proofCards.forEach((card, i) => card.update(proof.items[i]));
  } else if (!proof.parsed || !proof.items.length) {
    proofBody.append(node('p', 'muted', proof.parsed ? m('No theorems, axioms, or contract functions in this file.')
      : m('Fix parse errors to inspect proofs.')));
  } else {
    const revision = documentRevision();
    const cards = proofCards;
    const current = () => isConnected() && proofCards === cards && sameDocumentRevision(revision, documentRevision());
    const drafts = tacticDrafts.forDocument(tabs.get(currentPath), editor.view.state.doc, sourceMode());
    const inspector = proofInspector(proof.items, sourceMode(), {
      current, jump: jumpToSourceLine,
      receipt(id) {
        revealReceipt(id); resultView(false); setPane('results');
        if (pendingReceipt) void refreshOperations().catch(fail);
        $('history').querySelector<HTMLButtonElement>('[aria-current="true"]')?.focus();
      },
    });
    for (const [index, item] of proof.items.entries()) {
      const card = document.createElement('div');
      card.className = 'inspect-card';
      let tacticInput: HTMLInputElement | null = null;
      let runTacticTry: (() => Promise<void>) | null = null;
      const controller = inspector.bindCard(card, item, snippet => {
        if (!tacticInput || !runTacticTry) return;
        tacticInput.value = snippet;
        void runTacticTry().catch(fail);
      });
      cards.push(controller);
      const head = controller.head;
      if (inspector.canCheck(item)) {
        const proveBtn = document.createElement('button');
        proveBtn.type = 'button';
        proveBtn.dataset.checkProfile = item.proof_profile!;
        proveBtn.dataset.checkDeclaration = item.name;
        proveBtn.className = 'quiet-button';
        setText(proveBtn, m('Check declaration'));
        proveBtn.addEventListener('click', () => {
          if (!current()) return;
          $<HTMLSelectElement>('proof-profile').value = item.proof_profile!;
          proofTargets.select(languageRevision(), { profile: item.proof_profile!, declaration: item.name });
          renderProofTargets();
          void startOperation('proof').catch(fail);
        });
        head.append(proveBtn);
      }
      const validationBox = document.createElement('div');
      validationBox.className = 'inspect-validation-box';
      if (item.obligations.length > 0 || (item.refinement_sites && item.refinement_sites.length > 0)) {
        const valBtn = document.createElement('button');
        valBtn.type = 'button';
        valBtn.className = 'quiet-button';
        valBtn.textContent = t(m('Validate refinement'));
        valBtn.addEventListener('click', () => {
          const rev = languageRevision();
          const pos = selectRefinementPosition(item);
          void languageRequest<ValidateRefinementReply>(
            rev,
            'verum/validateRefinement',
            { uri: rev.path, position: pos },
          ).then(reply => {
            if (!current()) return;
            const res = reply.result;
            const status = res?.status ?? (res?.valid === true ? 'valid' : res?.valid === false ? 'invalid' : 'checked');
            const timing = typeof res?.performance_ms === 'number' ? ` (${res.performance_ms}ms)` : '';
            validationBox.replaceChildren();
            const summaryRow = document.createElement('div');
            summaryRow.className = 'inspect-obligation';
            summaryRow.textContent = `${t(m('Refinement'))}: ${status}${timing}`;
            validationBox.append(summaryRow);
            for (const diag of res?.diagnostics ?? []) {
              const dRow = document.createElement('p');
              dRow.className = 'muted';
              dRow.textContent = diag.message;
              validationBox.append(dRow);
              const ce = diag.counterexample;
              if (ce) {
                const ceRow = document.createElement('div');
                ceRow.className = 'inspect-obligation';
                ceRow.textContent = `${t(m('Counterexample'))}: ${ce.variable} = ${ce.value} · ${ce.constraint} (${ce.violation_reason})`;
                validationBox.append(ceRow);
                for (const step of ce.trace ?? []) {
                  const tBtn = document.createElement('button');
                  tBtn.type = 'button';
                  tBtn.className = 'quiet-button';
                  tBtn.textContent = `Ln ${step.line}: ${step.operation} = ${step.value} (${step.explanation})`;
                  tBtn.addEventListener('click', () => jumpToSourceLine(step.line));
                  validationBox.append(tBtn);
                }
              }
            }
            notice(m('Refinement validated at line {line}: {status}', { line: pos.line + 1, status }));
          }).catch(fail);
        });
        head.append(valBtn);
      }
      const isTheoremLike = item.kind === 'theorem' || item.kind === 'lemma' || item.kind === 'corollary';
      if (isTheoremLike) {
        const replRow = document.createElement('div');
        replRow.className = 'tactic-repl-row';
        tacticInput = document.createElement('input');
        tacticInput.type = 'text';
        tacticInput.className = 'tactic-repl-input';
        tacticInput.placeholder = t(m('Try tactic (e.g. auto, ring, lia)…'));
        tacticInput.autocomplete = 'off';
        setAttribute(tacticInput, 'aria-label', m('Try tactic (e.g. auto, ring, lia)…'));
        tacticInput.spellcheck = false;
        const remember = drafts.bind(tacticInput, item, index, current);
        const replOut = document.createElement('div');
        replOut.className = 'inspect-validation-box';
        let attempt = 0;
        tacticInput.addEventListener('input', () => {
          ++attempt;
          replOut.replaceChildren();
        });
        runTacticTry = async () => {
          const ticket = ++attempt;
          if (!current()) return;
          // Suggestion buttons also set the field without firing an input event.
          remember();
          replOut.replaceChildren();
          const raw = tacticInput!.value.trim();
          if (!raw) return;
          const tactics = raw.split(';').map(s => s.trim()).filter(Boolean);
          const stillTrying = () => current() && ticket === attempt && raw === tacticInput!.value.trim();
          const report = await api<TacticTryReport>('proof.tactic_try', {
            path: currentPath,
            source: editor.source(),
            theorem: item.name,
            tactics,
          }).catch(error => {
            if (stillTrying()) throw error;
            return null;
          });
          if (!report || !stillTrying()) return;
          replOut.replaceChildren();
          const summary = document.createElement('div');
          summary.className = 'inspect-obligation';
          summary.textContent = report.complete
            ? t(m('Draft has no remaining goals. Run the checker to verify the declaration.'))
            : t(m('{count} remaining goal(s)', { count: report.remaining_goals }));
          replOut.append(summary);
          for (const st of report.steps) {
            const stepRow = document.createElement('p');
            stepRow.className = 'muted';
            stepRow.textContent = `[${st.status}] ${st.tactic}: ${st.message}`;
            replOut.append(stepRow);
          }
          if (report.suggested_next && report.suggested_next.length > 0 && !report.complete) {
            const nextPills = document.createElement('div');
            nextPills.className = 'tactic-pills';
            for (const nextSug of report.suggested_next) {
              const p = document.createElement('button');
              p.type = 'button';
              p.className = 'tactic-pill';
              p.textContent = nextSug.snippet;
              p.title = nextSug.rationale;
              p.addEventListener('click', () => {
                tacticInput!.value = `${raw}; ${nextSug.snippet}`;
                void runTacticTry!().catch(fail);
              });
              nextPills.append(p);
            }
            replOut.append(nextPills);
          }
        };
        const tryBtn = document.createElement('button');
        tryBtn.type = 'button';
        tryBtn.className = 'quiet-button';
        tryBtn.textContent = t(m('Try'));
        tryBtn.addEventListener('click', () => { void runTacticTry!().catch(fail); });
        const insertBtn = document.createElement('button');
        insertBtn.type = 'button';
        insertBtn.className = 'quiet-button';
        insertBtn.textContent = t(m('Insert'));
        insertBtn.addEventListener('click', () => {
          if (!current()) return;
          const text = tacticInput!.value.trim();
          if (!text) return;
          const sel = editor.selection();
          const from = Math.min(sel.anchor, sel.head);
          const to = Math.max(sel.anchor, sel.head);
          editor.applyEdits([{ from, to, insert: text }], 'input.tactic_insert');
          announce(m('Inserted tactic: {tactic}', { tactic: text }));
          scheduleInspectRefresh(80);
        });
        tacticInput.addEventListener('keydown', ev => {
          if (!ev.isComposing && ev.key === 'Enter') { ev.preventDefault(); void runTacticTry!().catch(fail); }
        });
        replRow.append(tacticInput, tryBtn, insertBtn);
        card.append(replRow, replOut);
      }
      for (const ob of item.obligations) card.append(inspector.obligation(ob));
      card.append(validationBox);
      for (const finding of item.findings) {
        const frow = document.createElement('p');
        frow.className = 'muted';
        frow.textContent = `[${finding.code}] ${finding.message}`;
        card.append(frow);
      }
      proofBody.append(card);
    }
    syncInspectorChecks();
  }

  const cbgrBody = $('cbgr-heatmap-body');
  cbgrBody.replaceChildren();
  if (!cbgr.refs.length) {
    const empty = document.createElement('p'); empty.className = 'muted';
    empty.textContent = t(m('No CBGR references in this file.'));
    cbgrBody.append(empty);
  } else {
    for (const ref of cbgr.refs) {
      const card = document.createElement('div');
      card.className = 'inspect-card';
      const head = document.createElement('div');
      head.className = 'inspect-card-head';
      const jumpBtn = document.createElement('button');
      jumpBtn.type = 'button';
      jumpBtn.className = 'quiet-button';
      jumpBtn.textContent = `${ref.function} · Ln ${ref.line}:${ref.column} · ${ref.sigil}`;
      jumpBtn.addEventListener('click', () => jumpToSourceLine(ref.line));
      const pill = document.createElement('span');
      const cls = ref.promotable ? 't0-promotable' : ref.tier === 1 ? 't1' : ref.tier === 2 ? 't2' : 't0';
      pill.className = `tier-pill ${cls}`;
      pill.textContent = ref.tier_label;
      head.append(jumpBtn, pill);
      if (ref.promotable && ref.replacement) {
        const promoteBtn = document.createElement('button');
        promoteBtn.type = 'button';
        promoteBtn.className = 'button primary';
        promoteBtn.textContent = t(m('Promote → &checked'));
        promoteBtn.addEventListener('click', () => promoteCbgrEntries([ref]));
        head.append(promoteBtn);
      }
      const reason = document.createElement('p');
      reason.className = 'muted';
      reason.textContent = ref.reason;
      card.append(head, reason);
      cbgrBody.append(card);
    }
  }
}

bind('inspect-refresh', () => void refreshInspectPanels().catch(fail));
bind('cbgr-promote-all', () => {
  if (latestCbgrReport) promoteCbgrEntries(latestCbgrReport.refs);
});

const commandRegistry = new CommandRegistry([
  control('command-palette', m('Command palette'), 'Mod+Shift+P'),
  control('help', m('Keyboard shortcuts'), 'F1'), control('settings', m('Settings'), 'Mod+Comma'),
  command('project-search', m('Find a project file'), 'Mod+P', findProjectFile),
  control('save', m('Save source'), 'Mod+S'), control('new-file', m('New Verum file')),
  control('navigate-back', m('Navigate back'), 'Ctrl+F12'),
  control('navigate-forward', m('Navigate forward'), 'Ctrl+Shift+F12'),
  control('reload-source', m('Review the saved file before reloading')), control('refresh-files', m('Refresh files')),
  control('run', m('Run source'), 'Mod+Enter', ['editor']), control('check', m('Check source'), 'Mod+Shift+Enter', ['editor']),
  control('prove', m('Check a declaration'), 'Alt+Shift+Enter', ['editor']),
  control('run-tests', m('Run test suite'), 'Alt+Shift+T'),
  command('test.filtered', m('Run filtered tests…'), '', runFilteredTests, everywhere, () => !starting),
  command('run.cbgr', m('Run with runtime diagnostics'), '', () => startOperation('run', true), ['editor'], () => projectSource() && !starting),
  command('source.mode.source', m('Use source-declared parsing'), '', () => selectSourceMode('source'), ['editor'], () => projectSource()),
  command('source.mode.script', m('Use script entry parsing'), '', () => selectSourceMode('script'), ['editor'], () => projectSource()),
  control('run-settings', m('Execution options')), control('preview-run', m('Inspect run plan')),
  control('architecture-toggle', m('Source architecture')), control('project-refresh', m('Refresh project')),
  control('language-status', m('Show module diagnostics')), control('theme', m('Change color theme')),
  command('lint.project', m('Inspect project with linter'), '', inspectProjectLint, everywhere, () => !lintRun),
  control('agent-connect', m('Connect agent')), control('agent-login', m('Sign in'), '', everywhere, () => !!sessionFor(selected)),
  control('new-thread', m('New conversation')),
  command('agent.nextReview', m('Go to next pending agent request'), '', nextReview, everywhere, () => !nextReviewButton.hidden, '#agent-next-review'),
  command('agent.switchConversation', m('Switch conversation'), '', () => { setPane('agent'); picker.focus(); }, everywhere, () => conversations.size > 1), control('agent-stop', m('Stop agent turn'), '', everywhere, () => selected.turn !== null),
  command('agent.send', m('Send agent message'), 'Mod+Enter', sendMessage, ['agent'], () => !$<HTMLButtonElement>('agent-send').disabled, '#agent-send'),
  command('view.files', m('Toggle explorer'), 'Mod+B', () => panels.toggle('files'), everywhere, undefined, '[data-toggle-panel="files"]'),
  command('view.agent', m('Toggle collaborator'), 'Mod+Shift+B', () => panels.toggle('agent'), everywhere, undefined, '[data-toggle-panel="agent"]'),
  command('view.results', m('Toggle results'), 'Mod+J', () => panels.toggle('results'), everywhere, undefined, '[data-toggle-panel="results"]'),
  command('focus.editor', m('Focus editor'), 'Alt+1', () => { setPane('editor'); sourceView(); editor.view.focus(); }),
  command('focus.agent', m('Focus collaborator'), 'Alt+2', () => { setPane('agent'); $(input('agent-input').disabled ? 'agent-connect' : 'agent-input').focus(); }),
  command('focus.results', m('Focus results'), 'Alt+3', () => { setPane('results'); panels.revealResultTab(true); }),
  command('editor.nextDiagnostic', m('Next diagnostic'), 'F8', editorAction(() => navigateEditor(editor.actions.nextDiagnostic)), ['editor'], editor.hasDiagnostics),
  command('editor.previousDiagnostic', m('Previous diagnostic'), 'Shift+F8', editorAction(() => navigateEditor(editor.actions.previousDiagnostic)), ['editor'], editor.hasDiagnostics),
  command('editor.definition', m('Go to definition'), 'F12', editorAction(editor.definition), ['editor'], () => currentPath.endsWith('.vr')),
  command('editor.peekDefinition', m('Peek definition'), 'Alt+F12', editorAction(editor.peekDefinition), ['editor'], () => currentPath.endsWith('.vr')),
  command('editor.typeDefinition', m('Go to type definition'), '', editorAction(editor.typeDefinition), ['editor'], () => currentPath.endsWith('.vr')),
  command('editor.implementation', m('Go to implementation'), 'Alt+Shift+F12', editorAction(editor.implementation), ['editor'], () => currentPath.endsWith('.vr')),
  command('editor.callHierarchy', m('Show call hierarchy'), 'Alt+Shift+H', editorAction(showCallHierarchy), ['editor'], () => projectSource()),
  command('editor.typeHierarchy', m('Show type hierarchy'), '', editorAction(showTypeHierarchy), ['editor'], () => projectSource()),
  command('editor.fontIncrease', m('Editor: Increase font size'), '', () => {
    const next = editor.setTypography({ fontSize: editor.typography().fontSize + 1 });
    announce(m('Editor font size: {size}px', { size: next.fontSize }));
  }),
  command('editor.fontDecrease', m('Editor: Decrease font size'), '', () => {
    const next = editor.setTypography({ fontSize: editor.typography().fontSize - 1 });
    announce(m('Editor font size: {size}px', { size: next.fontSize }));
  }),
  command('editor.toggleLigatures', m('Editor: Toggle font ligatures'), '', () => {
    const next = editor.setTypography({ ligatures: !editor.typography().ligatures });
    announce(next.ligatures ? m('Editor font ligatures enabled') : m('Editor font ligatures disabled'));
  }),
  command('editor.hover', m('Show type and documentation'), 'Mod+Shift+Space', editorAction(editor.actions.hover), ['editor'], () => currentPath.endsWith('.vr')),
  command('editor.format', m('Format document'), 'Alt+Shift+F', editorAction(editor.format), ['editor'], () => projectSource()),
  command('editor.find', m('Find in source'), 'Mod+F', editorAction(editor.actions.find), ['editor']),
  command('editor.line', m('Go to line'), 'Alt+G', editorAction(editor.actions.gotoLine), ['editor']),
  command('editor.undo', m('Undo edit'), 'Mod+Z', editorAction(editor.actions.undo), ['editor'], () => !libraryTab()),
  command('editor.redo', m('Redo edit'), /Mac|iPhone|iPad/.test(navigator.platform) ? 'Mod+Shift+Z' : 'Mod+Y', editorAction(editor.actions.redo), ['editor'], () => !libraryTab()),
  command('editor.comment', m('Toggle comment'), 'Mod+Slash', editorAction(editor.actions.comment), ['editor'], () => !libraryTab()),
  command('editor.complete', m('Show completions'), 'Ctrl+Space', editorAction(editor.actions.complete), ['editor'], () => projectSource()),
  command('editor.codeAction', m('Quick fix / Code actions'), 'Mod+Period', editorAction(() => showCodeActions()), ['editor'], () => projectSource()),
  command('editor.documentSymbols', m('Go to symbol in document'), 'Mod+Shift+O', editorAction(showDocumentSymbols), ['editor'], () => currentPath.endsWith('.vr')),
  command('editor.references', m('Find all references'), 'Shift+F12', editorAction(showReferences), ['editor'], () => projectSource()),
  command('editor.rename', m('Rename symbol'), 'F2', editorAction(renameSymbol), ['editor'], () => projectSource()),
  command('editor.escapeAnalysis', m('Inspect CBGR escape analysis'), 'Alt+Shift+E', editorAction(inspectCbgrEscapeAnalysis), ['editor'], () => projectSource()),
  command('editor.inferRefinement', m('Infer refinement at cursor'), '', editorAction(inferRefinementAtCursor), ['editor'], () => projectSource()),
  command('workspace.symbols', m('Go to symbol in workspace'), 'Alt+Shift+O', showWorkspaceSymbols, everywhere, () => !libraryTab()),
  command('workspace.grep', m('Search text in workspace'), 'Mod+Shift+F', grepWorkspace),
  command('workspace.mkdir', m('New folder'), '', createFolder),
  command('workspace.rename', m('Rename current file'), '', renameCurrentFile, everywhere, () => savedHash !== null),
  command('workspace.delete', m('Delete current file'), '', deleteCurrentFile, everywhere, () => savedHash !== null),
  command('workspace.gitCommit', m('Git: commit staged changes'), '', commitStagedChanges),
  command('tabs.next', m('Next editor tab'), 'F6', () => { const next = tabs.cycle(1); if (next) void openFile(next).catch(fail); }),
  command('tabs.previous', m('Previous editor tab'), 'Shift+F6', () => { const prev = tabs.cycle(-1); if (prev) void openFile(prev).catch(fail); }),
  command('tabs.close', m('Close current tab'), 'Alt+Shift+W', () => closeTab(currentPath)),
  command('verify.honesty', m('Verify current file honesty (ARH-001..008)'), 'Alt+Shift+V', verifyCurrentFileHonesty, ['editor'], () => projectSource()),
  command('checkpoint.create', m('Checkpoints: Save snapshot'), '', createManualCheckpoint, everywhere, () => !libraryTab()),
  command('checkpoint.restore', m('Checkpoints: Restore snapshot'), '', restoreCheckpointDialog),
  command('debug.start', m('Debug: Start VBC debugger'), 'F5', () => { if (debugSnapshot?.status === 'stopped') void stepDebugger('continue').catch(fail); else void startDebugger().catch(fail); }, everywhere, () => projectSource()),
  command('debug.next', m('Debug: Step over'), 'F10', () => void stepDebugger('next').catch(fail), everywhere, () => debugSnapshot?.status === 'stopped'),
  command('debug.in', m('Debug: Step into'), 'F11', () => void stepDebugger('step_in').catch(fail), everywhere, () => debugSnapshot?.status === 'stopped'),
  command('debug.out', m('Debug: Step out'), 'Shift+F11', () => void stepDebugger('step_out').catch(fail), everywhere, () => debugSnapshot?.status === 'stopped'),
  command('debug.breakpoint', m('Debug: Toggle breakpoint at cursor'), 'F9', () => void toggleBreakpointAtLine(cursorLine).catch(fail), ['editor'], () => projectSource()),
  command('debug.stop', m('Debug: Stop session'), 'Shift+F5', () => void stopDebugger().catch(fail), everywhere, () => debugSnapshot !== null && debugSnapshot.status !== 'idle'),
  command('inspect.open', m('Open Proof Infoview & CBGR Heatmap'), 'Alt+Shift+P', () => { showResultTab('inspect'); setPane('results'); }, everywhere, () => projectSource()),
  command('cbgr.promoteAll', m('CBGR: Promote all safe references to &checked'), 'Alt+Shift+C', () => {
    void refreshInspectPanels().then(() => {
      if (latestCbgrReport) promoteCbgrEntries(latestCbgrReport.refs);
    }).catch(fail);
  }, ['editor'], () => projectSource()),
]);
const commands = installCommands(commandRegistry, fail, announce);
let workspaceInitialized = false;
async function initialize() {
  const initialRevision = documentRevision();
  const restoreInitial = !workspaceInitialized;
  workspaceInitialized = true;
  await Promise.all([refreshFiles(), loadProviders().catch(error => notice(m('Provider catalog unavailable: {error}', {error:errorText(error)})))]);
  // A returning workspace opens its existing default file, never a colliding new draft.
  // Both async boundaries must preserve the initial document revision: typing, opening
  // another file or entering a document-switch dialog revokes this automatic restore.
  const initialPath = files.find(file => file.path === initialRevision.path)?.path
    ?? files.find(file => file.path.toLowerCase() === 'readme.md')?.path
    ?? files.find(file => file.path.endsWith('.vr'))?.path;
  if (restoreInitial && !switching && sameDocumentRevision(initialRevision, documentRevision()) && initialPath) {
    const file = await api<SourceFile>('document.read', { path: initialPath });
    if (!switching && sameDocumentRevision(initialRevision, documentRevision())) loadDocument(file.path, file.source, file.hash);
  }
  await refreshOperations();
  scheduleAnalysis();
  scheduleInspectRefresh(0);
}
updateDocumentState(); scheduleHash();
let sessionWasConnected = false;
let lastPollError = '';
let sseLive = false;
const eventStream = new StudioEventStream({
  openStream: openEventStream,
  onStatus: live => {
    sseLive = live;
    if (live) {
      if (lastPollError) { $('notice').hidden = true; lastPollError = ''; }
      connectionStatus(true);
    }
  },
  onUnauthorized: () => { invalidateSession(); },
  onEvent: (event: StudioPushEvent) => {
    if (!isConnected()) return;
    if (event.kind === 'files_changed' || event.kind === 'resync') {
      if (document.visibilityState === 'visible') explorer?.refresh().catch(fail);
    }
    if (event.kind === 'operation_updated' || event.kind === 'resync' || event.kind === 'ready') {
      refreshOperations().catch(error => {
        if (sessionFailure(error)) return;
        const text = errorText(error); if (text !== lastPollError) { lastPollError = text; notice(m('Connection: {error}', { error: text })); }
      });
    }
    if (event.kind === 'agent_updated' || event.kind === 'resync') {
      pollEvents().catch(error => {
        if (sessionFailure(error)) return;
        const text = errorText(error); if (text !== lastPollError) { lastPollError = text; notice(m('Agent event stream: {error}', { error: text })); }
      });
    }
    if (event.kind === 'debug_updated') {
      void api<DebugSnapshot>('debug.state', { frame_id: debugSelectedFrame }).then(renderDebugPanel).catch(fail);
    }
  },
});
onSessionChange(state => {
  const unlocked = state === 'connected';
  if (unlocked) eventStream.start();
  else eventStream.stop();
  $('app').hidden = !unlocked; $('app').inert = !unlocked;
  $('session-gate').hidden = unlocked;
  input('session-token').disabled = state === 'checking';
  $<HTMLButtonElement>('session-connect').disabled = state === 'checking';
  setText($('session-connect'), state === 'checking' ? m('Connecting…') : m('Connect'));
  if (unlocked) {
    if (lastPollError) { $('notice').hidden = true; lastPollError = ''; }
    updateDocumentState();
  }
  if (!unlocked) {
    tacticDrafts.clear();
    moduleFilters.invalidate(true);
    lintRun = null; setLintReport(null); lintFilters.clear(); showDiagnosticScope(false);
    $<HTMLButtonElement>('inspect-project').disabled = false;
    $('lint-summary').replaceChildren();
    navigationRequests.invalidate(); navigation.clear(); updateNavigation();
    projectRequest++; lastProject = null; replaceAnalysis(null); $('module-topology').replaceChildren();
    proofTargets.clear(); renderProofTargets();
    document.querySelectorAll<HTMLDialogElement>('dialog[open]').forEach(dialog => dialog.close('session-locked'));
    document.title = 'Verum Studio';
    if (sessionWasConnected) {
      setText($('session-error'), m('Session access expired. Reconnect using the current launch URL.'));
      // A replacement host has its own operation and agent identities. Keep
      // the editor draft and readable conversation, but retire old actions.
      operationSession++; receiptNavigation++; clearFilters(); pendingReceipt = null; receipts = []; selectedReceipt = null; renderResults();
      // The editor can survive a reconnect, but evidence, CBGR overlays and
      // in-flight inspector actions belong to the host that issued them.
      inspectRevision = null;
      scheduleInspectRefresh(0);
      analysisGeneration++; analysisPending = false;
      archive.sharedMessages = []; archive.nextShared = null; archive.mailboxLoaded = false; ++archive.mailboxRequest;
      providerSessions.clear(); removeConversations();
      document.querySelectorAll<HTMLButtonElement>('#agent-messages button').forEach(button => { button.disabled = true; });
      agentState(); connectionStatus(false);
    }
    if (state === 'locked') input('session-token').focus();
  }
  sessionWasConnected = unlocked;
});
setText($('session-endpoint'), location.origin);
async function connectWorkspace() {
  setText($('session-error'), '');
  try {
    await connectSession(input('session-token').value);
    input('session-token').value = '';
    await initialize();
    setPane('editor');
    if (!$('editor').hidden) editor.view.focus(); else $('editor-pane').focus();
  } catch (error) {
    if (isConnected()) fail(error);
    else { setText($('session-error'), errorText(error)); input('session-token').focus(); }
  }
}
$('session-form').addEventListener('submit', event => { event.preventDefault(); void connectWorkspace(); });
if (initialToken) { input('session-token').value = initialToken; void connectWorkspace(); }
// Real-time SSE (`GET /events`) pushes file, operation, agent (Codex + ACP), and debug updates in <10ms.
// Poll only as a fallback if the SSE stream drops.
window.setInterval(() => {
  if (!isConnected() || sseLive) return;
  pollEvents().catch(error => {
    if (sessionFailure(error)) return;
    const text = errorText(error); if (text !== lastPollError) { lastPollError = text; notice(m('Agent event stream: {error}', { error: text })); }
  });
}, 900);
window.setInterval(() => {
  if (!isConnected() || sseLive) return;
  refreshOperations().catch(error => {
    if (sessionFailure(error)) return;
    connectionStatus(false);
    const text = errorText(error); if (text !== lastPollError) { lastPollError = text; notice(m('Connection: {error}', { error: text })); }
  });
}, 15_000);
