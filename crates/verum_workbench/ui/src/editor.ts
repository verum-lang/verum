import { EditorState, Compartment, StateEffect, StateField, RangeSet, RangeSetBuilder, type Transaction } from '@codemirror/state';
import { EditorView, Decoration, WidgetType, type DecorationSet, gutter, GutterMarker, keymap, lineNumbers, highlightActiveLine, highlightActiveLineGutter, drawSelection, rectangularSelection, hoverTooltip, activateHover, closeHoverTooltips, hasHoverTooltips, showTooltip, type Tooltip } from '@codemirror/view';
import { diagnosticCount, forEachDiagnostic, lintGutter, nextDiagnostic, previousDiagnostic, setDiagnostics, setDiagnosticsEffect } from '@codemirror/lint';
import { defaultKeymap, history, historyKeymap, undo, redo, toggleComment, isolateHistory } from '@codemirror/commands';
import { searchKeymap, highlightSelectionMatches, searchPanelOpen, closeSearchPanel, openSearchPanel, gotoLine, SearchQuery, getSearchQuery, setSearchQuery } from '@codemirror/search';
import { autocompletion, completionKeymap, snippet, startCompletion } from '@codemirror/autocomplete';
import { StreamLanguage, syntaxHighlighting, HighlightStyle, bracketMatching, indentOnInput, foldGutter, foldKeymap, foldService } from '@codemirror/language';
import { tags } from '@lezer/highlight';
import { translations } from './translations.ts';
import { currentLocale, m, t } from './i18n.ts';
import { renderDiagnosticTooltip, languageRequest, sameRevision, positionAt, rangeOffsets, textEditChanges, type DocumentRevision, type Diagnostic, type Range } from './language.ts';
import { editFileText } from './source.ts';
import { definitionTargets, type DefinitionResult } from './definition.ts';
import { isLibrarySource } from './library-source.ts';
import { renderHoverContent } from './hover-content.ts';
import type { CbgrGutterBadge } from './debug-view.ts';
import {
  formatSignatureParts,
  indexFoldingRanges,
  type InlayHintBadge,
  type LspFoldingRange,
  type SemanticTokenSpan,
  type SignatureInfo,
} from './semantic-tokens.ts';

const setBreakpointsEffect = StateEffect.define<number[]>();
const setDebugLineEffect = StateEffect.define<number | null>();
const setCbgrBadgesEffect = StateEffect.define<CbgrGutterBadge[]>();
const setInlayHintsEffect = StateEffect.define<InlayHintBadge[]>();
const setSemanticTokensEffect = StateEffect.define<SemanticTokenSpan[]>();
const setFoldingRangesEffect = StateEffect.define<Map<number, number>>();
const setSignatureTooltipEffect = StateEffect.define<Tooltip | null>();

export type EditorTypography = {
  fontSize: number;
  ligatures: boolean;
};

class InlayHintWidget extends WidgetType {
  readonly hint: InlayHintBadge;
  constructor(hint: InlayHintBadge) {
    super();
    this.hint = hint;
  }
  override eq(other: WidgetType): boolean {
    return other instanceof InlayHintWidget
      && other.hint.label === this.hint.label
      && other.hint.tooltip === this.hint.tooltip
      && other.hint.paddingLeft === this.hint.paddingLeft
      && other.hint.paddingRight === this.hint.paddingRight;
  }
  override toDOM(): HTMLElement {
    const span = document.createElement('span');
    span.className = 'cm-inlay-hint';
    if (this.hint.paddingLeft) span.style.marginLeft = '4px';
    if (this.hint.paddingRight) span.style.marginRight = '4px';
    span.textContent = this.hint.label;
    if (this.hint.tooltip) span.title = this.hint.tooltip;
    return span;
  }
}

// Preserve marks away from an edit without painting a changed identifier
// with its old role. Inlays describe expressions, so retire the whole line.
// Restrict the filter to changed chunks for the common single-keystroke case.
function mapUnedited(decos: DecorationSet, tr: Transaction, wholeLines = false): DecorationSet {
  if (!tr.docChanged || !decos.size) return decos;
  const changed: { from: number; to: number }[] = [];
  tr.changes.iterChangedRanges((from, to) => {
    if (wholeLines) {
      from = tr.startState.doc.lineAt(from).from;
      to = tr.startState.doc.lineAt(to).to;
    }
    changed.push({ from, to });
  });
  return decos.update({
    filterFrom: changed[0].from, filterTo: changed[changed.length - 1].to,
    filter(from, to) {
      // Binary search keeps a multi-cursor rename from scanning every edit
      // for every marked identifier.
      let lo = 0, hi = changed.length;
      while (lo < hi) {
        const mid = Math.floor((lo + hi) / 2);
        if (changed[mid].to < from) lo = mid + 1;
        else hi = mid;
      }
      return lo === changed.length || changed[lo].from > to;
    },
  }).map(tr.changes);
}

const inlayHintField = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(decos, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setInlayHintsEffect)) {
        const len = tr.state.doc.length;
        const widgets = effect.value
          .filter(h => Number.isInteger(h.offset) && h.offset >= 0 && h.offset <= len && h.label.length > 0)
          .sort((a, b) => a.offset - b.offset)
          .map(h => Decoration.widget({ widget: new InlayHintWidget(h), side: 1 }).range(h.offset));
        return Decoration.set(widgets);
      }
    }
    return mapUnedited(decos, tr, true);
  },
  provide: field => EditorView.decorations.from(field),
});

const semanticTokensField = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(decos, tr) {
    for (const effect of tr.effects) {
      if (!effect.is(setSemanticTokensEffect)) continue;
      // The decoder already delivers ordered, non-overlapping spans. Build
      // once and share each mark across all occurrences of the same role.
      const marks = new RangeSetBuilder<Decoration>();
      const styles = new Map<string, Decoration>();
      let end = 0;
      for (const span of effect.value) {
        if (!Number.isInteger(span.from) || !Number.isInteger(span.to) ||
            span.from < end || span.to <= span.from || span.to > tr.newDoc.length) continue;
        let mark = styles.get(span.className);
        if (!mark) {
          mark = Decoration.mark({ class: span.className });
          styles.set(span.className, mark);
        }
        marks.add(span.from, span.to, mark);
        end = span.to;
      }
      return marks.finish();
    }
    return mapUnedited(decos, tr);
  },
  provide: field => EditorView.decorations.from(field),
});

const lspFoldingField = StateField.define<Map<number, number>>({
  create: () => new Map(),
  update(current, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setFoldingRangesEffect)) return effect.value;
    }
    if (tr.docChanged) return new Map();
    return current;
  },
});

const signatureTooltipField = StateField.define<Tooltip | null>({
  create: () => null,
  update(current, tr) {
    for (const effect of tr.effects) {
      if (effect.is(setSignatureTooltipEffect)) return effect.value;
    }
    if (tr.docChanged || tr.selection) return null;
    return current;
  },
  provide: field => showTooltip.from(field),
});

// Prefer LSP AST folding ranges (imports, multi-line comments, match arms, proofs),
// falling back cleanly to structural brace-block folding.
const verumFoldService = foldService.of((state, lineStart, lineEnd) => {
  const lspFolds = state.field(lspFoldingField);
  if (lspFolds.size > 0) {
    const startLineNo = state.doc.lineAt(lineStart).number;
    const endLineNo = lspFolds.get(startLineNo);
    if (endLineNo && endLineNo > startLineNo && endLineNo <= state.doc.lines) {
      const to = state.doc.line(endLineNo).to;
      if (to > lineEnd) return { from: lineEnd, to };
    }
  }
  const text = state.doc.sliceString(lineStart, lineEnd);
  const openIdx = text.lastIndexOf('{');
  if (openIdx === -1) return null;
  if (text.indexOf('}', openIdx + 1) !== -1) return null;
  const from = lineStart + openIdx + 1;
  let depth = 1;
  const maxPos = Math.min(state.doc.length, from + 32768);
  const tail = state.doc.sliceString(from, maxPos);
  let inString = false;
  let escaped = false;
  for (let i = 0; i < tail.length; i++) {
    const ch = tail[i];
    if (inString) {
      if (escaped) { escaped = false; continue; }
      if (ch === '\\') { escaped = true; continue; }
      if (ch === '"') inString = false;
      continue;
    }
    if (ch === '"') { inString = true; continue; }
    if (ch === '{') depth++;
    else if (ch === '}') {
      depth--;
      if (depth === 0) {
        const to = from + i;
        return to > lineEnd ? { from, to } : null;
      }
    }
  }
  return null;
});

class BreakpointMarker extends GutterMarker {
  override toDOM() {
    const span = document.createElement('span');
    span.className = 'cm-bp-dot';
    span.textContent = '●';
    span.title = 'Breakpoint (click to remove)';
    return span;
  }
}
const bpMarker = new BreakpointMarker();

class CbgrTierMarker extends GutterMarker {
  readonly badge: CbgrGutterBadge;
  constructor(badge: CbgrGutterBadge) {
    super();
    this.badge = badge;
  }
  override eq(other: GutterMarker): boolean {
    return other instanceof CbgrTierMarker
      && other.badge.tier === this.badge.tier
      && other.badge.promotable === this.badge.promotable
      && other.badge.title === this.badge.title;
  }
  override toDOM() {
    const span = document.createElement('span');
    const cls = this.badge.promotable
      ? 't0-promotable'
      : this.badge.tier === 1
        ? 't1'
        : this.badge.tier === 2
          ? 't2'
          : 't0';
    span.className = `cm-cbgr-badge ${cls}`;
    span.textContent = this.badge.promotable ? 'T0↑' : `T${this.badge.tier}`;
    span.title = this.badge.title;
    return span;
  }
}

const breakpointField = StateField.define<RangeSet<GutterMarker>>({
  create: () => RangeSet.empty,
  update(set, tr) {
    let next = set.map(tr.changes);
    for (const effect of tr.effects) {
      if (effect.is(setBreakpointsEffect)) {
        const ranges = effect.value
          .filter(line => line >= 1 && line <= tr.state.doc.lines)
          .map(line => bpMarker.range(tr.state.doc.line(line).from));
        next = RangeSet.of(ranges, true);
      }
    }
    return next;
  },
});

const cbgrGutterField = StateField.define<RangeSet<GutterMarker>>({
  create: () => RangeSet.empty,
  update(set, tr) {
    let next = set.map(tr.changes);
    for (const effect of tr.effects) {
      if (effect.is(setCbgrBadgesEffect)) {
        const ranges = effect.value
          .filter(b => b.line >= 1 && b.line <= tr.state.doc.lines)
          .map(b => new CbgrTierMarker(b).range(tr.state.doc.line(b.line).from));
        next = RangeSet.of(ranges, true);
      }
    }
    return next;
  },
});

const debugLineDeco = Decoration.line({ class: 'cm-debug-active-line' });
const debugLineField = StateField.define<DecorationSet>({
  create: () => Decoration.none,
  update(decos, tr) {
    let next = decos.map(tr.changes);
    for (const effect of tr.effects) {
      if (effect.is(setDebugLineEffect)) {
        const line = effect.value;
        if (line !== null && line >= 1 && line <= tr.state.doc.lines) {
          next = Decoration.set([debugLineDeco.range(tr.state.doc.line(line).from)]);
        } else {
          next = Decoration.none;
        }
      }
    }
    return next;
  },
  provide: field => EditorView.decorations.from(field),
});

type Location = { uri: string; range: Range };
// Tooltips and panel rows belong to the same analysis. Use its guard even
// when a retained tooltip dispatches a click after CodeMirror replaced it.
type DiagnosticGuard = <Args extends unknown[]>(action: (...args: Args) => unknown) => (...args: Args) => unknown;

type LanguageHooks = {
  revision: () => DocumentRevision;
  workspaceRoot?: () => string;
  navigate: (location: Location, current?: () => boolean) => Promise<void>;
  peek: (locations: Location[], current: () => boolean) => Promise<void>;
  explain?: (code: string) => void;
  failure: (error: unknown) => void;
};
type CompletionItem = { label: string; detail?: string; insertText?: string; insertTextFormat?: number; textEdit?: { range: Range; newText: string }; additionalTextEdits?: unknown[] };

// Canonical Verum keyword set per grammar/verum.ebnf (no Rust keywords such as pub/struct/enum/impl/trait/use/crate).
export const VERUM_KEYWORDS: ReadonlySet<string> = new Set([
  // Core reserved & primary
  'let', 'fn', 'is', 'type', 'where', 'using',
  // Control flow
  'if', 'else', 'match', 'return', 'for', 'while', 'loop', 'break', 'continue',
  // Async, structured concurrency & error handling
  'async', 'await', 'spawn', 'select', 'nursery', 'defer', 'errdefer', 'try', 'throw', 'throws', 'recover', 'finally', 'yield',
  // Visibility & modifiers (Verum uses `public`, not Rust's `pub`)
  'public', 'internal', 'protected', 'private', 'mut', 'const', 'static', 'volatile', 'unsafe', 'pure', 'meta', 'affine', 'linear', 'checked', 'ref', 'move',
  // Modules, protocols, contexts & FFI
  'module', 'mount', 'implement', 'protocol', 'extends', 'context', 'provide', 'inject', 'layer', 'ffi', 'extern', 'self', 'super', 'cog',
  // Metaprogramming & type constructs
  'quote', 'stage', 'lift', 'stream', 'tensor', 'set', 'gen', 'as', 'in', 'with', 'unknown', 'typeof', 'view', 'pattern', 'some', 'inductive', 'coinductive', 'cofix',
  // Verification & formal proofs
  'theorem', 'lemma', 'axiom', 'corollary', 'proof', 'calc', 'have', 'show', 'suffices', 'obtain', 'by', 'qed', 'induction', 'cases', 'contradiction', 'forall', 'exists', 'implies', 'invariant', 'requires', 'ensures', 'decreases', 'result',
]);
const keywords = VERUM_KEYWORDS;
// Lexical coloring only. Compiler diagnostics and semantic claims come from Verum.
const verum = StreamLanguage.define({
  startState: () => ({ commentDepth: 0 }),
  token(stream, state) {
    if (state.commentDepth) {
      while (!stream.eol()) {
        if (stream.match('/*')) state.commentDepth++;
        else if (stream.match('*/')) { if (--state.commentDepth === 0) break; }
        else stream.next();
      }
      return 'comment';
    }
    if (stream.eatSpace()) return null;
    if (stream.match('//')) { stream.skipToEnd(); return 'comment'; }
    if (stream.match('/*')) { state.commentDepth = 1; return 'comment'; }
    if (stream.match(/(?:f|b)?"/)) {
      let escaped = false;
      while (!stream.eol()) {
        const char = stream.next();
        if (char === '"' && !escaped) break;
        escaped = char === '\\' && !escaped;
      }
      return 'string';
    }
    if (stream.match(/(?:0[xX][\da-fA-F_]+|0[bB][01_]+|\d[\d_]*(?:\.[\d_]+)?(?:[eE][+-]?\d+)?)/)) return 'number';
    if (stream.match(/@[\p{L}_][\p{L}\p{N}_]*/u)) return 'meta';
    const word = stream.match(/[\p{L}_][\p{L}\p{N}_]*/u);
    if (word && typeof word !== 'boolean') {
      if (keywords.has(word[0])) return 'keyword';
      if (/^(true|false)$/.test(word[0])) return 'bool';
      return /^\p{Lu}/u.test(word[0]) ? 'typeName' : 'variableName';
    }
    if (stream.match(/[+*/%=!<>:&|?~^-]+/)) return 'operator';
    stream.next(); return null;
  },
  languageData: { commentTokens: { line: '//', block: { open: '/*', close: '*/' } } },
});

const theme = new Compartment();
const language = new Compartment();
const typography = new Compartment();
function typographyExtension(opts: EditorTypography) {
  const size = Math.max(11, Math.min(22, Math.round(opts.fontSize)));
  return EditorView.theme({
    '&': { fontSize: `${size}px` },
    '.cm-content, .cm-gutter': {
      fontVariantLigatures: opts.ligatures ? 'contextual' : 'none',
    },
  });
}
function editorLanguage(verumEnabled = true) {
  const phrases = currentLocale() === 'ru' ? {
    ...translations,
    'replaced match on line $': translations['replaced match on line {line}'].replace('{line}', '$'),
    'replaced $ matches': translations['replaced {count} matches'].replace('{count}', '$'),
  } : {};
  return [EditorState.phrases.of(phrases), EditorView.contentAttributes.of({ 'aria-label': t(m(verumEnabled ? 'Verum source code' : 'Project text')), spellcheck: 'false' })];
}
function editorTheme(dark: boolean) {
  return [EditorView.theme({
    '&': { color: 'var(--text)', backgroundColor: 'var(--editor)' },
    '.cm-cursor': { borderLeftColor: 'var(--accent)' },
    '.cm-activeLine, .cm-activeLineGutter': { backgroundColor: 'var(--line)' },
    '&.cm-focused .cm-selectionBackground, .cm-selectionBackground, ::selection': { backgroundColor: 'var(--selection)' },
    '.cm-tooltip': { backgroundColor: 'var(--surface)', borderColor: 'var(--border)', color: 'var(--text)' },
    '.cm-panels': { backgroundColor: 'var(--surface)', color: 'var(--text)' },
    '.cm-searchMatch': { backgroundColor: dark ? '#8a722d88' : '#f7d77777' },
  }, { dark }), syntaxHighlighting(HighlightStyle.define([
    { tag: tags.keyword, color: 'var(--syntax-keyword)' },
    { tag: [tags.string, tags.special(tags.string)], color: 'var(--syntax-string)' },
    { tag: tags.comment, color: 'var(--syntax-comment)', fontStyle: 'italic' },
    { tag: [tags.number, tags.bool], color: 'var(--syntax-number)' },
    { tag: tags.typeName, color: 'var(--syntax-type)' },
    { tag: [tags.meta, tags.operator], color: 'var(--syntax-operator)' },
  ]))];
}

export type EditorSnapshot = {
  state: EditorState;
  originalSeparators: string | null;
  verumEnabled: boolean;
  scrollTop: number;
  scrollLeft: number;
};

export function makeEditor(parent: HTMLElement, source: string, onChange: (source: string, mapPosition: (position: number, association: -1 | 1) => number) => void, onSelection: (line: number, column: number) => void) {
  let hooks: LanguageHooks | null = null;
  let breakpointToggle: ((line: number) => void) | null = null;
  let originalSeparators = source.includes('\r') ? source : null;
  let verumEnabled = true;
  let currentTypography: EditorTypography = { fontSize: 13, ligatures: true };
  let hoverGeneration = 0, pendingHovers = 0;
  let pendingDefinition: symbol | undefined;
  let pendingSignature: symbol | undefined;
  // CodeMirror documents are immutable. Reuse their serialized text across
  // selection, diagnostics and language requests until the document changes.
  let serialized: { doc: EditorState['doc']; text: string } | undefined;
  function textOf(doc: EditorState['doc']) {
    if (serialized?.doc !== doc) serialized = { doc, text: doc.toString() };
    return serialized.text;
  }
  function switchDocument() {
    pendingDefinition = undefined;
    pendingSignature = undefined;
    hoverGeneration++;
    serialized = undefined;
  }
  const syntax = new Compartment();
  // These bindings belong to Studio's editable registry, including their removal.
  const hover = (editor: EditorView) => {
    if (!hooks || !verumEnabled) return false;
    activateHover(editor, editor.state.selection.main.head, 1, {
      tooltip: languageHover,
      until: transaction => transaction.docChanged || !!transaction.selection,
    });
    return true;
  };
  // CodeMirror does not move when the only matching range is already
  // selected, for example after opening it from the diagnostics filter.
  function visitDiagnostic(move: typeof nextDiagnostic) {
    return (editor: EditorView) => {
      if (move(editor)) return true;
      const { from, to } = editor.state.selection.main;
      let selected = false;
      forEachDiagnostic(editor.state, (_, start, end) => {
        if (from === start && to === end) selected = true;
      });
      if (!selected) return false;
      activateHover(editor, from, 1, {
        until: tr => tr.docChanged || !!tr.selection || tr.effects.some(effect => effect.is(setDiagnosticsEffect)),
      });
      return true;
    };
  }
  const actions = {
    undo, redo, find: openSearchPanel, gotoLine, comment: toggleComment, complete: startCompletion, hover,
    nextDiagnostic: visitDiagnostic(nextDiagnostic), previousDiagnostic: visitDiagnostic(previousDiagnostic),
  };
  const managed = new Set([...Object.values(actions), nextDiagnostic, previousDiagnostic]);
  const editingKeys = [...completionKeymap, ...defaultKeymap, ...historyKeymap, ...searchKeymap].filter(binding => !binding.run || !managed.has(binding.run));
  async function lookup(method: string, peek = false, offset = view.state.selection.main.head) {
    if (!hooks || !verumEnabled) return;
    const owner = hooks, ticket = pendingDefinition = Symbol();
    const revision = owner.revision(), selection = view.state.selection;
    const current = () => pendingDefinition === ticket && owner === hooks &&
      sameRevision(revision, owner.revision()) && selection.eq(view.state.selection);
    try {
      const reply = await languageRequest<DefinitionResult>(revision, method, positionAt(revision.source, offset));
      if (!current()) return;
      const targets = definitionTargets(reply.result);
      if (!targets.length) throw new Error(t(m('No matching declaration at this position.')));
      if (peek || targets.length > 1) await owner.peek(targets, current);
      else await owner.navigate(targets[0], current);
    } catch (error) {
      if (current()) owner.failure(error);
    } finally {
      if (pendingDefinition === ticket) pendingDefinition = undefined;
    }
  }
  const definition = () => lookup('textDocument/definition');
  const peekDefinition = () => lookup('textDocument/definition', true);
  const typeDefinition = () => lookup('textDocument/typeDefinition');
  const implementation = () => lookup('textDocument/implementation');
  const mac = /Mac|iPhone|iPad/.test(navigator.platform);
  const modified = (event: MouseEvent | KeyboardEvent) =>
    !event.shiftKey && !event.altKey && (mac ? event.metaKey && !event.ctrlKey : event.ctrlKey && !event.metaKey);
  function pointsAtSource(event: MouseEvent) {
    return !!hooks && verumEnabled && event.button === 0 && modified(event)
      && event.target instanceof Element && !!event.target.closest('.cm-line')
      && !event.target.closest('.cm-inlay-hint, .cm-foldPlaceholder, button, a');
  }
  const definitionLinks = EditorView.domEventHandlers({
    // Keep the original cursor and selection for Back. The actual lookup
    // must use the clicked text position, not the current insertion point.
    mousedown(event) { return pointsAtSource(event); },
    click(event, editor) {
      if (!pointsAtSource(event)) return false;
      const offset = editor.posAtCoords({ x: event.clientX, y: event.clientY });
      if (offset === null) return false;
      editor.focus();
      void lookup('textDocument/definition', false, offset);
      return true;
    },
    mousemove(event, editor) { editor.contentDOM.classList.toggle('definition-modifier', verumEnabled && modified(event)); },
    keydown(event, editor) { editor.contentDOM.classList.toggle('definition-modifier', verumEnabled && modified(event)); },
    keyup(event, editor) { editor.contentDOM.classList.toggle('definition-modifier', verumEnabled && modified(event)); },
    blur(_, editor) { editor.contentDOM.classList.remove('definition-modifier'); },
  });
  async function format() {
    if (!hooks || !verumEnabled || view.state.readOnly) return;
    const revision = hooks.revision(), document = view.state.doc;
    const reply = await languageRequest<unknown>(revision, 'textDocument/formatting', { tabSize: view.state.tabSize, insertSpaces: true });
    if (!sameRevision(revision, hooks.revision()) || document !== view.state.doc) throw new Error(t(m('The document changed while formatting. Run the command again.')));
    const changes = textEditChanges(revision.source, reply.result);
    if (!changes) throw new Error(t(m('The formatter returned invalid edits. No changes were applied.')));
    if (changes.length) view.dispatch({ changes, annotations: isolateHistory.of('full'), userEvent: 'input.format' });
    view.focus();
  }
  const languageHover = hoverTooltip(async (_view, position) => {
    if (!hooks || !verumEnabled) return null;
    const revision = hooks.revision(), generation = hoverGeneration;
    pendingHovers++;
    try {
      const reply = await languageRequest<{ contents: unknown; range?: Range } | null>(revision, 'textDocument/hover', positionAt(revision.source, position));
      if (!reply.result || generation !== hoverGeneration || !sameRevision(revision, hooks.revision())) return null;
      const dom = renderHoverContent(reply.result.contents, view.dom.ownerDocument);
      if (!dom) return null;
      const links = dom.ownerDocument.createElement('div');
      links.className = 'definition-actions';
      for (const peek of [false, true]) {
        const action = dom.ownerDocument.createElement('button');
        action.type = 'button'; action.className = 'quiet-button';
        action.textContent = t(m(peek ? 'Peek definition' : 'Go to definition'));
        action.addEventListener('click', () => {
          if (!hooks || generation !== hoverGeneration || !sameRevision(revision, hooks.revision())) return;
          view.dispatch({ effects: closeHoverTooltips });
          view.focus();
          void lookup('textDocument/definition', peek, position);
        });
        links.append(action);
      }
      dom.append(links);
      const range = reply.result.range ? rangeOffsets(revision.source, reply.result.range) : null;
      return { pos: range?.from ?? position, end: range?.to, above: true, create: () => ({ dom }) };
    } catch { return null; }
    finally { pendingHovers--; }
  });
  const bpGutter = gutter({
    class: 'cm-bp-gutter',
    markers: v => v.state.field(breakpointField),
    initialSpacer: () => bpMarker,
    domEventHandlers: {
      mousedown(v, line) {
        if (!verumEnabled || view.state.readOnly || !breakpointToggle) return false;
        const lineNo = v.state.doc.lineAt(line.from).number;
        breakpointToggle(lineNo);
        return true;
      },
    },
  });
  const cbgrGutter = gutter({
    class: 'cm-cbgr-gutter',
    markers: v => v.state.field(cbgrGutterField),
  });
  const access = new Compartment();
  let readOnly = false;
  function permissions() {
    return readOnly ? [
      EditorState.readOnly.of(true), EditorView.editable.of(false),
      EditorView.contentAttributes.of({ 'aria-readonly': 'true', tabindex: '0' }),
      // CodeMirror's readOnly facet alone does not guard programmatic edits.
      EditorState.transactionFilter.of(tr => tr.docChanged ? [] : tr),
    ] : [];
  }
  const stateFor = (source: string) => EditorState.create({ doc: source, extensions: [
      access.of(permissions()), definitionLinks,
      breakpointField, cbgrGutterField, debugLineField, inlayHintField, semanticTokensField, lspFoldingField, signatureTooltipField, bpGutter, cbgrGutter,
      lineNumbers(), foldGutter(), verumFoldService, lintGutter(), highlightActiveLineGutter(), history(), drawSelection(), rectangularSelection(),
      highlightActiveLine(), highlightSelectionMatches(), bracketMatching(), indentOnInput(), syntax.of(verumEnabled ? verum : []),
      autocompletion({ defaultKeymap: false, override: [async context => {
        const word = context.matchBefore(/[\p{L}_][\p{L}\p{N}_]*/u);
        if (!word || (!context.explicit && word.from === word.to)) return null;
        if (!hooks || !verumEnabled || context.state.readOnly) return null;
        const revision = hooks.revision();
        try {
          const reply = await languageRequest<CompletionItem[] | { items: CompletionItem[] } | null>(revision, 'textDocument/completion', positionAt(revision.source, context.pos));
          if (!sameRevision(revision, hooks.revision()) || context.aborted) return null;
          const items = Array.isArray(reply.result) ? reply.result : reply.result?.items || [];
          return { from: word.from, options: items.filter(item => !item.additionalTextEdits?.length).flatMap(item => {
            const range = item.textEdit ? rangeOffsets(revision.source, item.textEdit.range) : { from: word.from, to: word.to };
            if (!range) return [];
            return [{ label: item.label, detail: item.detail, apply: (editor: EditorView) => {
              if (textOf(editor.state.doc) !== revision.source) return;
              const insert = item.textEdit?.newText ?? item.insertText ?? item.label;
              if (item.insertTextFormat === 2) { snippet(insert)(editor, { label: item.label }, range.from, range.to); return; }
              editor.dispatch({ changes: { ...range, insert }, selection: { anchor: range.from + insert.length }, userEvent: 'input.complete' });
            } }];
          }) };
        } catch { return null; }
      }] }),
      keymap.of([{ key: 'Escape', run: editor => {
        if (pendingDefinition) {
          pendingDefinition = undefined;
          return true;
        }
        if (pendingSignature || editor.state.field(signatureTooltipField)) {
          pendingSignature = undefined;
          editor.dispatch({ effects: setSignatureTooltipEffect.of(null) });
          return true;
        }
        if (!hasHoverTooltips(editor.state) && !pendingHovers) return false;
        hoverGeneration++;
        editor.dispatch({ effects: closeHoverTooltips });
        return true;
      } }, ...foldKeymap, ...editingKeys]),
      languageHover,
      EditorState.tabSize.of(4),
      language.of(editorLanguage(verumEnabled)),
      theme.of(editorTheme(document.documentElement.dataset.theme === 'dark')),
      typography.of(typographyExtension(currentTypography)),
      EditorView.updateListener.of(update => {
        if (update.docChanged || update.selectionSet) { pendingSignature = undefined; pendingDefinition = undefined; }
        if (update.docChanged) {
          if (originalSeparators !== null) {
            const edits: { from: number; to: number; insert: string }[] = [];
            update.changes.iterChanges((from, to, _from, _to, insert) => edits.push({ from, to, insert: insert.toString() }));
            originalSeparators = editFileText(originalSeparators, edits);
          }
          onChange(textOf(update.state.doc), (position, association) => update.changes.mapPos(position, association));
        }
        if (update.selectionSet || update.docChanged) {
          const offset = update.state.selection.main.head;
          const line = update.state.doc.lineAt(offset);
          onSelection(line.number, offset - line.from + 1);
        }
      }),
    ] });
  const view = new EditorView({ parent, state: stateFor(source) });
  return {
    view,
    source: () => textOf(view.state.doc),
    fileSource: () => originalSeparators ?? textOf(view.state.doc),
    connectLanguage(value: LanguageHooks) { hooks = value; },
    onToggleBreakpoint(cb: (line: number) => void) { breakpointToggle = cb; },
    setBreakpoints(lines: number[]) {
      view.dispatch({ effects: setBreakpointsEffect.of(lines) });
    },
    setDebugLine(line: number | null) {
      const effects: StateEffect<unknown>[] = [setDebugLineEffect.of(line)];
      if (line !== null && line >= 1 && line <= view.state.doc.lines) {
        const pos = view.state.doc.line(line).from;
        view.dispatch({ effects, selection: { anchor: pos }, scrollIntoView: true });
      } else {
        view.dispatch({ effects });
      }
    },
    setCbgrBadges(badges: CbgrGutterBadge[]) {
      view.dispatch({ effects: setCbgrBadgesEffect.of(badges) });
    },
    setInlayHints(hints: InlayHintBadge[]) {
      view.dispatch({ effects: setInlayHintsEffect.of(hints) });
    },
    setSemanticTokens(spans: SemanticTokenSpan[]) {
      view.dispatch({ effects: setSemanticTokensEffect.of(spans) });
    },
    setFoldingRanges(ranges: readonly LspFoldingRange[] | null | undefined) {
      view.dispatch({ effects: setFoldingRangesEffect.of(indexFoldingRanges(ranges)) });
    },
    setTypography(next: Partial<EditorTypography>) {
      currentTypography = { ...currentTypography, ...next };
      view.dispatch({ effects: typography.reconfigure(typographyExtension(currentTypography)) });
      return currentTypography;
    },
    typography: () => ({ ...currentTypography }),
    async refreshSignatureHelp() {
      if (!hooks || !verumEnabled || view.state.readOnly) return;
      const revision = hooks.revision();
      const head = view.state.selection.main.head;
      const request = pendingSignature = Symbol();
      const current = () => pendingSignature === request && hooks && sameRevision(revision, hooks.revision());
      try {
        const reply = await languageRequest<{
          signatures?: SignatureInfo[];
          activeSignature?: number;
          activeParameter?: number;
        } | null>(revision, 'textDocument/signatureHelp', positionAt(revision.source, head));
        if (!current()) return;
        const sigs = reply.result?.signatures;
        if (!sigs || !sigs.length) {
          view.dispatch({ effects: setSignatureTooltipEffect.of(null) });
          return;
        }
        const active = sigs[reply.result?.activeSignature ?? 0] ?? sigs[0];
        const parts = formatSignatureParts(active, reply.result?.activeParameter);
        const sigDoc = typeof active.documentation === 'string'
          ? active.documentation
          : active.documentation?.value ?? null;
        const tip: Tooltip = {
          pos: head,
          above: true,
          create: () => {
            const dom = document.createElement('div');
            dom.className = 'cm-signature-tooltip';
            const label = document.createElement('code');
            if (parts.active) {
              if (parts.before) label.append(document.createTextNode(parts.before));
              const hi = document.createElement('strong');
              hi.className = 'cm-sig-active-param';
              hi.textContent = parts.active;
              label.append(hi);
              if (parts.after) label.append(document.createTextNode(parts.after));
            } else {
              label.textContent = active.label;
            }
            dom.append(label);
            const docText = parts.paramDoc ?? sigDoc;
            if (docText) {
              const p = document.createElement('div');
              p.className = 'cm-sig-doc';
              p.textContent = docText;
              dom.append(p);
            }
            return { dom };
          },
        };
        view.dispatch({ effects: setSignatureTooltipEffect.of(tip) });
      } catch {
        if (current()) view.dispatch({ effects: setSignatureTooltipEffect.of(null) });
      } finally {
        if (pendingSignature === request) pendingSignature = undefined;
      }
    },
    document(path: string) {
      switchDocument();
      verumEnabled = path.endsWith('.vr');
      readOnly = isLibrarySource(path);
      view.dispatch({ effects: [
        setSignatureTooltipEffect.of(null),
        access.reconfigure(permissions()),
        syntax.reconfigure(verumEnabled ? verum : []),
        language.reconfigure(editorLanguage(verumEnabled)),
      ] });
    },
    definition,
    peekDefinition,
    typeDefinition,
    implementation,
    format,
    applyLintFix(changes: { from: number; to: number; insert: string }[]) {
      view.dispatch({ changes, annotations: isolateHistory.of('full'), userEvent: 'input.lint' });
      view.focus();
    },
    applyEdits(changes: { from: number; to: number; insert: string }[], userEvent = 'input.refactor') {
      if (!changes.length) return;
      view.dispatch({ changes, annotations: isolateHistory.of('full'), userEvent });
      view.focus();
    },
    captureSnapshot(): EditorSnapshot {
      return {
        state: view.state,
        originalSeparators,
        verumEnabled,
        scrollTop: view.scrollDOM.scrollTop,
        scrollLeft: view.scrollDOM.scrollLeft,
      };
    },
    restoreSnapshot(snapshot: EditorSnapshot) {
      switchDocument();
      originalSeparators = snapshot.originalSeparators;
      verumEnabled = snapshot.verumEnabled;
      readOnly = snapshot.state.readOnly;
      // A tooltip belongs to the previous activation, even if the restored
      // tab has identical text and cursor coordinates.
      view.setState(snapshot.state.field(signatureTooltipField)
        ? snapshot.state.update({ effects: setSignatureTooltipEffect.of(null) }).state
        : snapshot.state);
      view.scrollDOM.scrollTop = snapshot.scrollTop;
      view.scrollDOM.scrollLeft = snapshot.scrollLeft;
      const offset = view.state.selection.main.head;
      const line = view.state.doc.lineAt(offset);
      onSelection(line.number, offset - line.from + 1);
    },
    selection: () => ({ anchor: view.state.selection.main.anchor, head: view.state.selection.main.head }),
    restoreSelection(anchor: number, head: number, viewport?: {top: number; left: number}) {
      const end = view.state.doc.length;
      if (![anchor, head].every(position => Number.isInteger(position) && position >= 0 && position <= end)) return false;
      view.dispatch({ selection: { anchor, head }, scrollIntoView: !viewport });
      view.focus();
      if (viewport) { view.scrollDOM.scrollTop = viewport.top; view.scrollDOM.scrollLeft = viewport.left; }
      return true;
    },
    actions: Object.fromEntries(Object.entries(actions).map(([id, action]) => [id, () => { view.focus(); return action(view); }])) as Record<keyof typeof actions, () => boolean>,
    hasDiagnostics: () => diagnosticCount(view.state) > 0,
    clearDiagnostics() { view.dispatch(setDiagnostics(view.state, [])); },
    diagnostics(source: string, diagnostics: Diagnostic[], checked: DiagnosticGuard) {
      if (textOf(view.state.doc) !== source) return;
      view.dispatch(setDiagnostics(view.state, diagnostics.flatMap(diagnostic => {
        const range = rangeOffsets(source, diagnostic.range);
        const label = [diagnostic.source, diagnostic.code].filter(value => value != null).join(' ');
        return range ? [{ ...range, message: diagnostic.message, source: label,
          renderMessage: (view: EditorView) => {
            const doc = view.dom.ownerDocument;
            const currentHooks = hooks;
            return renderDiagnosticTooltip(doc, diagnostic, {
              currentPath: currentHooks?.revision().path ?? '',
              workspaceRoot: currentHooks?.workspaceRoot?.() ?? '',
              navigate: currentHooks
                ? checked((location: Location) => { void currentHooks.navigate(location).catch(currentHooks.failure); })
                : undefined,
              explain: currentHooks?.explain ? checked(currentHooks.explain) : undefined,
            });
          },
          severity: diagnostic.severity === 1 ? 'error' as const : diagnostic.severity === 2 ? 'warning' as const : 'info' as const }] : [];
      })));
    },
    select(range: Range) {
      const offsets = rangeOffsets(textOf(view.state.doc), range);
      if (offsets) { view.dispatch({ selection: { anchor: offsets.from, head: offsets.to }, scrollIntoView: true }); view.focus(); }
    },
    replace(source: string) {
      switchDocument();
      originalSeparators = source.includes('\r') ? source : null;
      // Each opened file owns its undo history; an undo must never restore another file.
      view.setState(stateFor(source)); onSelection(1, 1);
    },
    theme(dark: boolean) { view.dispatch({ effects: theme.reconfigure(editorTheme(dark)) }); },
    language() {
      const searchOpen = searchPanelOpen(view.state), focus = document.activeElement;
      const searchFocused = focus instanceof HTMLElement && !!focus.closest('.cm-search');
      const fieldName = focus instanceof HTMLInputElement ? focus.name : null;
      if (searchOpen) {
        const field = (name: string) => view.dom.querySelector<HTMLInputElement>(`.cm-search input[name="${name}"]`);
        const query = getSearchQuery(view.state);
        view.dispatch({ effects: setSearchQuery.of(new SearchQuery({
          ...query, search: field('search')?.value ?? query.search, replace: field('replace')?.value ?? query.replace,
          caseSensitive: field('case')?.checked ?? query.caseSensitive,
          regexp: field('re')?.checked ?? query.regexp, wholeWord: field('word')?.checked ?? query.wholeWord,
        })) });
        closeSearchPanel(view);
      }
      view.dispatch({ effects: language.reconfigure(editorLanguage(verumEnabled)) });
      if (searchOpen) {
        openSearchPanel(view);
        if (searchFocused && fieldName) view.dom.querySelector<HTMLInputElement>(`.cm-search input[name="${fieldName}"]`)?.focus();
        else if (focus instanceof HTMLElement) focus.focus({ preventScroll: true });
      }
    },
  };
}
