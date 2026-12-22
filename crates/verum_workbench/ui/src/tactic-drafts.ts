import type { ProofItemView } from './debug-view.ts';
import type { SourceMode } from './model.ts';
import type { TabEntry } from './tabs.ts';

type Draft = {
  text: string;
  start: number;
  end: number;
  direction: 'forward' | 'backward' | 'none';
};
type Declaration = Pick<ProofItemView, 'name' | 'kind' | 'line' | 'proof_profile'>;

/** Keep only editable input. Judgments, suggestions and tactic output belong
 * to a particular inspection and must never follow a draft into a new card. */
class DraftPage {
  private readonly drafts = new Map<string, Draft>();

  bind(input: HTMLInputElement, item: Declaration, index: number, current: () => boolean) {
    // Even malformed files can contain two declarations with the same name
    // on one line. Never move a draft between them.
    const key = JSON.stringify([index, item.line, item.kind, item.name, item.proof_profile]);
    const draft = this.drafts.get(key);
    if (draft) {
      input.value = draft.text;
      input.setSelectionRange(draft.start, draft.end, draft.direction);
    }
    const remember = () => {
      if (!current()) return;
      if (!input.value) { this.drafts.delete(key); return; }
      this.drafts.set(key, {
        text: input.value, start: input.selectionStart ?? 0, end: input.selectionEnd ?? 0,
        direction: input.selectionDirection ?? 'none',
      });
    };
    input.addEventListener('input', remember);
    input.addEventListener('select', remember);
    input.addEventListener('blur', remember);
    return remember;
  }
}

/** EditorState changes on selection and decorations. Its immutable document
 * survives a tab snapshot and changes on edits. No source hashing or copies. */
export class TacticDrafts {
  private pages = new WeakMap<TabEntry<unknown>, { path: string; mode: SourceMode; doc: object; page: DraftPage }>();

  forDocument(tab: TabEntry<unknown> | undefined, doc: object, mode: SourceMode) {
    if (!tab) return new DraftPage();
    const previous = this.pages.get(tab);
    if (previous?.doc === doc && previous.mode === mode && previous.path === tab.path) return previous.page;
    const page = new DraftPage();
    this.pages.set(tab, { path: tab.path, mode, doc, page });
    return page;
  }

  forget(tab: TabEntry<unknown> | undefined) { if (tab) this.pages.delete(tab); }
  clear() { this.pages = new WeakMap(); }
}
