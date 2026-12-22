import type { ProofItemView as Item } from './debug-view.ts';
import type { Receipt } from './model.ts';
import { m, setAttribute, setText, type Localized } from './i18n.ts';

type InspectActions = {
  current: () => boolean;
  jump: (line: number) => void;
  receipt: (id: string) => void;
};

/** History can evict a successful check without sending a replacement.
 * Compare the final, version-ordered history after merging host updates. */
export function proofReceiptsChanged(before: readonly Receipt[], after: readonly Receipt[], path: string) {
  const relevant = (r: Receipt) => r.kind === 'proof' && r.path === path;
  const previous = before.filter(relevant);
  const current = after.filter(relevant);
  return previous.length !== current.length || current.some((r, i) => {
    const old = previous[i];
    return old.id !== r.id || old.version !== r.version || old.status !== r.status
      || old.source_hash !== r.source_hash || old.source_mode !== r.source_mode
      || old.saved_requires !== r.saved_requires || old.check_requires !== r.check_requires
      || old.proof_profile !== r.proof_profile || old.declaration !== r.declaration;
  });
}

function label(tag: 'p' | 'span' | 'summary', text: Localized, style = '') {
  const element = document.createElement(tag);
  element.className = style;
  setText(element, text);
  return element;
}

function action(text: string | Localized, click: () => void, style = 'quiet-button') {
  const button = document.createElement('button');
  button.type = 'button';
  button.className = style;
  setText(button, text);
  button.addEventListener('click', click);
  return button;
}

/** Inspection matches lexical names, including text that may be shadowed or
 * commented out. Only the recorded checker judgment can report verification. */
export function proofInspector(items: readonly Item[], sourceMode: 'source' | 'script', actions: InspectActions) {
  const names = new Map<string, Item | null>();
  for (const item of items) {
    const leaf = item.name.slice(item.name.lastIndexOf('.') + 1);
    for (const key of new Set([item.name, leaf])) names.set(key, names.has(key) ? null : item);
  }

  function jump(item: Item) {
    const { line } = item;
    const button = action(m('{name} · line {line}', { name: item.name, line }), () => {
      if (actions.current()) actions.jump(line);
    });
    setAttribute(button, 'title', m('Jump to line {line}', { line }));
    return button;
  }

  const canCheck = (item: Item) => item.kind !== 'axiom' && !!item.proof_profile
    && sourceMode === 'source' && names.get(item.name) === item;

  function header(item: Item) {
    const row = document.createElement('div');
    row.className = 'inspect-card-head';
    row.append(jump(item));
    const kind = document.createElement('span');
    kind.className = 'badge';
    kind.textContent = [item.kind, item.verify_mode, item.proof_mode].filter(Boolean).join(' · ');
    row.append(kind);
    if (item.kind === 'axiom') {
      row.append(label('span', m('Assumption'), 'honesty-pill warn'));
    } else if (!canCheck(item)) {
      row.append(label('span', m('Source only'), 'badge'));
    } else {
      row.append(judgment(item));
    }
    if (item.honesty_status === 'blocked') row.append(label('span', m('Source check blocked'), 'honesty-pill blocked'));
    if (item.honesty_status === 'warn') row.append(label('span', m('Source warning'), 'honesty-pill warn'));
    return row;
  }

  function judgment(item: Item) {
    const id = item.verification_receipt;
    const status = id ? item.verification_status : undefined;
    const verdict = status === 'verified' ? m('Verified') : status === 'rejected' ? m('Rejected')
      : status === 'saved' ? m('Saved result') : status === 'vacuous' ? m('No admissible inputs') : status === 'inconclusive' ? m('Inconclusive') : status === 'running' ? m('running') : m('Unchecked');
    if (id && status && status !== 'unchecked') {
      const style = status === 'verified' ? 'succeeded' : status === 'rejected' || status === 'vacuous' ? 'failed' : status;
      const scope = item.proof_profile === 'verum-source-finite/1' ? m('Finite function contract') : m('Logical theorem');
      const receipt = action(verdict, () => {
        if (actions.current() && receipt.parentNode) actions.receipt(id);
      }, `quiet-button badge ${style}`);
      const title = m('{scope} · {verdict} · Open operation receipt', { scope, verdict });
      setAttribute(receipt, 'title', title);
      setAttribute(receipt, 'aria-label', title);
      receipt.dataset.verdict = '';
      return receipt;
    }
    const unchecked = label('span', verdict, 'badge');
    unchecked.dataset.verdict = '';
    return unchecked;
  }

  function references(item: Item) {
    const direct = item.dependencies ?? [];
    const axioms = item.transitive_axioms ?? [];
    if (!direct.length && !axioms.length && !item.uses_axiom && !item.has_unproved_dep) return null;
    const details = document.createElement('details');
    details.append(label('summary', item.uses_axiom || axioms.length
      ? m('Source references · possible axioms') : m('Source references')));
    details.append(label('p', m('These names match text in the declaration. Only the checker can establish proof dependencies.'), 'muted'));
    const links = document.createElement('div');
    links.className = 'inspect-card-head';
    for (const { name, kind } of direct) {
      const target = names.get(name);
      if (target && target !== item && target.kind === kind) links.append(jump(target));
      else links.append(label('span', m('{name} · no unique location', { name }), 'badge'));
    }
    if (links.childNodes.length) details.append(links);
    if (axioms.length) details.append(label('p', m('Possible axioms along these references · {names}', { names: axioms.join(', ') }), 'muted'));
    if (item.has_unproved_dep) details.append(label('p', m('Some matching declarations have no confirmed proof.'), 'muted'));
    return details;
  }

  function obligation(ob: Item['obligations'][number]) {
    return action(m('{kind} · line {line} · {text}', { kind: ob.kind, line: ob.line, text: ob.text }), () => {
      if (actions.current()) actions.jump(ob.line);
    }, 'quiet-button inspect-obligation');
  }
  // The host recomputes cursor goals and evidence independently of the draft.
  // Keep form controls mounted, including IME, undo, selection and focus.
  function bindCard(card: HTMLElement, initial: Item, tryTactic: (snippet: string) => void) {
    const head = header(initial);
    let verdict = head.querySelector<HTMLElement>('[data-verdict]');
    let refs = references(initial);
    let previous = initial;
    let waiting = false;
    const cursor = document.createElement('div');
    cursor.className = 'inspect-cursor';
    card.append(head);
    if (refs) card.append(refs);
    card.append(cursor);
    function renderGoal(item: Item) {
      cursor.replaceChildren();
      const goal = item.cursor_goal;
      if (!goal) return;
      const text = document.createElement('div');
      text.className = 'inspect-obligation';
      text.textContent = (goal.hypotheses.length ? goal.hypotheses.join(', ') + ' ' : '') + '⊢ ' + goal.goal;
      cursor.append(text);
      if (!goal.suggested_tactics?.length) return;
      const pills = document.createElement('div');
      pills.className = 'tactic-pills';
      for (const sug of goal.suggested_tactics) {
        const pill = action(sug.snippet, () => {
          if (actions.current() && cursor.contains(pill)) tryTactic(sug.snippet);
        }, 'tactic-pill');
        pill.title = sug.rationale + ' (' + Math.round(sug.score * 100) + '%)';
        pills.append(pill);
      }
      cursor.append(pills);
    }
    renderGoal(initial);
    card.classList.toggle('active', initial.active);
    return {
      head,
      matches: (item: Item) => initial.name === item.name && initial.line === item.line
        && initial.kind === item.kind && initial.proof_profile === item.proof_profile,
      invalidate() {
        if (verdict && !waiting) {
          const pending = label('span', m('Checking revision'), 'badge');
          verdict.replaceWith(pending);
          verdict = pending;
        }
        waiting = true;
      },
      update(item: Item) {
        if (verdict && (waiting || item.verification_status !== previous.verification_status
          || item.verification_receipt !== previous.verification_receipt)) {
          const next = judgment(item);
          verdict.replaceWith(next);
          verdict = next;
        }
        if (previous.has_unproved_dep !== item.has_unproved_dep) {
          const next = references(item);
          if (next) {
            next.open = refs?.open ?? false;
            cursor.before(next);
          }
          refs?.remove();
          refs = next;
        }
        card.classList.toggle('active', item.active);
        if (item.cursor_goal || previous.cursor_goal) renderGoal(item);
        previous = item;
        waiting = false;
      },
    };
  }
  return { header, references, obligation, canCheck, bindCard };
}

export type ProofCard = ReturnType<ReturnType<typeof proofInspector>['bindCard']>;
