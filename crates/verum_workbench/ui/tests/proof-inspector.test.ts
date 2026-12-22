import test from 'node:test';
import assert from 'node:assert/strict';
import { parseHTML, NodeFilter } from 'linkedom';
import { proofInspector, proofReceiptsChanged } from '../src/proof-inspector.ts';
import { setLocale } from '../src/i18n.ts';
import type { ProofItemView } from '../src/debug-view.ts';
import { mergeReceipts, type Receipt } from '../src/model.ts';

const { document, Node, Element, CustomEvent } = parseHTML('<html><body></body></html>');
Object.assign(globalThis, { document, Node, Element, CustomEvent, NodeFilter });

function declaration(fields: Partial<ProofItemView> = {}): ProofItemView {
  return { name: 'claim', kind: 'theorem', line: 12, end_line: 17, active: true,
    verify_mode: 'default', proof_mode: 'term', obligations: [], findings: [], honesty_status: 'sound',
    proof_profile: 'verum-source-pi-id/1', ...fields };
}

function view(items: ProofItemView[], mode: 'script' | 'source' = 'source') {
  const clicked: (number | string)[] = [];
  let current = true;
  const inspector = proofInspector(items, mode, { current: () => current,
    jump: line => clicked.push(line), receipt: id => clicked.push(id) });
  return { ...inspector, clicked, retire() { current = false; } };
}

test('a clean source check, axiom, unbound verdict or script never earns a verified badge', () => {
  for (const [item, expected, mode] of [
    [declaration(), 'Unchecked', 'source'],
    [declaration({ kind: 'axiom', proof_profile: null }), 'Assumption', 'source'],
    [declaration({ verification_status: 'verified' }), 'Unchecked', 'source'],
    [declaration({ verification_status: 'verified', verification_receipt: 'old' }), 'Source only', 'script'],
  ] as const) {
    const row = view([item], mode).header(item);
    assert.ok(row.textContent!.includes(expected));
    assert.doesNotMatch(row.textContent!, /PASS|Verified/);
    assert.equal(row.querySelectorAll('button').length, 1, 'only the declaration location is interactive');
  }
});

test('a bound judgment opens its own receipt and remains separate from source warnings', () => {
  for (const [status, verdict] of [
    ['verified', 'Verified'], ['rejected', 'Rejected'], ['vacuous', 'No admissible inputs'], ['saved', 'Saved result'], ['inconclusive', 'Inconclusive'], ['running', 'running'],
  ] as const) {
    const item = declaration({ verification_status: status, verification_receipt: 'proof-40', honesty_status: 'warn' });
    const panel = view([item]);
    const row = panel.header(item);
    assert.match(row.textContent!, /Source warning/);
    const receipt = row.querySelector('button[aria-label]')!;
    assert.equal(receipt.textContent, verdict);
    assert.match(receipt.getAttribute('aria-label')!, /Logical theorem.*Open operation receipt/);
    receipt.click();
    panel.retire();
    receipt.click();
    assert.deepEqual(panel.clicked, ['proof-40']);
  }
});

test('source hints distinguish possible axioms, skip ambiguous matches, and bind jumps to the displayed revision', () => {
  const item = declaration({ dependencies: [
    { name: 'base', kind: 'axiom' }, { name: 'same', kind: 'theorem' }, { name: 'missing', kind: 'lemma' },
    { name: 'wrongKind', kind: 'axiom' },
  ], transitive_axioms: ['base', '<b>raw</b>'], uses_axiom: true, has_unproved_dep: true });
  const panel = view([item, declaration({ name: 'base', kind: 'axiom', line: 3 }),
    declaration({ name: 'same' }), declaration({ name: 'other.same' }), declaration({ name: 'wrongKind' })]);
  const hints = panel.references(item)!;
  assert.match(hints.textContent!, /possible axioms/);
  assert.match(hints.textContent!, /<b>raw<\/b>/);
  assert.equal(hints.querySelector('b'), null);
  assert.equal(hints.querySelectorAll('button').length, 1);
  const jump = hints.querySelector('button')!;
  const goal = panel.obligation({ kind: 'goal', line: 15, text: 'x = x' });
  jump.click();
  goal.click();
  panel.retire();
  goal.click();
  jump.click();
  assert.deepEqual(panel.clicked, [3, 15]);
});

test('changing the language re-labels proof actions without translating source names', () => {
  const item = declaration({ name: 'Verified', verification_status: 'verified', verification_receipt: 'check',
    proof_profile: 'verum-source-finite/1' });
  const row = view([item]).header(item);
  document.body.append(row);
  try {
    setLocale('ru');
    assert.match(row.textContent!, /Verified · строка 12/);
    assert.match(row.querySelector('button[aria-label]')!.getAttribute('aria-label')!, /Доказано.*Открыть отчёт/);
  } finally {
    setLocale('en');
    row.remove();
  }
});

test('version changes and history eviction retire old evidence while older host replies do not', () => {
  const receipt: Receipt = { id: 'check', kind: 'proof', path: 'a.vr', source_hash: 'current',
    proof_profile: 'verum-source-pi-id/1', declaration: 'claim', source_mode: 'source', status: 'succeeded',
    version: 4, stdout: '', stderr: '', elapsed_ms: 3, exit_code: 0 };
  const changed = (update: Partial<Receipt>) => proofReceiptsChanged([receipt],
    mergeReceipts([receipt], [{ ...receipt, ...update }]), receipt.path);
  assert.equal(changed({ version: 3, status: 'running' }), false);
  assert.equal(changed({ version: 4 }), false);
  assert.equal(changed({ version: 5 }), true);
  assert.equal(changed({ proof_profile: 'verum-source-finite/1' }), true);
  assert.equal(changed({ source_mode: 'script' }), true);
  assert.equal(changed({ status: 'inconclusive' }), true);
  assert.equal(changed({ id: 'other', path: 'b.vr' }), false);
  assert.equal(proofReceiptsChanged([receipt], [], receipt.path), true);
});

test('same-document evidence and cursor updates leave an ongoing tactic edit mounted', () => {
  const original = declaration({ verification_status: 'verified', verification_receipt: 'r1',
    cursor_goal: { goal: 'A', hypotheses: ['x : A'] }, has_unproved_dep: true });
  const panel = view([original]);
  const card = document.createElement('div');
  const binding = panel.bindCard(card, original, () => assert.fail('no tactic was requested'));
  const field = document.createElement('input');
  card.append(field);
  field.value = 'exact x';
  const oldReceipt = card.querySelector('button.succeeded')!;
  const refs = card.querySelector('details')!;
  refs.open = true;
  binding.invalidate();
  binding.invalidate();
  oldReceipt.click();
  assert.deepEqual(panel.clicked, []);
  assert.doesNotMatch(card.textContent!, /Verified/);
  const next = { ...original, active: false, verification_receipt: 'r2',
    verification_status: 'rejected' as const, cursor_goal: null };
  assert.ok(binding.matches(next));
  assert.equal(binding.matches({ ...next, name: 'other' }), false);
  assert.equal(binding.matches({ ...next, line: 72 }), false);
  assert.equal(binding.matches({ ...next, proof_profile: 'verum-source-finite/1' }), false);
  binding.update(next);
  assert.equal(card.querySelector('input'), field);
  assert.equal(field.value, 'exact x');
  assert.equal(card.querySelector('details')?.open, true);
  assert.equal(card.classList.contains('active'), false);
  assert.doesNotMatch(card.textContent!, /⊢|Verified/);
  card.querySelector('button.failed')!.click();
  assert.deepEqual(panel.clicked, ['r2']);
});
