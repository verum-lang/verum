import assert from 'node:assert/strict';
import test from 'node:test';
import { parseHTML } from 'linkedom';
import { dialogPresenter } from '../src/dialog.ts';

function fixture() {
  const { document, window } = parseHTML('<dialog></dialog>');
  const modal = document.querySelector('dialog')!;
  modal.showModal = () => { modal.open = true; };
  let connected = true;
  const present = dialogPresenter(modal, () => connected);
  return {
    modal,
    show: (text: string) => present(() => { modal.textContent = text; }),
    // Keep the browser's two close steps separate, without relying on frame timing.
    submit(value: string) { modal.returnValue = value; modal.open = false; },
    deliver() { modal.dispatchEvent(new window.Event('close')); },
    lock() { connected = false; },
  };
}

test('a late cancellation cannot consume the next edit preview', async () => {
  const f = fixture();
  const first = f.show('one');
  f.submit('cancel');
  const second = f.show('two');
  assert.equal(f.modal.open, false);
  assert.equal(f.modal.textContent, 'one');
  f.deliver();
  assert.equal(await first, 'cancel');
  assert.equal(f.modal.textContent, 'two');
  assert.equal(f.modal.open, true);
  f.submit('apply');
  f.deliver();
  assert.equal(await second, 'apply');
});

test('a queued prompt cannot overwrite an accepted choice or another open prompt', async () => {
  const f = fixture();
  const first = f.show('one');
  assert.equal(await f.show('blocked'), 'cancel');
  f.submit('apply');
  const second = f.show('two');
  const extra = f.show('three');
  assert.equal(f.modal.returnValue, 'apply');
  f.deliver();
  assert.equal(await first, 'apply');
  assert.equal(await extra, 'cancel');
  assert.equal(f.modal.textContent, 'two');
  assert.equal(f.modal.returnValue, 'cancel');
  f.submit('cancel');
  f.deliver();
  assert.equal(await second, 'cancel');
});

test('a retired session cannot reopen the dialog while a close event is pending', async () => {
  const f = fixture();
  const first = f.show('one');
  f.submit('session-locked');
  const second = f.show('two');
  f.lock();
  f.deliver();
  assert.equal(await first, 'session-locked');
  assert.equal(await second, 'cancel');
  assert.equal(f.modal.open, false);
  assert.equal(f.modal.textContent, 'one');
});
