import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { parseHTML } from 'linkedom';
import { installCommands } from '../src/command-surface.ts';
import { CommandRegistry, type StudioCommand } from '../src/commands.ts';
import { installPanels } from '../src/panels.ts';

function shell(width = 1200) {
  const { document, window } = parseHTML(readFileSync(new URL('../index.html', import.meta.url), 'utf8'));
  const element = (id: string) => document.getElementById(id)!;
  Object.assign(globalThis, {
    document, Node: window.Node, Element: window.Element, Event: window.Event,
    ResizeObserver: class { observe() {} },
  });
  Object.defineProperties(element('workspace'), { clientWidth: { value: width }, clientHeight: { value: 760 } });
  element('app').hidden = false;
  element('app').removeAttribute('inert');
  let focused: HTMLElement | null = null;
  Object.defineProperty(document, 'activeElement', { get: () => focused });
  window.HTMLElement.prototype.focus = function () { focused = this; };
  window.HTMLElement.prototype.scrollIntoView = () => {};
  function press(target: HTMLElement, key: string, extra: Partial<KeyboardEvent> = {}) {
    const event = Object.assign(new window.Event('keydown', { bubbles: true, cancelable: true }),
      { key, ctrlKey: false, shiftKey: false, metaKey: false, altKey: false }, extra);
    target.dispatchEvent(event);
    return event.defaultPrevented;
  }
  return { element, document, press };
}

test('palette navigation skips disabled entries and never opens the palette recursively', async () => {
  const { element, document, press } = shell();
  const runs: string[] = [];
  const commands: StudioCommand[] = ['command-palette', 'offline', 'one', 'two'].map(id => ({
    id, label: () => id, shortcut: '', contexts: ['workspace'], enabled: () => id !== 'offline',
    run: () => runs.push(id),
  }));
  const ui = installCommands(new CommandRegistry(commands), assert.fail, () => {});
  const dialog = element('commands-dialog') as HTMLDialogElement;
  dialog.showModal = () => dialog.setAttribute('open', '');
  dialog.close = () => dialog.removeAttribute('open');
  ui.palette();
  const search = dialog.querySelector('input')!;
  const selected = () => dialog.querySelector('[aria-selected="true"]');
  assert.equal(document.activeElement, search);
  assert.equal(dialog.querySelectorAll('[role="option"]').length, 3);
  assert.equal(selected()?.textContent, 'one');
  press(search, 'ArrowUp');
  assert.equal(selected()?.textContent, 'two');
  assert.equal(search.getAttribute('aria-activedescendant'), selected()?.id);
  press(search, 'ArrowDown');
  assert.equal(selected()?.textContent, 'one');
  search.value = 'offline'; search.dispatchEvent(new Event('input'));
  for (const key of ['ArrowUp', 'ArrowDown', 'Enter']) press(search, key);
  assert.equal(selected(), null);
  assert.equal(search.hasAttribute('aria-activedescendant'), false);
  assert.ok(dialog.hasAttribute('open'));
  assert.equal(press(search, 'Escape', { isComposing: true }), false);
  assert.ok(press(search, 'Escape'));
  assert.equal(dialog.hasAttribute('open'), false);
  ui.palette();
  press(dialog.querySelector('input')!, 'Enter');
  await new Promise(resolve => setImmediate(resolve));
  assert.deepEqual(runs, ['one']);
  assert.equal(dialog.hasAttribute('open'), false);
});

test('only a hidden control hands off focus on panel collapse or expansion', () => {
  const { element, document, press } = shell();
  const panels = installPanels(() => {});
  element('editor-pane').focus();
  panels.toggle('agent');
  assert.equal(document.activeElement?.id, 'editor-pane');
  const divider = element('agent-divider');
  divider.focus();
  assert.equal(press(divider, 'ArrowLeft', { altKey: true }), false);
  assert.equal(press(divider, 'Enter', { isComposing: true }), false);
  press(divider, 'Enter', { repeat: true });
  assert.equal(element('agent-body').hidden, false);
  press(divider, 'Enter');
  assert.equal(document.activeElement?.id, 'agent-restore');
  element('agent-restore').click();
  assert.equal(document.activeElement?.id, 'toggle-agent');
});

test('revealing a result scrolls the selected tab into view without stealing editor focus', () => {
  const { element, document } = shell();
  const panels = installPanels(() => {});
  element('operations-tab').setAttribute('aria-selected', 'false');
  const selected = element('search-tab');
  selected.setAttribute('aria-selected', 'true');
  let scrolled;
  selected.scrollIntoView = options => { scrolled = options; };
  element('editor-pane').focus();
  panels.show('results');
  assert.deepEqual(scrolled, { block: 'nearest', inline: 'nearest' });
  assert.equal(document.activeElement?.id, 'editor-pane');
  panels.revealResultTab(true);
  assert.equal(document.activeElement, selected);
});

test('mobile panel toggles reflect the single visible pane', () => {
  const { element, document } = shell(390);
  const panels = installPanels(() => {});
  const toggle = document.querySelector('[data-toggle-panel="agent"]')!;
  assert.equal(toggle.getAttribute('aria-controls'), 'agent-body');
  assert.equal(toggle.getAttribute('aria-expanded'), 'false');
  panels.toggle('agent');
  assert.equal(toggle.getAttribute('aria-expanded'), 'true');
  assert.equal(document.activeElement, element('agent-pane'));
  panels.toggle('agent');
  assert.equal(toggle.getAttribute('aria-expanded'), 'false');
  assert.equal(document.activeElement, element('editor-pane'));
});
