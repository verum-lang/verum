import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { runInNewContext } from 'node:vm';
import { buildSync } from 'esbuild';
import { NodeFilter, parseHTML } from 'linkedom';

test('Studio registers the production commands before connecting to a workspace', () => {
  // Bundle the entry point under test even when the checked-in distribution is stale.
  const { outputFiles } = buildSync({
    entryPoints: ['src/main.ts'], bundle: true, write: false, target: 'es2022', loader: { '.css': 'empty' },
  });
  for (const platform of ['MacIntel', 'Linux x86_64']) {
    const { document, window } = parseHTML(readFileSync('index.html', 'utf8'));
    // No layout, editor repaint or polling is needed for synchronous registration.
    for (const select of document.querySelectorAll('select')) {
      Object.defineProperty(select, 'value', { value: select.value, writable: true });
      select.add = select.append;
    }
    document.hasFocus = () => false;
    document.getSelection = () => null;
    const browser = {
      document, NodeFilter, URL, URLSearchParams, location: new URL('http://localhost/'),
      navigator: { platform, languages: ['en'], userAgent: 'Node.js' },
      localStorage: { getItem: () => null, setItem() {} },
      Event: window.Event, CustomEvent: window.CustomEvent, MutationObserver: window.MutationObserver,
      Element: window.Element, HTMLElement: window.HTMLElement, Node: window.Node,
      addEventListener: window.addEventListener.bind(window),
      matchMedia: () => ({ matches: false, addEventListener() {} }),
      ResizeObserver: class { observe() {} },
      requestAnimationFrame() {}, cancelAnimationFrame() {}, setTimeout() {}, clearTimeout() {}, setInterval() {},
    };
    Object.defineProperty(document, 'defaultView', { value: browser });
    runInNewContext(outputFiles[0].text, Object.assign(browser, { window: browser, self: browser }));
    assert.ok(document.querySelector('#commands-dialog'));
    assert.equal(document.querySelector('#command-palette')?.getAttribute('aria-keyshortcuts'),
      platform === 'MacIntel' ? 'Meta+Shift+P' : 'Control+Shift+P');
  }
});
