import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { parseHTML } from 'linkedom';

test('the offline Studio shell embeds the tab and UI artwork at their intended sizes', () => {
  const html = readFileSync(new URL('../dist/index.html', import.meta.url), 'utf8');
  const { document } = parseHTML(html);
  for (const [selector, attribute, size] of [
    ['link[rel="icon"][sizes="32x32"]', 'href', 32],
    ['.brand-mark', 'src', 128],
    ['.session-mark', 'src', 128],
  ] as const) {
    const uri = document.querySelector(selector)?.getAttribute(attribute);
    const png = new URL(`../../../../assets/brand/exports/verum-emblem-${size}.png`, import.meta.url);
    assert.ok(uri === `data:image/png;base64,${readFileSync(png, 'base64')}`, `Stale or missing ${selector}`);
  }
});
