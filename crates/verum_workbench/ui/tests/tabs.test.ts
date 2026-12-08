import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import { TabManager } from '../src/tabs.ts';

describe('TabManager', () => {
  it('preserves snapshots and dirty flags across tab switches', () => {
    const tabs = new TabManager<string>(4);
    tabs.open('a.vr', 'fn a() {}', 'h1', false);
    tabs.stashActive('state-a-v1', true);

    tabs.open('b.vr', 'fn b() {}', 'h2', false);
    assert.equal(tabs.active, 'b.vr');
    assert.equal(tabs.get('a.vr')?.snapshot, 'state-a-v1');
    assert.equal(tabs.get('a.vr')?.dirty, true);

    tabs.stashActive('state-b-v1', false);
    const back = tabs.open('a.vr', 'fn a() {}', 'h1', true);
    assert.equal(back.snapshot, 'state-a-v1');
    assert.equal(tabs.list().map(t => t.path).join(','), 'a.vr,b.vr');
  });

  it('evicts the least-recently-used clean tab when at capacity while protecting dirty tabs', () => {
    const tabs = new TabManager<string>(2);
    tabs.open('dirty.vr', 'x', 'h1', true);
    tabs.stashActive('snap-dirty', true);
    tabs.open('clean.vr', 'y', 'h2', false);
    tabs.stashActive('snap-clean', false);
    tabs.open('new.vr', 'z', 'h3', false);

    assert.equal(tabs.has('dirty.vr'), true);
    assert.equal(tabs.has('clean.vr'), false);
    assert.equal(tabs.has('new.vr'), true);
  });

  it('cycles and closes tabs predictably', () => {
    const tabs = new TabManager<string>(4);
    tabs.open('1.vr', '1', 'h1');
    tabs.open('2.vr', '2', 'h2');
    tabs.open('3.vr', '3', 'h3');
    assert.equal(tabs.cycle(1), '1.vr');
    assert.equal(tabs.cycle(-1), '2.vr');
    assert.equal(tabs.close('3.vr'), '2.vr');
    assert.equal(tabs.close('2.vr'), '1.vr');
    assert.equal(tabs.close('1.vr'), null);
  });
});
