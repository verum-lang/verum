import test from 'node:test';
import assert from 'node:assert/strict';
import { VERUM_KEYWORDS } from '../src/editor.ts';

test('Verum editor keyword set uses canonical Verum grammar and excludes Rust-isms', () => {
  // Canonical Verum keywords from grammar/verum.ebnf
  for (const kw of [
    'let', 'fn', 'is', 'type', 'implement', 'protocol', 'context', 'mount',
    'module', 'cog', 'public', 'internal', 'protected', 'private',
    'async', 'await', 'spawn', 'select', 'nursery', 'defer', 'errdefer',
    'using', 'provide', 'inject', 'layer', 'ffi', 'affine', 'linear',
    'checked', 'pure', 'unsafe', 'meta', 'quote', 'stage', 'lift',
    'theorem', 'lemma', 'axiom', 'corollary', 'proof', 'forall', 'exists',
    'implies', 'invariant', 'requires', 'ensures', 'decreases',
  ]) {
    assert.ok(VERUM_KEYWORDS.has(kw), `expected canonical Verum keyword '${kw}'`);
  }

  // Rust-isms that must never appear in Verum Studio keyword highlighting
  for (const rustism of [
    'pub', 'struct', 'enum', 'impl', 'trait', 'use', 'crate', 'box', 'dyn',
    'macro_rules', 'println', 'Vec', 'String', 'Box',
  ]) {
    assert.ok(!VERUM_KEYWORDS.has(rustism), `Rust-ism '${rustism}' must not be in VERUM_KEYWORDS`);
  }
});
