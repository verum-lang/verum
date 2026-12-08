import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import { decodePushEvent, parseSseChunks } from '../src/events.ts';

describe('SSE frame parser and push event decoder', () => {
  it('parses multiple complete frames and retains partial trailing data', () => {
    const input = [
      ': keep-alive\n\n',
      'event: ready\ndata: {"seq":0}\n\n',
      'id: 1\nevent: files_changed\ndata: {"seq":1,"kind":"files_changed","paths":["src/main.vr"]}\n\n',
      'id: 2\nevent: operation_updated\ndata: {"seq":2',
    ].join('');

    const { frames, remainder } = parseSseChunks(input);
    assert.equal(frames.length, 2);
    assert.equal(frames[0].event, 'ready');
    assert.equal(frames[1].id, '1');
    assert.equal(frames[1].event, 'files_changed');
    assert.equal(remainder, 'id: 2\nevent: operation_updated\ndata: {"seq":2');

    const ready = decodePushEvent(frames[0]);
    assert.deepEqual(ready, { kind: 'ready', seq: 0 });
    const files = decodePushEvent(frames[1]);
    assert.deepEqual(files, { kind: 'files_changed', seq: 1, paths: ['src/main.vr'] });
  });

  it('handles CRLF line endings and multiline data fields', () => {
    const raw = 'id: 7\r\nevent: operation_updated\r\ndata: {"seq":7,\r\ndata: "kind":"operation_updated","id":"op-1","status":"succeeded"}\r\n\r\n';
    const { frames, remainder } = parseSseChunks(raw);
    assert.equal(remainder, '');
    assert.equal(frames.length, 1);
    assert.deepEqual(decodePushEvent(frames[0]), {
      kind: 'operation_updated',
      seq: 7,
      id: 'op-1',
      status: 'succeeded',
    });
  });

  it('ignores malformed payloads safely', () => {
    assert.equal(decodePushEvent({ id: null, event: 'files_changed', data: '{not-json' }), null);
    assert.equal(decodePushEvent({ id: null, event: 'unknown_kind', data: '{"seq":1}' }), null);
  });
});
