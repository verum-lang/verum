import test from 'node:test';
import assert from 'node:assert/strict';
import { parseHTML } from 'linkedom';
import { awaitingReviewCount, ReviewNavigator, type AgentReview } from '../src/agent-reviews.ts';

function fixture() {
  const { document } = parseHTML('<html><body></body></html>');
  const conversations = Array.from({ length: 3 }, () => {
    const log = document.createElement('div');
    document.body.append(log);
    return { log, reviews: new Map<string, AgentReview>() };
  });
  let focused: Element | null = null;
  Object.defineProperty(document, 'activeElement', { get: () => focused });
  let selected = conversations[0];
  function reveal(owner: typeof selected) {
    for (const c of conversations) c.log.hidden = c !== owner;
    selected = owner;
  }
  reveal(selected);
  const visited: HTMLElement[] = [];
  function add(index: number, id: string) {
    const { log, reviews } = conversations[index];
    const card = document.createElement('section');
    const approve = document.createElement('button');
    approve.onclick = () => assert.fail('navigation dispatched a decision');
    card.append(approve);
    card.focus = options => {
      assert.equal(options?.preventScroll, true);
      focused = card;
    };
    card.scrollIntoView = () => visited.push(card);
    log.append(card);
    const review: AgentReview = { card, responding: false, expire: () => { reviews.delete(id); } };
    reviews.set(id, review);
    return review;
  }
  const nav = new ReviewNavigator();
  const go = () => nav.visit(conversations, selected, reveal);
  return { conversations, reveal, add, visited, nav, go, focus: (element: Element | null) => { focused = element; } };
}

test('next review visits the selected thread first, wraps across duplicate IDs and only focuses cards', () => {
  const { conversations, reveal, add, visited, go, focus } = fixture();
  const first = add(0, 'shared');
  const second = add(1, 'shared');
  const third = add(1, 'another');
  reveal(conversations[1]);
  for (const review of [second, third, first, second]) {
    focus(null); // The user activates the button outside the transcript.
    assert.equal(go(), true);
    assert.equal(visited.at(-1), review.card);
    assert.equal(review.card.getAttribute('tabindex'), '-1');
    assert.equal(review.card.closest('[hidden]'), null);
  }
  focus(third.card.querySelector('button'));
  assert.equal(go(), true);
  assert.equal(visited.at(-1), first.card);
});

test('in-flight requests leave the decision queue, failed submissions return, expired cards are never revisited', () => {
  const { conversations, add, visited, go } = fixture();
  const thread = conversations[0];
  for (let i = 0; i < 500; i++) add(0, String(i)).expire();
  const live = add(0, 'again');
  assert.equal(awaitingReviewCount(thread), 1);
  live.responding = true;
  assert.equal(awaitingReviewCount(thread), 0);
  assert.equal(go(), false);
  live.responding = false;
  assert.equal(go(), true);
  live.expire();
  const recovered = add(0, 'again');
  assert.equal(go(), true);
  recovered.expire();
  assert.equal(go(), false);
  assert.deepEqual(visited, [live.card, recovered.card]);
});

test('a pane change cannot redirect focus to an obsolete, detached or hidden review', () => {
  const { conversations, nav, add, reveal, visited, go } = fixture();
  const old = add(1, 'same');
  assert.equal(nav.visit(conversations, conversations[0], () => {}), false);
  assert.equal(nav.visit(conversations, conversations[0], owner => {
    reveal(owner);
    old.expire();
    add(1, 'same');
  }), false);
  conversations[1].log.remove();
  assert.equal(go(), false);
  assert.deepEqual(visited, []);
});
