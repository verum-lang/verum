/** The host may reuse a review ID on another connection or after recovery.
 * The pending entry, not its string ID, owns the decision and the live card. */
export type AgentReview = {
  card: HTMLElement;
  expire(): void;
  responding: boolean;
};

type ReviewOwner = { reviews: Map<string, AgentReview> };

export function awaitingReviewCount(owner: ReviewOwner): number {
  let count = 0;
  for (const review of owner.reviews.values()) if (!review.responding) count++;
  return count;
}

/** Visit only outstanding decisions, irrespective of transcript length. Keep
 * the navigation cursor weak so retiring a provider releases its entire log. */
export class ReviewNavigator {
  private previous?: WeakRef<AgentReview>;

  visit<T extends ReviewOwner>(owners: Iterable<T>, selected: T, reveal: (owner: T) => void): boolean {
    const targets: { owner: T; id: string; review: AgentReview }[] = [];
    const previous = this.previous?.deref();
    let firstHere = -1, lastHere = -1, focused = -1;
    for (const owner of owners) {
      for (const [id, review] of owner.reviews) {
        if (review.responding || !review.card.isConnected) continue;
        if (owner === selected) {
          if (firstHere < 0) firstHere = targets.length;
          if (review === previous) lastHere = targets.length;
          if (review.card.contains(review.card.ownerDocument.activeElement)) focused = targets.length;
        }
        targets.push({ owner, id, review });
      }
    }
    if (!targets.length) return false;
    const after = focused >= 0 ? focused : lastHere;
    const index = after >= 0 ? (after + 1) % targets.length : Math.max(0, firstHere);
    const { owner, id, review } = targets[index];
    reveal(owner);
    // The pane switch can synchronously retire a conversation. Focus the
    // request itself so Enter cannot implicitly answer it.
    const card = review.card;
    if (owner.reviews.get(id) !== review || !card.isConnected || review.responding || card.closest('[hidden]')) return false;
    this.previous = new WeakRef(review);
    card.tabIndex = -1;
    card.focus({ preventScroll: true });
    card.scrollIntoView({ block: 'start', inline: 'nearest' });
    return true;
  }
}
