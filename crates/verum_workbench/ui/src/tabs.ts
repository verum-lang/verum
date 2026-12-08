export type TabEntry<S> = {
  path: string;
  savedSource: string | null;
  savedHash: string | null;
  dirty: boolean;
  snapshot: S | null;
  lastUsed: number;
};

/**
 * Multi-tab document buffer manager preserving per-file editor snapshots
 * (CodeMirror EditorState, undo history, selection, and scroll offset).
 */
export class TabManager<S> {
  private readonly maxTabs: number;
  private readonly order: string[] = [];
  private readonly entries = new Map<string, TabEntry<S>>();
  private activePath: string | null = null;
  private tick = 0;

  constructor(maxTabs = 24) {
    this.maxTabs = Math.max(2, maxTabs);
  }

  get active(): string | null {
    return this.activePath;
  }

  list(): readonly TabEntry<S>[] {
    return this.order.map(path => this.entries.get(path)!);
  }

  has(path: string): boolean {
    return this.entries.has(path);
  }

  get(path: string): TabEntry<S> | undefined {
    return this.entries.get(path);
  }

  /** Save snapshot for the currently active tab before switching away. */
  stashActive(snapshot: S, dirty: boolean) {
    if (!this.activePath) return;
    const entry = this.entries.get(this.activePath);
    if (!entry) return;
    entry.snapshot = snapshot;
    entry.dirty = dirty;
    entry.lastUsed = ++this.tick;
  }

  /** Open or activate a tab; evicts the least-recently-used clean tab when at capacity. */
  open(path: string, savedSource: string | null, savedHash: string | null, dirty = false): TabEntry<S> {
    const existing = this.entries.get(path);
    if (existing) {
      existing.lastUsed = ++this.tick;
      this.activePath = path;
      return existing;
    }
    this.evictIfFull(path);
    const entry: TabEntry<S> = {
      path,
      savedSource,
      savedHash,
      dirty,
      snapshot: null,
      lastUsed: ++this.tick,
    };
    this.entries.set(path, entry);
    this.order.push(path);
    this.activePath = path;
    return entry;
  }

  markSaved(path: string, savedSource: string, savedHash: string) {
    const entry = this.entries.get(path);
    if (!entry) return;
    entry.savedSource = savedSource;
    entry.savedHash = savedHash;
    entry.dirty = false;
  }

  setDirty(path: string, dirty: boolean) {
    const entry = this.entries.get(path);
    if (entry) entry.dirty = dirty;
  }

  rename(from: string, to: string) {
    const entry = this.entries.get(from);
    if (!entry) return;
    this.entries.delete(from);
    entry.path = to;
    this.entries.set(to, entry);
    const idx = this.order.indexOf(from);
    if (idx !== -1) this.order[idx] = to;
    if (this.activePath === from) this.activePath = to;
  }

  /** Close a tab and return the next path to activate (if any). */
  close(path: string): string | null {
    const idx = this.order.indexOf(path);
    if (idx === -1) return this.activePath;
    this.order.splice(idx, 1);
    this.entries.delete(path);
    if (this.activePath === path) {
      if (this.order.length === 0) {
        this.activePath = null;
      } else {
        const nextIdx = Math.min(idx, this.order.length - 1);
        this.activePath = this.order[nextIdx];
      }
    }
    return this.activePath;
  }

  cycle(delta: -1 | 1): string | null {
    if (this.order.length < 2 || !this.activePath) return null;
    const idx = this.order.indexOf(this.activePath);
    if (idx === -1) return null;
    const next = (idx + delta + this.order.length) % this.order.length;
    return this.order[next];
  }

  private evictIfFull(protectedPath: string) {
    while (this.order.length >= this.maxTabs) {
      let victim: TabEntry<S> | null = null;
      for (const path of this.order) {
        if (path === protectedPath) continue;
        const candidate = this.entries.get(path)!;
        if (candidate.dirty) continue;
        if (!victim || candidate.lastUsed < victim.lastUsed) victim = candidate;
      }
      if (!victim) break;
      const idx = this.order.indexOf(victim.path);
      if (idx !== -1) this.order.splice(idx, 1);
      this.entries.delete(victim.path);
    }
  }
}
