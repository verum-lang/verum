export type SseFrame = {
  id: string | null;
  event: string;
  data: string;
};

export type StudioPushEvent =
  | { kind: 'ready'; seq: number }
  | { kind: 'files_changed'; seq: number; paths: string[] }
  | { kind: 'operation_updated'; seq: number; id: string; status: string }
  | { kind: 'agent_updated'; seq: number; provider: string }
  | { kind: 'debug_updated'; seq: number; status: string }
  | { kind: 'resync'; seq: number };

/** Incrementally parse SSE wire text into complete frames and the trailing remainder. */
export function parseSseChunks(buffer: string): { frames: SseFrame[]; remainder: string } {
  const normalized = buffer.replace(/\r\n/g, '\n');
  const frames: SseFrame[] = [];
  let cursor = 0;
  while (true) {
    const boundary = normalized.indexOf('\n\n', cursor);
    if (boundary === -1) break;
    const block = normalized.slice(cursor, boundary);
    cursor = boundary + 2;
    let id: string | null = null;
    let event = 'message';
    const dataLines: string[] = [];
    for (const line of block.split('\n')) {
      if (!line || line.startsWith(':')) continue;
      const colon = line.indexOf(':');
      const field = colon === -1 ? line : line.slice(0, colon);
      const raw = colon === -1 ? '' : line.slice(colon + 1);
      const value = raw.startsWith(' ') ? raw.slice(1) : raw;
      if (field === 'id') id = value;
      else if (field === 'event') event = value;
      else if (field === 'data') dataLines.push(value);
    }
    if (dataLines.length > 0) {
      frames.push({ id, event, data: dataLines.join('\n') });
    }
  }
  return { frames, remainder: normalized.slice(cursor) };
}

export function decodePushEvent(frame: SseFrame): StudioPushEvent | null {
  let parsed: Record<string, unknown>;
  try {
    const raw = JSON.parse(frame.data);
    if (!raw || typeof raw !== 'object' || Array.isArray(raw)) return null;
    parsed = raw as Record<string, unknown>;
  } catch {
    return null;
  }
  const seq = typeof parsed.seq === 'number' ? parsed.seq : 0;
  const kind = typeof parsed.kind === 'string' ? parsed.kind : frame.event;
  if (kind === 'ready') return { kind: 'ready', seq };
  if (kind === 'resync') return { kind: 'resync', seq };
  if (kind === 'files_changed' && Array.isArray(parsed.paths)) {
    const paths = parsed.paths.filter((p): p is string => typeof p === 'string');
    return { kind: 'files_changed', seq, paths };
  }
  if (kind === 'operation_updated' && typeof parsed.id === 'string' && typeof parsed.status === 'string') {
    return { kind: 'operation_updated', seq, id: parsed.id, status: parsed.status };
  }
  if (kind === 'agent_updated' && typeof parsed.provider === 'string') {
    return { kind: 'agent_updated', seq, provider: parsed.provider };
  }
  if (kind === 'debug_updated' && typeof parsed.status === 'string') {
    return { kind: 'debug_updated', seq, status: parsed.status };
  }
  return null;
}

export type EventStreamCallbacks = {
  openStream: (signal: AbortSignal) => Promise<Response>;
  onEvent: (event: StudioPushEvent) => void;
  onStatus?: (live: boolean) => void;
  onUnauthorized?: () => void;
};

/**
 * Authenticated SSE stream consumer using fetch() + ReadableStream with
 * exponential backoff reconnect (500ms -> 5s). Never puts tokens in URLs.
 */
export class StudioEventStream {
  private running = false;
  private controller: AbortController | null = null;
  private retryTimer: number | null = null;
  private backoffMs = 500;
  private readonly callbacks: EventStreamCallbacks;

  constructor(callbacks: EventStreamCallbacks) {
    this.callbacks = callbacks;
  }

  get active(): boolean {
    return this.running;
  }

  start() {
    if (this.running) return;
    this.running = true;
    this.backoffMs = 500;
    void this.connect();
  }

  stop() {
    this.running = false;
    if (this.retryTimer !== null) {
      globalThis.clearTimeout(this.retryTimer);
      this.retryTimer = null;
    }
    this.controller?.abort();
    this.controller = null;
    this.callbacks.onStatus?.(false);
  }

  private scheduleReconnect() {
    if (!this.running) return;
    this.callbacks.onStatus?.(false);
    const delay = this.backoffMs;
    this.backoffMs = Math.min(this.backoffMs * 2, 5000);
    this.retryTimer = globalThis.setTimeout(() => {
      this.retryTimer = null;
      if (this.running) void this.connect();
    }, delay) as unknown as number;
  }

  private async connect() {
    if (!this.running) return;
    const controller = new AbortController();
    this.controller = controller;
    try {
      const response = await this.callbacks.openStream(controller.signal);
      if (response.status === 401 || response.status === 403) {
        this.stop();
        this.callbacks.onUnauthorized?.();
        return;
      }
      if (!response.ok || !response.body) {
        this.scheduleReconnect();
        return;
      }
      this.backoffMs = 500;
      this.callbacks.onStatus?.(true);
      const reader = response.body.getReader();
      const decoder = new TextDecoder();
      let buffer = '';
      while (this.running) {
        const { done, value } = await reader.read();
        if (done) break;
        buffer += decoder.decode(value, { stream: true });
        const { frames, remainder } = parseSseChunks(buffer);
        buffer = remainder;
        for (const frame of frames) {
          const decoded = decodePushEvent(frame);
          if (decoded) this.callbacks.onEvent(decoded);
        }
      }
    } catch (error) {
      if (controller.signal.aborted || !this.running) return;
      void error;
    } finally {
      if (this.controller === controller) this.controller = null;
    }
    if (this.running) this.scheduleReconnect();
  }
}
