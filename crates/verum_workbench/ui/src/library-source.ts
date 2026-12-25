/**
 * A virtual document keeps its entire versioned URI as its tab and history key.
 * Only the decoded path is for display. Check raw segments before URL parsing:
 * URL would silently normalize both literal and percent-encoded dot segments.
 */
export function libraryPath(uri: string): string | null {
  const match = /^verum-stdlib:\/\/[0-9a-f]{64}\/(core\/[^?#\\\s]+\.vr)$/.exec(uri);
  if (!match || match[0] !== uri) return null;
  try {
    const parts = match[1].split('/').map(decodeURIComponent);
    if (parts.some(part => !part || part === '.' || part === '..' || /[\/\\?#\u0000-\u001f\u007f]/.test(part))) return null;
    return parts.join('/');
  } catch { return null; }
}

export const isLibrarySource = (uri: string) => libraryPath(uri) !== null;
