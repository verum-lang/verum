// Rebuild the approved artwork. Requires Node.js, librsvg and cwebp.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../../assets/brand/', import.meta.url));
const out = join(root, 'exports');
mkdirSync(out, { recursive: true });

function render(source, size) {
  const png = execFileSync('rsvg-convert', ['-w', String(size), '-h', String(size), source],
    { maxBuffer: 8 * 1024 * 1024 });
  assert.equal(png.subarray(0, 16).toString('hex'), '89504e470d0a1a0a0000000d49484452', source);
  assert.equal(png.readUInt32BE(16), size, source);
  assert.equal(png.readUInt32BE(20), size, source);
  assert.equal(png[24], 8, `Expected 8-bit channels in ${source}`);
  assert.equal(png[25], 6, `Expected RGBA with transparency in ${source}`);
  return png;
}

function favicon(images) {
  const sizes = [16, 32, 48, 256];
  const header = Buffer.alloc(6 + 16 * sizes.length);
  header.writeUInt16LE(1, 2);
  header.writeUInt16LE(sizes.length, 4);
  let offset = header.length;
  for (const [i, size] of sizes.entries()) {
    const pos = 6 + i * 16;
    header[pos] = header[pos + 1] = size === 256 ? 0 : size;
    header.writeUInt16LE(1, pos + 4);
    header.writeUInt16LE(32, pos + 6);
    header.writeUInt32LE(images[i].length, pos + 8);
    header.writeUInt32LE(offset, pos + 12);
    offset += images[i].length;
  }
  const ico = Buffer.concat([header, ...images]);
  assert.equal(ico.subarray(0, 6).toString('hex'), '000001000400');
  let next = header.length;
  for (const [i, size] of sizes.entries()) {
    const pos = 6 + i * 16;
    assert.equal(ico[pos] || 256, size);
    assert.equal(ico[pos + 1] || 256, size);
    assert.equal(ico.readUInt32LE(pos + 4), 0x00200001);
    assert.equal(ico.readUInt32LE(pos + 12), next);
    const end = next + ico.readUInt32LE(pos + 8);
    assert(ico.subarray(next, end).equals(images[i]));
    assert.equal(ico.readUInt32BE(next + 16), size);
    next = end;
  }
  assert.equal(next, ico.length);
  return ico;
}

const source = kind => join(root, `verum-${kind}.svg`);
const sizes = [16, 24, 32, 48, 64, 128, 180, 192, 256, 512, 1024, 2048];
const images = new Map();
for (const size of sizes) {
  const kind = size <= 32 ? 'micro' : size <= 128 ? 'compact' : 'emblem';
  const image = render(source(kind), size);
  images.set(size, image);
  const base = join(out, `verum-emblem-${size}`);
  writeFileSync(base + '.png', image);
  if (size === 512 || size === 1024) {
    execFileSync('cwebp', ['-quiet', '-lossless', base + '.png', '-o', base + '.webp']);
  }
}

// Even the high-density favicon should preserve the simple silhouette.
writeFileSync(join(out, 'favicon.ico'), favicon([
  images.get(16), images.get(32), images.get(48), render(source('compact'), 256),
]));
execFileSync('rsvg-convert', ['-f', 'pdf', source('emblem'), '-o', join(out, 'verum-emblem.pdf')],
  { env: { ...process.env, SOURCE_DATE_EPOCH: '0' } });
execFileSync('rsvg-convert', [source('social'), '-o', join(out, 'social-card.png')]);
console.log('Exported Verum PNG, WebP, ICO and PDF assets.');
