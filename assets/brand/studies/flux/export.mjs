// node export.mjs /path/to/output    Requires rsvg-convert from librsvg.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = realpathSync(dirname(fileURLToPath(import.meta.url)));
if (process.argv.length !== 3 || !process.argv[2]) {
  throw new Error('Usage: node export.mjs /path/to/output');
}
const out = resolve(process.argv[2]);
function requireOutsideSource(path) {
  if (path === root || path.startsWith(root + sep)) throw new Error('Choose an output directory outside the artwork folder.');
}
requireOutsideSource(out);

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

const svg = (name, size) => render(join(root, name + '.svg'), size);
const files = {
  'logo-2048.png': svg('logo', 2048),
  'logo-1024.png': svg('logo', 1024),
  'logo-512.png': svg('logo', 512),
  'verum.png': svg('compact', 256),
  'website-64.png': svg('compact', 64),
  'favicon-16.png': svg('micro', 16),
  'favicon-32.png': svg('micro', 32),
  'file-light.png': svg('file-light', 16),
  'file-dark.png': svg('file-dark', 16),
};

files['favicon.ico'] = favicon([files['favicon-16.png'], files['favicon-32.png'],
  svg('compact', 48), files['verum.png']]);
for (const name of ['logo.svg', 'mono.svg', 'compact.svg', 'micro.svg', 'file-light.svg', 'file-dark.svg']) {
  files[name] = readFileSync(join(root, name));
}

mkdirSync(out, { recursive: true });
requireOutsideSource(realpathSync(out));
for (const [name, data] of Object.entries(files)) writeFileSync(join(out, name), data);
console.log(`Exported ${Object.keys(files).length} files to ${out}`);
