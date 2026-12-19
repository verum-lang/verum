import { build } from 'esbuild';
import { readFile, writeFile, mkdir, readdir } from 'node:fs/promises';
import { dirname, join, resolve } from 'node:path';

await mkdir('dist', { recursive: true });
const result = await build({
  entryPoints: ['src/main.ts'], bundle: true, minify: true,
  target: ['es2022'], outfile: 'dist/app.js', metafile: true,
  legalComments: 'eof', charset: 'utf8',
  external: ['/fonts/*'],
});
async function emblemUri(size) {
  const asset = new URL(`../../../assets/brand/exports/verum-emblem-${size}.png`, import.meta.url);
  return `data:image/png;base64,${await readFile(asset, 'base64')}`;
}
const [template, brandUri, faviconUri] = await Promise.all([
  readFile('index.html', 'utf8'), emblemUri(128), emblemUri(32),
]);
await writeFile('dist/index.html', template
  .replaceAll('__VERUM_BRAND_URI__', brandUri)
  .replaceAll('__VERUM_FAVICON_URI__', faviconUri));
// Ship the licenses of every dependency actually included in the offline bundle.
const packages = new Map();
for (const input of Object.keys(result.metafile.inputs)) {
  if (!input.includes('node_modules/')) continue;
  let directory = dirname(resolve(input));
  while (directory !== dirname(directory)) {
    try {
      const pkg = JSON.parse(await readFile(join(directory, 'package.json'), 'utf8'));
      if (pkg.name && pkg.version) { packages.set(pkg.name, { directory, pkg }); break; }
    } catch { /* Walk from bundled module to its package root. */ }
    directory = dirname(directory);
  }
}
const notices = ['Verum Workbench — bundled third-party notices\n', await readFile('HUGEICONS-LICENSE.txt', 'utf8')];
for (const name of ['GolosText', 'Manrope', 'JetBrainsMono']) notices.push(await readFile(`fonts/${name}-LICENSE.txt`, 'utf8'));
for (const [, { directory, pkg }] of [...packages].sort()) {
  const licenseFiles = (await readdir(directory)).filter(name => /^(license|copying)([._-]|$)/i.test(name));
  if (!licenseFiles.length) throw new Error(`Missing license file for ${pkg.name}`);
  notices.push(`${pkg.name} ${pkg.version} (${pkg.license ?? 'see license'})\n${'='.repeat(72)}`);
  for (const file of licenseFiles) notices.push(await readFile(join(directory, file), 'utf8'));
}
await writeFile('dist/licenses.txt', notices.join('\n\n').replace(/[ \t]+$/gm, ''));
