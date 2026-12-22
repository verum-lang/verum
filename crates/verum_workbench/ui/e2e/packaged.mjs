// npm run --silent test:packaged -- <release-directory> <chromium> >studio-report.json
// stdout is a single machine-readable report. Scenario output goes to stderr.
import { createHash } from 'node:crypto';
import { createReadStream } from 'node:fs';
import { access, constants, realpath } from 'node:fs/promises';
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const [folder, browser] = process.argv.slice(2);
if (!folder || !browser || process.argv.length !== 4) {
  console.error('Usage: node e2e/packaged.mjs <release-directory> <chromium>');
  process.exit(2);
}

async function identify(filename) {
  const path = await realpath(filename);
  await access(path, constants.X_OK);
  const hash = createHash('sha256');
  for await (const chunk of createReadStream(path)) hash.update(chunk);
  return {path, sha256: hash.digest('hex')};
}

const report = {schema: 1, node: process.version, platform: process.platform, arch: process.arch,
  artifacts: {}, scenarios: [], passed: false};
try {
  for (const name of ['verum', 'verum-studio', 'verum-source-replay']) {
    report.artifacts[name] = await identify(resolve(folder, name + (process.platform === 'win32' ? '.exe' : '')));
  }
  report.artifacts.browser = await identify(browser);
  const {verum, 'verum-studio': studio, 'verum-source-replay': worker, browser: chrome} = report.artifacts;
  const suites = [
    ['operation-history', verum.path, chrome.path, worker.path],
    ['diagnostics', verum.path, chrome.path],
    ['conversations', studio.path, chrome.path, verum.path],
  ];
  for (const [name, ...args] of suites) {
    const start = performance.now();
    const file = fileURLToPath(new URL('./' + name + '.mjs', import.meta.url));
    const child = spawn(process.execPath, [file, ...args], {stdio: ['ignore', 2, 2]});
    const [exitCode, signal] = await once(child, 'exit');
    report.scenarios.push({name, exitCode, signal, elapsedMs: Math.round(performance.now() - start)});
  }
  report.passed = report.scenarios.length === suites.length && report.scenarios.every(s => s.exitCode === 0);
} catch (error) {
  report.error = error.message;
} finally {
  console.log(JSON.stringify(report, null, 2));
  if (!report.passed) process.exitCode = 1;
}
