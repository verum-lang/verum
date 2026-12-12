// Local Studio HTTP launch and Chromium's pipe transport, shared by the UI scenarios.
import { once } from 'node:events';
import { createInterface } from 'node:readline';
import { setTimeout as delay } from 'node:timers/promises';

export async function studioAddress(studio) {
  const startupMs = Number(process.env.VERUM_STUDIO_E2E_STARTUP_MS ?? 15000);
  const deadline = AbortSignal.timeout(startupMs);
  const [startup] = await Promise.race([
    once(createInterface({input: studio.stdout}), 'line', {signal: deadline}),
    once(studio, 'exit', {signal: deadline}).then(([code, signal]) => {
      throw Error('Studio exited before publishing its launch URL: ' + (signal || code));
    }),
  ]).catch(error => {
    if (deadline.aborted) throw Error('Studio startup exceeded ' + startupMs + ' ms');
    throw error;
  });
  return {studio, url:new URL(startup.replace(/^Verum Studio: /, ''))};
}

export async function connectBrowser(chrome) {
  const events = new Map();
  let attached;
  const stream = chrome.stdio[4].setEncoding('utf8');
  const pending = new Map();
  let buffer = '', sequence = 0;
  stream.on('data', chunk => {
    const messages = (buffer + chunk).split('\0');
    buffer = messages.pop();
    for (const line of messages) {
      const message = JSON.parse(line);
      if (message.method && message.sessionId === attached) events.get(message.method)?.(message.params);
      else pending.get(message.id)?.(message);
    }
  });
  function rpc(method, params = {}, sessionId) {
    return new Promise((resolve, reject) => {
      const id = ++sequence;
      const timer = setTimeout(() => { pending.delete(id); reject(Error('Chromium timeout: ' + method)); }, 10000);
      pending.set(id, message => {
        clearTimeout(timer); pending.delete(id);
        if (message.error) reject(Error(message.error.message)); else resolve(message.result);
      });
      chrome.stdio[3].write(JSON.stringify({id, method, params, sessionId}) + '\0');
    });
  }
  const {targetId} = await rpc('Target.createTarget', {url: 'about:blank'});
  const {sessionId} = await rpc('Target.attachToTarget', {targetId, flatten: true});
  attached = sessionId;
  async function evaluate(expression) {
    const result = await rpc('Runtime.evaluate', {expression, returnByValue: true}, sessionId);
    if (result.exceptionDetails) throw Error(result.exceptionDetails.exception?.description || result.exceptionDetails.text);
    return result.result.value;
  }
  async function wait(expression, timeout = 15000) {
    const deadline = Date.now() + timeout;
    do { if (await evaluate(`Boolean(${expression})`)) return; await delay(75); } while (Date.now() < deadline);
    throw Error('Studio did not reach ' + expression);
  }
  await rpc('Emulation.setDeviceMetricsOverride', {width: 1440, height: 900, deviceScaleFactor: 1, mobile: false}, sessionId);
  return {rpc, sessionId, evaluate, wait, events};
}
