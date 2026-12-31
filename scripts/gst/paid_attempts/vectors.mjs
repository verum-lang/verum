// Independent generator. No Verum invocations. Inputs and prices are from
// the retained GST fixture. Sender and commit identifiers are test authorities.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
assert.ok([5,6].includes(process.argv.length),
          'usage: node vectors.mjs identity.json NEW_OUTPUT blake3.js [external]');
const [identity,destination,hashModule,fixtures] = process.argv.slice(2);
const {blake3} = await import(pathToFileURL(resolve(hashModule)).href);
const load = file => JSON.parse(readFileSync(file,'utf8'));
const header = load(identity);
assert.deepEqual(Object.keys(header).sort(), ['checker','profile']);
assert.equal(header.profile,'verum-paid-attempts/1');
assert.match(header.checker,/^[a-f0-9]{64}$/);
const root = fixtures ?? fileURLToPath(new URL('../external/', import.meta.url));
const request = load(resolve(root,'request.json'));
const journal = load(resolve(root,'upper/journal.json'));
const out = resolve(destination);
const enc = v => Buffer.from(JSON.stringify(v));
const H = v => createHash('sha256').update(enc(v)).digest('hex');
const B = bytes => Buffer.from(blake3(bytes)).toString('hex');
const save = (dir,name,b) => writeFileSync(resolve(dir,name),b,{flag:'wx'});
const span = (start,end) => ({start,end});
const bytespan = (s,x) => x && span(Buffer.byteLength(s.slice(0,x.start)),
                                    Buffer.byteLength(s.slice(0,x.end)));
const le = n => {const b=Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b;};
function trace({source_blake3,context:c}, actions) {
  assert.equal(actions.length,4);
  const parts = [Buffer.from(source_blake3,'hex')];
  const put = s => parts.push(le(Buffer.byteLength(s)),Buffer.from(s));
  for (const s of [c.pin,c.probe,c.owner,c.fact,c.question]) put(s);
  parts.push(le(c.question_start),Buffer.from([Number(c.synthesize),4]));
  for (const x of actions) {
    const tag = ['publish','ack','read','record'].indexOf(x.kind)+1;
    assert.ok(tag);
    parts.push(Buffer.from([tag]));
    put(x.pin);
    if (tag !== 2) put(x.probe);
    if (tag >= 3) {
      parts.push(Buffer.from([Number(x.reply !== null)]));
      if (x.reply !== null) put(x.reply);
    }
  }
  parts.push(Buffer.from([0]));
  return Buffer.from(blake3(Buffer.concat(parts), {
    context:Buffer.from('verum-paid-lifecycle/1')
  })).toString('hex');
}
function input(i) {
  const prior = load(resolve(root,'upper/prior'+(i+1)+'.json'));
  const observed = load(resolve(root,i?'upper/two.json':'upper/one.json'));
  const {pin,probe,reply} = journal[i];
  const f = request.frames.find(x=>x.probe === probe);
  const offer = request.session.offers.find(x=>x.id === probe);
  assert.equal(f.prefix,offer.text+' '+offer.question);
  assert.equal(f.owner,offer.owner);
  assert.equal(f.questionStart,offer.text.length+1);
  const context = {pin,probe,owner:offer.owner,fact:offer.text,question:offer.question,
                   question_start:f.questionStart,synthesize:request.synthesize};
  assert.deepEqual(prior.context,context);
  assert.deepEqual(prior.goal.expected,f.expected);
  assert.equal(observed.reply,reply);
  assert.equal(observed.observed,H([pin,probe,reply]));
  return {context,cost:offer.cost,expected:f.expected,prefix:f.prefix,reply,signal:observed.signal};
}
const [first,second] = [input(0),input(1)];
function capture({context:c,cost,reply,expected,prefix},i) {
  const {pin,probe} = c;
  const key = 'attempt-'+(i+1), id = 'persisted-'+(i+1);
  const source = prefix+(reply ?? '');
  const observed_sha256 = H([pin,probe,reply]);
  const source_pin_sha256 = H(['gst.paid-source/1',observed_sha256,c.owner,
                               source,c.question_start,c.synthesize]);
  const raw_utf16 = span(prefix.length,source.length);
  const frame = reply ? expected : null;
  let observation_utf16 = null, signal = null;
  if (frame && reply.startsWith(frame.before) && reply.endsWith(frame.after)) {
    observation_utf16 = span(prefix.length+frame.before.length,source.length-frame.after.length);
    const token = source.slice(observation_utf16.start,observation_utf16.end);
    assert.match(token,/^[a-zA-Z]+$/);
    signal = JSON.stringify([token.toLowerCase()]);
  }
  const suffix = {context:c,source_blake3:B(Buffer.from(source)),rule:'ascii-lower-word-json/1',
                  raw_utf16,frame,observed_sha256,source_pin_sha256,observation_utf16,signal};
  const callbacks = [{kind:'publish',pin,probe},{kind:'ack',pin},
                     {kind:'read',pin,probe,reply},{kind:'record',pin,probe,reply}];
  const commit = {kind:'commit',id,cost,observed_sha256,source_pin_sha256};
  const row = {context:c,record:reply === null ? {kind:'loss'} : {kind:'received',reply},
               raw_bytes:bytespan(source,raw_utf16),observation_bytes:bytespan(source,observation_utf16),signal};
  const ledger = {key,id,cost,read_at:5*i+3,committed_at:5*i+5,suffix,trace_blake3:trace(suffix,callbacks)};
  const events = [...callbacks,commit].map((action,j)=>({ordinal:5*i+j+1,key,action}));
  return {ledger,events,claim:{key,commit:id,source,row}};
}
const clone = x=>JSON.parse(JSON.stringify(x));
function sample(...inputs) {
  const run = {sender:'sender/alpha',instance:'serial/1'};
  const p = {...header,run,attempts:inputs.map((x,i)=>({
    key:'attempt-'+(i+1),cost:x.cost,context:x.context
  }))};
  const rows = inputs.map(capture);
  const j = {...header,prior_blake3:B(enc(p)),run,closed_at:rows.length*5,rows:rows.map(t=>t.ledger)};
  const e = {run,events:rows.flatMap(t=>t.events),claims:rows.map(t=>t.claim)};
  return clone({p,j,e});
}
const base = sample(first,first);
assert.equal(base.j.rows[0].trace_blake3,base.j.rows[1].trace_blake3);
assert.notEqual(base.j.rows[0].key,base.j.rows[1].key);
assert.notEqual(base.j.rows[0].id,base.j.rows[1].id);
assert.equal(base.j.rows[0].suffix.signal,first.signal);
assert.equal(sample(second).j.rows[0].suffix.signal,second.signal);

mkdirSync(out);
const manifest = {};
function issue(name,data,result,options={}) {
  const dir = resolve(out,name);
  mkdirSync(dir);
  const p = options.p ?? enc(data.p), j = options.j ?? enc(data.j), e = options.e ?? enc(data.e);
  save(dir,'P.json',p); save(dir,'J.json',j); save(dir,'E.json',e);
  save(dir,'PPIN',(options.ppin ?? B(p))+'\n'); save(dir,'JPIN',(options.jpin ?? B(j))+'\n');
  const fixed = {...header,decision:null,delivery:'not_checked',payment:'not_checked',execution:'not_checked',prior_blake3:B(p)};
  const stage = options.stage ?? 'verify';
  const matched = Array.isArray(result);
  if (matched) assert.equal(result.length,data.j.rows.length);
  const reply = {...fixed,stage,
      ...(stage !== 'prior' ? {journal_blake3:B(j)} : {}),
      ...(['verify','evidence'].includes(stage) ? {evidence_blake3:e.length <= 1048576 ? B(e) : null} : {}),
      ...(matched ? {outcome:'matched',closed_at:data.j.closed_at,
                     rows:data.j.rows.map(({key,id},i)=>({key,commit:id,result:result[i]}))}
                  : {outcome:'unknown',...result})};
  const freeze = stage === 'prior' ? {rc:1,expected:reply} :
      {rc:0,expected:{...fixed,stage:'prior',outcome:'frozen',count:data.p.attempts.length}};
  const record = {freeze,replay:{rc:matched?0:1,expected:reply}};
  save(dir,'expected.json',enc(record));
  manifest[name] = record;
}
issue('equal',base,['projected','projected']);
issue('other-physical-context',sample(second),['projected']);
issue('null-versus-empty',sample({...first,reply:null},{...first,reply:''}),['loss','empty']);
issue('other-frame',sample({...first,reply:'Wait. D.'}),['unmeasured']);
function negative(name,reason,mutate,extra={},options={}) {
  const x = clone(base);
  mutate(x);
  issue(name,x,{reason,...extra},options);
}
const zero = '0'.repeat(64);
negative('invalid-prior-gap','context_mismatch',({p})=>{p.attempts[0].context.question_start=1;},
         {attempt:0},{stage:'prior'});
negative('invalid-prior-pin','context_mismatch',({p})=>{p.attempts[1].context.pin='bad';},
         {attempt:1},{stage:'prior'});
negative('pre-key','instance_mismatch',({e})=>{e.events[2].key=e.events[7].key;},{attempt:0});
negative('post-key','claim_mismatch',({e})=>e.claims.reverse(),{attempt:0});
negative('post-id','claim_mismatch',({e})=>{e.claims[1].commit=e.claims[0].commit;},{attempt:1});
negative('event-id','commit_mismatch',({e})=>{e.events[9].action.id=e.events[4].action.id;},{attempt:1});
negative('duplicate-key','duplicate_key',({p})=>{p.attempts[1].key=p.attempts[0].key;},
         {attempt:1},{stage:'prior'});
negative('duplicate-id','duplicate_commit',({j})=>{j.rows[1].id=j.rows[0].id;},{attempt:1});
negative('wrong-run','run_mismatch',({e})=>{e.run.instance+='x';});
negative('wrong-sender','run_mismatch',({j})=>{j.run.sender+='x';});
negative('different-context','context_mismatch',({j})=>{j.rows[1].suffix.context.owner+='x';},{attempt:1});
negative('price','cost_mismatch',({e})=>{e.events[9].action.cost++;},{attempt:1});
negative('no-commit','before_commit',({e})=>e.events.pop(),{attempt:1});
negative('repeat-record','before_commit',({e})=>{e.events[9].action=e.events[8].action;},{attempt:1});
negative('open','open',({j})=>{j.closed_at=null;});
negative('ledger-gap','incomplete',({j})=>j.rows.pop());
negative('read-boundary','horizon',({j})=>{j.rows[0].read_at++;});
negative('misordered','order',({e})=>{e.events[6].ordinal=6;},{attempt:1,event:6});
negative('after-close','incomplete',({e})=>e.events.push(e.events[9]));
negative('old-ledger','prior_mismatch',({p})=>{p.run.instance+='x';},{},{stage:'journal'});
negative('stale-ppin','approval_mismatch',({p})=>{p.run.instance+='x';},{},
         {stage:'prior',ppin:B(enc(base.p))});
negative('stale-jpin','approval_mismatch',({j})=>{j.rows[0].id+='x';},{},
         {stage:'journal',jpin:B(enc(base.j))});
negative('observed','commit_mismatch',({e})=>{e.events[4].action.observed_sha256=zero;},{attempt:0});
negative('origin','commit_mismatch',({e})=>{e.events[4].action.source_pin_sha256=zero;},{attempt:0});
negative('repinned-observed','receipt_mismatch',({j,e})=>{
  j.rows[0].suffix.observed_sha256=e.events[4].action.observed_sha256=zero;
},{attempt:0});
negative('source-case','source_mismatch',({e})=>{e.claims[1].source=e.claims[1].source.toLowerCase();},
         {attempt:1});
negative('trace','trace_mismatch',({e})=>{e.events[8].action.reply='Note. d.';},{attempt:1});
negative('repinned-trace','changed_reply',({e,j})=>{
  e.events[8].action.reply='Note. d.';
  j.rows[1].trace_blake3=trace(j.rows[1].suffix,e.events.slice(5,9).map(x=>x.action));
},{attempt:1});
negative('record-lost','journal_mismatch',({e})=>{e.claims[0].row.record={kind:'loss'};},{attempt:0});
negative('not-null','malformed',({e})=>{delete e.events[2].action.reply;},{},{stage:'evidence'});
negative('no-horizon','malformed',({j})=>{delete j.closed_at;},{},{stage:'journal'});
negative('surplus','malformed',({e})=>{e.claims[0].decision='issued';},{},{stage:'evidence'});
const repeated = JSON.stringify(base.e).replace('"ordinal":1,','"ordinal":1,"ordinal":1,');
assert.notEqual(repeated,JSON.stringify(base.e));
issue('duplicate-field',base,{reason:'malformed'},{stage:'evidence',e:Buffer.from(repeated)});
negative('row-limit','resource_exhausted',({e})=>{e.events=Array(641).fill(e.events[0]);},{},
         {stage:'evidence'});
issue('frame-limit',base,{reason:'resource_exhausted'},
      {stage:'evidence',e:Buffer.alloc(1048577,32)});
save(out,'expected.json',enc(manifest));
