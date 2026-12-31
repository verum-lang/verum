// Offline open fixture. No checker calls. The production wrapper does not
// contain any fixture names, source digests or inferred signal rules.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
if(process.argv.length!==5)throw Error('node fixtures.mjs REDELIVERY_V1 BLAKE3_JS FRESH_OUTPUT');
const [v1,lib,out]=process.argv.slice(2);
const sha=b=>createHash('sha256').update(b).digest('hex');
assert.equal(sha(readFileSync(lib)),'bc25a8f6c50acabf3781c44ec55cb364b00f6f3f4349d841813a1057a8af2f20');
const {blake3}=await import(pathToFileURL(resolve(lib)).href);
const b3=(b,ctx)=>Buffer.from(blake3(b,ctx?{context:Buffer.from(ctx)}:{})).toString('hex');
const enc=x=>Buffer.from(JSON.stringify(x));
const h=x=>sha(enc(x));
const save=(dir,name,bytes)=>writeFileSync(resolve(dir,name),bytes,{flag:'wx'});
const load=(name,digest)=>{
  const b=readFileSync(resolve(v1,name));
  assert.equal(sha(b),digest,name);
  return b;
};
const profile='gst-redelivery-projected-serial/1';
const PLAN=load('two/PLAN.json','a66f3c8c18522c92d25ad0d72037a4e4755e6ef19e3ac09c04ffcbfd81c930f0');
const P=load('two/P.json','60e61a6a35d01ca309467bba71f78da833de819b6d3fe64232b3d7b2f82cc97f');
const p=JSON.parse(P), plan=JSON.parse(PLAN);
const ppin=b3(P);
assert.equal(ppin,'c11efed492c9b8186840d5434a2a5e9aef7bd2de880cbe55b0dbbafccbc78ccb');
const frame={before:'Wait. ',after:'.'},rule='ascii-lower-word-json/1';
const observations=plan.slots.map(s=>({key:s.attempt,commit:s.id,rule,frame}));
const registration=enc({profile,
  attempts:{binary_sha256:'ce5d7ed41b946b48cdfd2fbface6ca26e6c3da5ddc46724618d5c7118b617b04',
    checker:'d0e1ec844aedb62ad9ecc4d96f401f107fe78bc7d3d66f0dd40725aa901ba50e'},
  redelivery:{binary_sha256:'be108c08f9bbe16e4fe82c83f1a1de192f1e0a9bcb22dbee6ce8c5623dfa7ea7',
    checker:'923ede84c37ef66567a269804f75324d7f5dd197c1bc996df0d2a2c48f706f40'},
  plan_sha256:sha(PLAN),prior_sha256:sha(P),prior_blake3:ppin,observations});
const register=sha(registration);
mkdirSync(out);
save(out,'REGISTER.json',registration);
save(out,'REGISTER_SHA256',register+'\n');

// Reconstruct the approved observations from the externally recorded channel
// values (GST paid-attempts.mjs), independently of E and of either client.
// The exact J hash is independently published by replay_paid_attempts.py.
function le(n){const u=Buffer.alloc(8);u.writeBigUInt64LE(BigInt(n));return u;}
const put=s=>Buffer.concat([le(Buffer.byteLength(s)),Buffer.from(s)]);
const context=p.attempts[0].context;
const {pin,probe,owner,fact,question,question_start}=context;
const reply='Wait. uMbEr.',source=fact+' '+question+reply;
const source_blake3=b3(Buffer.from(source));
const observed_sha256=h([pin,probe,reply]);
const source_pin_sha256=h(['gst.paid-source/1',observed_sha256,owner,source,question_start,true]);
const trace_blake3=b3(Buffer.concat([
  Buffer.from(source_blake3,'hex'), ...[pin,probe,owner,fact,question].map(put),
  le(question_start),Buffer.from([1,4,1]),put(pin),put(probe),
  Buffer.from([2]),put(pin),
  Buffer.from([3]),put(pin),put(probe),Buffer.from([1]),put(reply),
  Buffer.from([4]),put(pin),put(probe),Buffer.from([1]),put(reply),
  Buffer.from([0])
]),'verum-paid-lifecycle/1');
const suffix={context,source_blake3,rule,raw_utf16:{start:27,end:39},frame,
  observed_sha256,source_pin_sha256,observation_utf16:{start:33,end:38},signal:'["umber"]'};
const ja={profile:p.profile,checker:p.checker,prior_blake3:ppin,run:p.run,closed_at:10,
  rows:observations.map(({key,commit},i)=>({key,id:commit,cost:2,read_at:i*5+3,
     committed_at:i*5+5,suffix,trace_blake3}))};
assert.equal(h(ja),'3cf9a0efa6e7431f39b54a172415ec3dbe77b578203dc4753e3baddedb3987b1');
assert.equal(b3(enc(ja)),'be9e00a7883f8cfc1e3c52452ac64e2ef1ee5a5a14cf1b35cdc4a3de8e6cdc74');
const two=load('two/J.json','06ccded6f7786e48897cf07f5b1bed6559786ecf98b7b0ee46f1c49120a6aacb');
const one=load('one/J.json','03a546f4635e0fea6fedb5715e70b4d68bd543c82668d27c122fed66dd7211d0');
const open=load('two-open/J.json','000e5fdcf906179d89dcf81fb8683ce9c041e679a240a454330b5aeb53fc444e');
const retry=load('retry-same-after-commit/J.json','5c4246eaae1d2108543510ee25122e0a858ac072a368eb74791425cfec38ccab');
const receiver={sha256:'f60cb41d0ac127a869f6324a58b06e6d61250b252aae38063ad33e8bde907b38',
  blake3:'8d714da55ff968298da07b19c924adbd6ec94d2b78d4db1461abb3a2745b2591'};
const pair=b=>({sha256:sha(b),blake3:b3(b)});
const approve=(a,x,e)=>enc({profile,registration_sha256:register,attempts:pair(a),
  redelivery:pair(x),receiver:e});
const approved=approve(enc(ja),two,receiver);
save(out,'APPROVAL.json',approved);
save(out,'APPROVAL_SHA256',sha(approved)+'\n');
// The externally anchored original registration and both journal pins have
// been fixed before the sole receiver file is read.
const E=load('two/E.json',receiver.sha256);
assert.deepEqual(pair(E),receiver);
const expected={register,cases:{}};
const clone=x=>JSON.parse(JSON.stringify(x));
function issue(name,opts={}){
  const dir=resolve(out,name);mkdirSync(dir);
  const a=clone(ja),x=JSON.parse(opts.j??two),e=JSON.parse(E);
  if(opts.edit)opts.edit(a,x,e);
  const eb=enc(e);
  x.receiver_sha256=sha(eb);
  if(opts.reclose)x.closed_pin=h([x.root,'closed',x.events]);
  const ab=enc(a),xb=enc(x);
  const post=opts.fixed?approved:approve(ab,xb,pair(eb));
  for(const [file,bytes] of Object.entries({'REGISTER.json':registration,
    'PLAN.json':PLAN,'P.json':P,'APPROVAL.json':post,'JA.json':ab,'JX.json':xb,
    'E.json':eb,'REGISTER_SHA256':register+'\n','APPROVAL_SHA256':sha(post)+'\n'}))
    save(dir,file,bytes);
  expected.cases[name]={approval:sha(post),result:opts.reason??'matched',
    a:opts.a??'matched',x:opts.x??'matched',
    pre:opts.pre??'approved'};
}
const reject='component_unknown';
issue('identical-replies');
issue('retry-same-key',{j:retry});
issue('cross-slot',{j:one,reason:reject,x:'wrong_delivery'});
issue('source-open',{j:open,reason:reject,x:'open'});
issue('attempts-open',{edit(a){a.closed_at=null;},reason:reject,a:'open'});
issue('repinned-signal',{edit(a,x,e){e.claims[0].row.signal='["rin"]';},
  reason:reject,a:'signal_mismatch'});
issue('repinned-both-signals',{edit(a,x,e){
  // Both ledgers, the receiver, and all their digests now agree on the new
  // signal. The actual stored bytes and the predeclared frame still imply umber.
  a.rows[0].suffix.signal=e.claims[0].row.signal='["rin"]';
},reason:reject,a:'signal_mismatch'});
issue('repinned-raw-range',{edit(a,x,e){e.claims[0].row.raw_bytes.start=0;},
  reason:reject,a:'raw_mismatch'});
issue('repinned-copy',{edit(a,x,e){e.claims[0].row.observation_bytes={start:4,end:9};},
  reason:reject,a:'observation_mismatch'});
issue('frame-change',{edit(a){a.rows[1].suffix.frame.before='';},
  reason:'observation_approval',pre:'observation_approval'});
issue('old-approval',{edit(a,x,e){e.claims[1].row.signal='["rin"]';},
  reason:'journal_mismatch',pre:'journal_mismatch',fixed:true});
issue('source-order',{edit(a,x){
  x.events=[...x.events.slice(8),...x.events.slice(0,8)];
  x.events.forEach((v,i)=>{v.sequence=i;});
},reason:'source_order',reclose:true});
save(out,'expected.json',enc(expected));
console.log(JSON.stringify({register,approval:sha(approved),cases:Object.keys(expected.cases).length}));
