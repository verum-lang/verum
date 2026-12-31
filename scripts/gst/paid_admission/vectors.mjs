// Synthetic Lo test, no GST, Verum or channel invocation. Names and raw
// bytes are derived here; no previously published digest is reused.
// Node 24. All four identities come from the independently pinned clients.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
assert.equal(process.argv.length,8,
 'usage: node vectors.mjs admission-id domain-id provenance-id attempts-id blake3.js NEW_OUTPUT');
const [id,did,pid,aid,modulePath,out]=process.argv.slice(2);
const {blake3}=await import(pathToFileURL(resolve(modulePath)).href);
function identity(name,profile){
  const h=JSON.parse(readFileSync(name,'utf8'));
  assert.deepEqual(Object.keys(h).sort(),['checker','profile']);
  assert.equal(h.profile,profile);
  assert.match(h.checker,/^[0-9a-f]{64}$/);
  return h;
}
const I=identity(id,'verum-paid-admission/1');
const D=identity(did,'verum-paid-reader-domain/1');
const P=identity(pid,'verum-paid-contact-provenance/1');
const A=identity(aid,'verum-paid-attempts/1');
const H=b=>createHash('sha256').update(b).digest('hex');
const B=b=>Buffer.from(blake3(b)).toString('hex');
const enc=x=>Buffer.from(JSON.stringify(x));
const write=(folder,name,bytes)=>writeFileSync(resolve(folder,name),bytes,{flag:'wx'});
const claim=pins=>Buffer.from(blake3(Buffer.from(pins.join(''),'hex'),
    {context:Buffer.from(I.profile)})).toString('hex');
function trial(tail){
  const fact='Lo Lo Vi wrote.', question='Which wrote?', probe='p', owner='port';
  const expected={before:'Note. ',after:'.'};
  const offer={id:probe,owner,text:fact,question,cost:3,available:true};
  const request={
    history:[{owner:'0',text:'Ro wrote. Which wrote? Ro.'}],
    target:{owner:'target',text:'Bo Bo wrote.',question},
    session:{offers:[offer],budget:3,journal:[]},synthesize:true,
    frames:[{probe,owner,prefix:fact+' '+question,questionStart:fact.length+1,expected,tail}],
  };
  const signal='["lo"]';
  const worlds=['[0,0,0]','[0,0,1]'];
  const predictions=worlds.map((world,i)=>({world,observation:signal,
    decision:JSON.stringify([0,{start:3*i,end:3*i+2},{start:3*i,end:3*i+2},['bo']])}));
  // This fixture fixes opaque model identities. It does not construct a GST learner.
  const session=H(enc([request.history,request.target,offer,predictions]));
  const pin=H(enc([session,probe,offer.cost,predictions]));
  const context={owner,probe,pin,fact,question,question_start:fact.length+1,synthesize:true};
  const common={context,prefix_end:fact.length,expected,
    copies:[0,3,6].map(start=>({address:{start,end:start+2},signal:start===6?'["vi"]':signal})),
    predictions:worlds.map(id=>({id,signal}))};
  const support=worlds.map(id=>({id,sites:[{start:0,end:2}]}));
  const programs=worlds.map(id=>({id,cue:'["?","which",1]',
    rule_json:JSON.stringify({pivot:0,offset:0,width:1,via:null,edge:0})}));
  const registry={...I,domain_checker:D.checker,provenance_checker:P.checker,attempts_checker:A.checker,
    status:'complete',publication:{session,pin,probe,cost:offer.cost,predictions}};
  const attempts={...A,run:{sender:'controlled-sender',instance:'run-1'},
    attempts:['a','b'].map(key=>({key,cost:offer.cost,context}))};
  return JSON.parse(JSON.stringify([request,{...D,...common,support},{...P,...common,support},
      {...P,...common,programs},registry,attempts]));
}
const names=['request','D','P','RULES','REGISTRY','ATTEMPTS'];
const manifest={};
mkdirSync(out);
function issue(label,inputs,mod={}){
  const dir=resolve(out,label);
  mkdirSync(dir);
  const bytes=inputs.map(enc);
  if(mod.broken) mod.broken(bytes);
  const pins=bytes.map((b,i)=>i===0?H(b):B(b));
  const computed=claim(pins);
  if(mod.stale!==undefined) pins[mod.stale]='0'.repeat(64);
  for(const [i,name] of names.entries()){
    write(dir,name+'.json',bytes[i]);
    write(dir,name+'.pin',pins[i]+'\n');
  }
  const fixed={...I,outcome:'unknown',stage:'admission',applicability:'not_checked',
    execution:'not_checked',payment:'not_checked',delivery:'not_checked',decision:null};
  const admitted={admission_blake3:computed,attempts_blake3:pins[5],request_sha256:pins[0],
    selected:0,attempts:inputs[5].attempts.length,targets:inputs[4].publication.predictions.length};
  const expected={freeze:mod.fail?{rc:1,expected:{...fixed,...mod.fail}}:
      {rc:0,expected:{...fixed,...admitted,outcome:'frozen'}}};
  if(!mod.fail){
    const raw=mod.raw??'Note. Lo. ';
    const {pin,probe}=inputs[4].publication;
    const observed=H(enc([pin,probe,raw]));
    const answer=mod.inside?{applicability:'inside_frame',slot_utf16:{start:6,end:8}}:
                            {applicability:'outside_frame',slot_utf16:null};
    write(dir,'RAW',Buffer.from(raw));
    write(dir,'ADMISSION',(mod.wrongReceipt??computed)+'\n');
    write(dir,'OBSERVED',(mod.wrongObserved??observed)+'\n');
    expected.slot=mod.slotFailure?
      {rc:1,expected:{...fixed,stage:'slot',reason:mod.slotFailure}}:
      {rc:0,expected:{...fixed,...admitted,outcome:'classified',stage:'slot',observed_sha256:observed,...answer}};
  }
  manifest[label]=expected;
  write(dir,'expected.json',enc(expected));
  return {bytes,computed};
}
const exact=issue('exact',trial('exact'));
const optional=issue('optional',trial('optional_ascii_space'),{inside:true});
assert.deepEqual(exact.bytes.slice(1),optional.bytes.slice(1));
assert.notEqual(exact.computed,optional.computed);
assert.equal(manifest.exact.slot.expected.observed_sha256,manifest.optional.slot.expected.observed_sha256);
issue('replayed-admission',trial('optional_ascii_space'),
  {wrongReceipt:exact.computed,slotFailure:'admission_mismatch'});
issue('changed-raw',trial('optional_ascii_space'),{raw:'Note. LO. ',
  wrongObserved:manifest.exact.slot.expected.observed_sha256,slotFailure:'observed_mismatch'});
issue('no-space',trial('exact'),{raw:'Note. Lo.',inside:true});
issue('two-spaces',trial('optional_ascii_space'),{raw:'Note. Lo.  '});
issue('nbsp',trial('optional_ascii_space'),{raw:'Note. Lo.\u00a0'});

function refuse(label,mutate,reason,where={}){
  const x=trial('exact');
  mutate(x);
  issue(label,x,{fail:{reason,...where}});
}
const move=x=>{x.support[0].sites=[{start:3,end:5}];};
refuse('moved-p',x=>move(x[2]),'domain_mismatch');
refuse('moved-d-and-p',x=>{move(x[1]);move(x[2]);},'support_mismatch',{prediction:0});
refuse('missing-target',x=>x[4].publication.predictions.pop(),'publication_mismatch');
refuse('changed-order',x=>x[4].publication.predictions.reverse(),'target_mismatch',{prediction:0});
refuse('exhausted',x=>{x[4].status='exhausted';},'exhausted');
refuse('budget',x=>{x[4].status='budget';},'exhausted');
refuse('missing-scope',x=>{delete x[4].status;},'malformed');
refuse('wrong-probe',x=>{x[5].attempts[0].context.probe='another';},'attempt_mismatch',{attempt:0});
refuse('wrong-price',x=>{x[5].attempts[1].cost=1;},'attempt_mismatch',{attempt:1});
refuse('budget-insufficient',x=>{x[0].session.budget=2;},'price_mismatch');
refuse('duplicate-key',x=>{x[5].attempts[1].key='a';},'duplicate_key',{attempt:1});
refuse('extra-row-field',x=>{x[5].attempts[0].probe='p';},'malformed');
refuse('wrong-attempt-client',x=>{x[5].checker='0'.repeat(64);},'checker_mismatch');
refuse('unsupported-tail',x=>{x[0].frames[0].tail='trim';},'unsupported');
refuse('switched-frame',x=>{x[0].frames[0].expected.before='Wait. ';},'frame_mismatch');
refuse('shifted-question',x=>{x[0].frames[0].questionStart++;},'context_mismatch');
issue('duplicate-tail',trial('exact'),{broken:bytes=>{
    bytes[0]=Buffer.from(bytes[0].toString().replace('"tail":"exact"','"tail":"exact","tail":"exact"'));
  },fail:{reason:'malformed'}});
for(const [stale,reason] of ['request_mismatch','domain_pin_mismatch','prior_pin_mismatch',
    'rules_pin_mismatch','registry_pin_mismatch','attempts_pin_mismatch'].entries()){
  issue('stale-'+names[stale],trial('exact'),{stale,fail:{reason}});
}
write(out,'expected.json',enc(manifest));
console.log(JSON.stringify({cases:Object.keys(manifest).length,observed:manifest.exact.slot.expected.observed_sha256,
    exact:exact.computed,optional:optional.computed}));
