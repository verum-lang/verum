// Run the third controlled source experiment from GST 09e4a6d9 in a fresh
// private output directory. Keep all assertions of that experiment, retain
// the sender declaration before any operation and the closed source log at
// the registrar before replay. No client execution or GST tree writes.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,realpathSync,writeFileSync} from 'node:fs';
import {dirname,resolve,sep} from 'node:path';
import {pathToFileURL} from 'node:url';
assert.equal(process.argv.length,6,
  'usage: node vectors.mjs identity.json NEW_OUTPUT /path/to/blake3.js GST_09e4a6d9_ROOT');
const [identity,destination,hashModule,checkout] = process.argv.slice(2);
const {blake3}=await import(pathToFileURL(resolve(hashModule)).href);
const hdr=JSON.parse(readFileSync(identity,'utf8'));
assert.deepEqual(Object.keys(hdr).sort(),['checker','profile']);
assert.equal(hdr.profile,'verum-paid-exposure/1');
assert.match(hdr.checker,/^[0-9a-f]{64}$/);
const gst=realpathSync(checkout), out=resolve(destination);
const parent=realpathSync(dirname(out));
assert.ok(parent!==gst && !parent.startsWith(gst+sep),'write outside the original tree');
const base=resolve(gst,'docs/verification/integration');
const enc=x=>Buffer.from(JSON.stringify(x));
const B=b=>Buffer.from(blake3(b)).toString('hex');
const H=b=>createHash('sha256').update(b).digest('hex');
const pin=x=>H(enc(x));
function record(dir,name,bytes){writeFileSync(resolve(dir,name),bytes,{flag:'wx'});}
function checked(name,digest){
  const b=readFileSync(resolve(base,name));
  assert.equal(H(b),digest,name+' requires GST 09e4a6d9');
  return b.toString('utf8');
}
const source=checked('observation-binding.test.mjs',
   'fa865d4c33fdda5d5ca8b04832038901c1d3547eaacc79c32b1e63d42c586876');
checked('observation-binding.mjs',
   'e958442bb22a98602939a977f597c905b7b65f3c0acad7d61b653eeab55cc19a');

// Reuse the actual channel, concurrent barrier, device operations, calls to
// auditComparable and auditExposure, and strict assertions. Transform only
// the private copy. Fail closed if any hook is ambiguous.
function hook(s,before,after){
  assert.ok(s.includes(before) && s.indexOf(before)===s.lastIndexOf(before),before);
  return s.replace(before,()=>after);
}
const intro=source.slice(0,source.indexOf("test('separate the paid reply"));
const target="test('detect receiver-side reassignment and repeated execution at the source', async () => {";
const tail=source.slice(source.indexOf(target)).trimEnd();
assert.ok(intro.length && tail.startsWith(target) && tail.endsWith('});'));
let program=intro+'export async function run(register,close,retain) {\n'+
             tail.slice(target.length,-3)+'}\n';
program=program.replace(/from '(\.[^']+)'/g,(_,file)=>
  'from '+JSON.stringify(pathToFileURL(resolve(base,file)).href));
program=hook(program,'async function capture({','async function capture(name, {');
program=hook(program,'const trial = await capture(options);',
             'const trial = await capture(name, options);\n    retain(name,trial);');
program=hook(program,'    const logs = [],',
             '    register(name,plan,root,keys);\n    const logs = [],');
program=hook(program,'    const old = await auditComparable(plan, submitted, bundle.trusted);',
             '    close(name,receipts,closed);\n    const old = await auditComparable(plan, submitted, bundle.trusted);');
mkdirSync(out);
record(out,'controlled.mjs',program);
const {run}=await import(pathToFileURL(resolve(out,'controlled.mjs')).href);
const cases=new Map();
const clone=x=>JSON.parse(JSON.stringify(x));
function register(name,plan,root,keys){
  assert.ok(!cases.has(name));
  assert.equal(pin(plan),root);
  assert.deepEqual(keys,plan.slots.map((s,i)=>pin([root,i,s])));
  const p=clone({...hdr,root,slots:plan.slots,operation:plan.operation,
                 cost:plan.publication.cost,sensor:plan.outcomeSensor});
  const dir=resolve(out,name);
  mkdirSync(dir);
  const ppin=B(enc(p));
  record(dir,'plan.json',enc(plan));
  record(dir,'P.json',enc(p));
  record(dir,'PPIN',ppin+'\n');
  cases.set(name,{p,ppin,keys:clone(keys)});
}
function close(name,receipts,closed_pin){
  const x=cases.get(name);
  assert.ok(x && !x.j && !x.e);
  const dir=resolve(out,name);
  const j=clone({...hdr,prior_blake3:x.ppin,receipts,closed_pin});
  x.j=j; x.jpin=B(enc(j));
  record(dir,'J.json',enc(j));
  record(dir,'JPIN',x.jpin+'\n');
}
function retain(name,{bundle,logs,closed,summary}){
  const x=cases.get(name);
  assert.ok(x.j && !x.e);
  assert.equal(x.j.closed_pin,closed);
  assert.equal(pin([x.p.root,'closed',logs]),closed);
  assert.deepEqual(bundle.trusted.receipts,x.j.receipts);
  assert.equal(pin(bundle.plan),x.p.root);
  x.e=clone({submitted:bundle.submitted.map(({key,execution,tap})=>({key,execution,tap})),
             events:logs});
  x.legacy=pin(bundle);
  x.gst=summary.now;
  record(resolve(out,name),'E.json',enc(x.e));
}
await run(register,close,retain);
assert.deepEqual([...cases.keys()],['direct','cross','reordered','redelivery','double','late']);
const original=cases.get('direct');
for (const [name,x] of cases){
  assert.equal(x.ppin,original.ppin);
  if (name!=='reordered') {
    assert.equal(x.legacy,original.legacy);
    assert.deepEqual(x.j.receipts,original.j.receipts);
    assert.deepEqual(x.e.submitted,original.e.submitted);
  }
}

const manifest={};
function receipt(name,x,fields={},stage='verify',buffers={}){
  const dir=resolve(out,name), ok=!fields.reason;
  const fixed={...hdr,prior_blake3:B(buffers.p??enc(x.p)),decision:null,transfer:null,
               execution:'not_checked',payment:'not_checked',projection:'not_checked'};
  const expected={...fixed,stage,
    ...(stage==='prior'?{}:{journal_blake3:B(buffers.j??enc(x.j))}),
    ...(['evidence','verify'].includes(stage)?{evidence_blake3:B(buffers.e??enc(x.e))}:{}),
    ...(ok?{outcome:'matched',executions:x.keys.length,events:x.e.events.length,
       deliveries:x.e.events.filter(t=>t.kind==='delivery').length}:{outcome:'unknown',...fields})};
  const freeze=stage==='prior'?{rc:1,expected}:
    {rc:0,expected:{...fixed,stage:'prior',outcome:'frozen',keys:x.keys}};
  const result={freeze,replay:{rc:ok?0:1,expected}};
  record(dir,'expected.json',enc(result));
  manifest[name]=result;
}
for (const [name,x] of cases){
  let fields={};
  switch(name){
    case 'cross':
      assert.equal(x.gst,'origin');
      fields={reason:'origin',event:x.e.events.findIndex(e=>e.kind==='done')};
      break;
    case 'double':case 'late':{
      assert.equal(x.gst,'duplicate-execution');
      const seen=new Set();
      const event=x.e.events.findIndex(e=>{
        if(e.kind!=='start')return false;
        if(seen.has(e.key))return true;
        seen.add(e.key); return false;
      });
      assert.ok(event>=0);
      fields={reason:'duplicate_execution',event};
      break;
    }
    default:assert.equal(x.gst,'bound');
  }
  receipt(name,x,fields);
}
const control=(name,mutate,stage='verify')=>{
  const x=clone(original), dir=resolve(out,name);
  mkdirSync(dir);
  const {fields,keep=false,buffers={},stale}=mutate(x);
  if (!keep) {
    x.e.events.forEach((t,i)=>{t.sequence=i;});
    x.j.closed_pin=pin([x.p.root,'closed',x.e.events]);
  }
  const p=buffers.p??enc(x.p), j=buffers.j??enc(x.j), e=buffers.e??enc(x.e);
  record(dir,'P.json',p); record(dir,'J.json',j); record(dir,'E.json',e);
  record(dir,'PPIN',(stale==='prior'?x.ppin:B(p))+'\n');
  record(dir,'JPIN',(stale==='journal'?x.jpin:B(j))+'\n');
  receipt(name,x,fields,stage,buffers);
};
const first=(x,kind)=>x.e.events.findIndex(e=>e.kind===kind);
const omit=(x,kind)=>x.e.events.splice(first(x,kind),1)[0];
control('missing-close',x=>{
  x.j.closed_pin=null; return {keep:true,fields:{reason:'open'}};
});
control('truncated',x=>{
  x.e.events.pop(); return {keep:true,fields:{reason:'close_mismatch'}};
});
control('truncated-reclosed',x=>{
  x.e.events.pop(); return {fields:{reason:'incomplete'}};
});
control('delivery-after-report',x=>{
  const delivery=omit(x,'delivery');
  const event=x.e.events.findIndex(t=>t.kind==='report' && t.key===delivery.key);
  x.e.events.splice(event+1,0,delivery);
  return {fields:{reason:'delivery_unfixed',event}};
});
control('undelivered',x=>{
  const delivery=omit(x,'delivery');
  const event=x.e.events.findIndex(t=>t.kind==='report' && t.key===delivery.key);
  return {fields:{reason:'delivery_unfixed',event}};
});
for (const k of ['destination','exec']) control('unbound-'+k,x=>{
  const event=first(x,'delivery');
  delete x.e.events[event][k];
  return {fields:{reason:'delivery_unfixed',event}};
});
control('null-destination',x=>{
  x.e.events[first(x,'delivery')].destination=null;
  return {fields:{reason:'malformed'}};
},'evidence');
control('arrival-key',x=>{
  const event=first(x,'delivery'), d=x.e.events[event];
  d.destination=x.keys.find(k=>k!==d.key);
  return {fields:{reason:'wrong_delivery',event}};
});
control('late-redelivery',x=>{
  x.e.events.push(clone(x.e.events[first(x,'delivery')]));
  return {fields:{}};
});
control('other-execution',x=>{
  const event=first(x,'delivery');
  x.e.events[event].exec+='-other';
  return {fields:{reason:'wrong_delivery',event}};
});
control('execution-id',x=>{
  const [a,b]=x.e.events.filter(t=>t.kind==='start');
  b.exec=a.exec;
  return {fields:{reason:'execution_id',event:b.sequence}};
});
control('order',x=>{
  const event=first(x,'done'), a=x.e.events;
  [a[event],a[event+1]]=[a[event+1],a[event]];
  return {fields:{reason:'order',event}};
});
control('changed-tap',x=>{
  x.e.submitted[0].tap.bytes[0]^=1;
  return {fields:{reason:'submitted_mismatch',slot:0}};
});
control('relabel-receipt',x=>{
  x.j.receipts.reverse();
  return {fields:{reason:'receipt_mismatch',slot:0}};
});
control('different-prior',x=>{
  x.p.slots[0].ticket+='-new';
  x.keys=x.p.slots.map((s,i)=>pin([x.p.root,i,s]));
  return {fields:{reason:'prior_mismatch'}};
},'journal');
control('stale-ppin',x=>{
  x.p.cost++; return {stale:'prior',fields:{reason:'approval_mismatch'}};
},'prior');
control('stale-jpin',x=>{
  x.j.receipts[1].charged++; return {stale:'journal',fields:{reason:'approval_mismatch'}};
},'journal');
control('duplicate',x=>{
  const s=JSON.stringify(x.e).replace('"sequence":0,','"sequence":0,"sequence":0,');
  assert.notEqual(s,JSON.stringify(x.e));
  return {buffers:{e:Buffer.from(s)},fields:{reason:'malformed'}};
},'evidence');
record(out,'expected.json',enc(manifest));
console.log(JSON.stringify({cases:Object.keys(manifest).length,legacy:original.legacy,
                            source:'GST 09e4a6d9 synthetic hosts'}));
