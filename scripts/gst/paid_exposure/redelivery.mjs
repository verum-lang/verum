// Save a private copy of the exact GST 720df8e6 controlled experiment.
// No verifier is executed here. Only NEW_OUTPUT is written.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,realpathSync,writeFileSync} from 'node:fs';
import {dirname,resolve,sep} from 'node:path';
import {pathToFileURL} from 'node:url';
assert.equal(process.argv.length,6,
          'node redelivery.mjs identity-redelivery.json NEW_OUTPUT /path/to/blake3.js GST_720df8e6');
const [identity,destination,modulePath,checkout]=process.argv.slice(2);
const {blake3}=await import(pathToFileURL(resolve(modulePath)).href);
const header=JSON.parse(readFileSync(identity,'utf8'));
assert.equal(header.profile,'verum-paid-redelivery/1');
assert.match(header.checker,/^[a-f0-9]{64}$/);
const H=b=>createHash('sha256').update(b).digest('hex');
const enc=x=>Buffer.from(JSON.stringify(x));
const pin=x=>H(enc(x));
const B=b=>Buffer.from(blake3(b)).toString('hex');
const save=(dir,name,b)=>writeFileSync(resolve(dir,name),b,{flag:'wx'});
const gst=realpathSync(checkout),out=resolve(destination);
const parent=realpathSync(dirname(out));
assert.ok(parent!==gst && !parent.startsWith(gst+sep),'NEW_OUTPUT must be outside GST');
const base=resolve(gst,'docs/verification/integration');
function checked(name,digest) {
  const b=readFileSync(resolve(base,name));
  assert.equal(H(b),digest,name);
  return b.toString('utf8');
}
const source=checked('paid-redelivery.test.mjs','03e0ad79ef118c16c49e459228b7aa920800f75a40faafb66c6b26d9468a9846');
checked('observation-binding.mjs','e958442bb22a98602939a977f597c905b7b65f3c0acad7d61b653eeab55cc19a');
const start="test('same two paid attempts, source redelivery into the other slot versus two executions', async () => {";
assert.ok(source.includes(start) && source.trimEnd().endsWith('});'));
const instrumented=source.trimEnd().slice(0,-3)
  .replace(start,'export { priorBytes, plan, root };\nexport async function captureBoth() {')
  .replace(/from '(\.[^']+)'/g,(_,file)=>'from '+JSON.stringify(pathToFileURL(resolve(base,file)).href))
  + '\n return { two, one };\n}\n';
mkdirSync(out);
save(out,'controlled.mjs',instrumented);
const {plan,root,priorBytes,captureBoth}=await import(pathToFileURL(resolve(out,'controlled.mjs')).href);
assert.equal(root,pin(plan));
const P=enc(priorBytes),pHash=H(P),ppin=B(P);
assert.equal(pHash,plan.attemptPrior);
assert.equal(pHash,'60e61a6a35d01ca309467bba71f78da833de819b6d3fe64232b3d7b2f82cc97f');
const keys=plan.slots.map((s,i)=>pin([root,i,s]));
// Retain the exact plan and P before the channel starts.
save(out,'PLAN.json',enc(plan));save(out,'ROOT',root+'\n');
save(out,'P.json',P);save(out,'PPIN',ppin+'\n');
const {two,one}=await captureBoth();
assert.deepEqual([two.writes,one.writes],[2,1]);
assert.deepEqual(two.bundle,one.bundle);
assert.deepEqual(two.registrar,one.registrar);
assert.deepEqual(two.receiver,one.receiver);
assert.deepEqual(two.log.slice(0,10),one.log.slice(0,10));
assert.deepEqual([two.log[10].kind,one.log[10].kind],['start','delivery']);
assert.deepEqual([two.external.status,one.external.status],['no-increment','wrong-delivery']);
const E=enc(two.receiver),ehash=H(E);
assert.equal(ehash,'f60cb41d0ac127a869f6324a58b06e6d61250b252aae38063ad33e8bde907b38');
save(out,'E.json',E);
const submitted=two.bundle.submitted.map(({key,execution,tap})=>({key,execution,tap}));
const manifest={};
const fixed={...header,decision:null,transfer:null,payment:'not_checked',execution:'not_checked',
             projection:'not_checked',root,prior_blake3:ppin,prior_sha256:pHash};
const copy=x=>JSON.parse(JSON.stringify(x));
function scenario(label,source,fields={},options={}){
  const dir=resolve(out,label);mkdirSync(dir);
  const events=copy(source.log);
  if (options.change) options.change(events);
  if (!options.keepOrdinals) events.forEach((t,i)=>{t.sequence=i;});
  const closed_pin=options.open?null:pin([root,'closed',options.keepClose?source.log:events]);
  const j=copy({...header,root,prior_blake3:ppin,receiver_sha256:ehash,closed_pin,
                receipts:source.registrar.receipts,submitted,events});
  if(options.record)options.record(j);
  const receiver=copy(source.receiver);
  if(options.receiver)options.receiver(receiver);
  if(options.repin)j.receiver_sha256=pin(receiver);
  const jpin=B(enc(j));
  for(const [name,data] of Object.entries({'PLAN.json':enc(plan),ROOT:root+'\n','P.json':P,
    PPIN:ppin+'\n','J.json':enc(j),JPIN:jpin+'\n','E.json':enc(receiver)}))save(dir,name,data);
  const freeze={rc:0,expected:{...fixed,stage:'prior',outcome:'frozen',keys}};
  const accepted=!fields.reason;
  const replay={rc:accepted?0:1,expected:{...fixed,stage:options.stage??'verify',
    journal_blake3:jpin,receiver_sha256:pin(receiver),
    ...(accepted?{outcome:'matched',events:events.length,executions:2,
      deliveries:events.filter(t=>t.kind==='delivery').length}:{outcome:'unknown',...fields})}};
  manifest[label]={freeze,replay};
  save(dir,'expected.json',enc(manifest[label]));
  return j;
}
const actual=scenario('two',two);
const reduced=scenario('one',one,{reason:'wrong_delivery',event:10});
for(const k of Object.keys(actual)){
  if(!['closed_pin','events'].includes(k))assert.deepEqual(actual[k],reduced[k]);
}
scenario('two-open',two,{reason:'open'},{open:true});
scenario('one-open',one,{reason:'open'},{open:true});
scenario('retry-same-after-commit',two,{},{change(log){
  log.splice(10,0,copy(log[5]));
}});
scenario('retry-same-before-report',two,{},{change(log){
  log.splice(6,0,copy(log[5]));
}});
scenario('one-receiver-key-only',one,{reason:'wrong_delivery',event:10},{change(log){
  log[10].key=keys[1];
}});
scenario('one-destination-first',one,{reason:'order',event:11},{change(log){
  log[10].destination=keys[0];
}});
scenario('late-second-start',two,{reason:'duplicate_execution',event:16},{change(log){
  log.push({...log[2],exec:'another-source'});
}});
scenario('duplicated-exec-id',two,{reason:'execution_id',event:10},{change(log){
  log[10].exec=log[2].exec;
}});
scenario('unstated-destination',two,{reason:'delivery_unfixed',event:5},{change(log){
  delete log[5].destination;
}});
scenario('unfixed-first',two,{reason:'delivery_unfixed',event:5},{change(log){
  const [d]=log.splice(5,1);log.splice(6,0,d);
}});
scenario('commit-after-reassignment',two,{reason:'wrong_execution',event:15},{change(log){
  log[15].exec=log[2].exec;
}});
scenario('wrong-effect',two,{reason:'wrong_delivery',event:13},{change(log){
  log[13].value=log[5].value;
}});
scenario('omitted-final-commit',two,{reason:'incomplete'},{change(log){log.pop();}});
scenario('stale-close',two,{reason:'close_mismatch'},{keepClose:true,change(log){log.pop();}});
scenario('stale-receiver',two,{reason:'receiver_mismatch'},{stage:'receiver',
  receiver(x){x.claims.reverse();}});
scenario('repinned-receiver',two,{reason:'receiver_mismatch'},{stage:'receiver',repin:true,
  receiver(x){x.events[9].action.id=x.events[4].action.id;}});
scenario('publication-other-slot',two,{reason:'receiver_mismatch'},{stage:'receiver',
  record(j){j.receipts[0].publication=j.receipts[1].publication;}});
scenario('offer-other-slot',two,{reason:'receiver_mismatch'},{stage:'receiver',
  record(j){j.receipts[0].offered=j.receipts[1].offered;}});
scenario('tap',two,{reason:'submitted_mismatch',slot:0},{record(j){
  j.submitted[0].tap.bytes[0]++;
}});
save(out,'expected.json',enc(manifest));
console.log(JSON.stringify({cases:Object.keys(manifest).length,root,prior:pHash,receiver:ehash,
  writes:[two.writes,one.writes],first_difference:10}));
