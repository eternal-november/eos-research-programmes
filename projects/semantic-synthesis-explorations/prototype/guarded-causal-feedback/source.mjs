import {digest} from '../interruptible-hybrid/source.mjs';
import {elaborateSpecification} from '../specification.mjs';

export const FORMAT='guarded-causal-feedback/v1';
export const stateCell=(c,x)=>'s_'+c+'_'+x;
export const delayCell=d=>'r_'+d;
export const key=JSON.stringify;
export const own=(o,k)=>Object.hasOwn(o,k);
const object=o=>o!==null&&typeof o==='object'&&!Array.isArray(o);
const dense=a=>Array.isArray(a)&&Object.keys(a).length===a.length;
const name=s=>typeof s==='string'&&/^[A-Za-z][A-Za-z0-9]{0,39}$/.test(s)&&!['constructor','prototype'].includes(s);
const objKeys=o=>Object.keys(o);
export const exact=(o,names)=>object(o)&&key(objKeys(o).sort())===key(names.slice().sort());
export class Issue extends Error{
 constructor(status,reason){super(reason);this.status=status;}
}
export const require=(b,s,tag='invalid-feedback-source')=>{if(!b)throw new Issue(tag,s);};
const hole=(b,s)=>require(b,s,'unresolved-feedback-law');
export function checked(f){
 try{return f();}catch(e){if(e instanceof Issue)return {status:e.status,reason:e.message};throw e;}
}
export const meter=(max=500_000)=>{
 require(Number.isSafeInteger(max)&&max>0,'invalid numerical analysis limit');
 let n=0;return ()=>require(++n<=max,'finite closure or original check budget exhausted','feedback-analysis-unresolved');
};
const atomType=x=>typeof x==='boolean'?'bool':typeof x==='string'?'text':Number.isSafeInteger(x)&&!Object.is(x,-0)?'int':null;
const integer=s=>typeof s==='string'&&/^(0|-?[1-9][0-9]*)$/.test(s);
const record=(o,where)=>{
 require(object(o)&&objKeys(o).every(name),'invalid named '+where);return Object.entries(o);
};
const positive=(raw,where)=>{
 require(integer(raw)&&BigInt(raw)>0n,'expected positive integer mass in '+where);return BigInt(raw);
};
const qual=(c,p)=>c+'.'+p;

// Shared typed parser only. The topological evaluator and the native
// interpreter do not share evaluation or assembly of plant transitions.
export function readSource(job){
 require(exact(job,['kind','world','initial','specification','target'])&&job.kind===FORMAT,'invalid feedback bundle');
 const W=job.world;
 require(exact(W,['clock','sorts','components','commands','commandInputs','draw','wires','registers','report']),
   'invalid world fields');
 require(W.clock==='one-tick-per-authorized-command','unsupported native clock law','unsupported-feedback-profile');
 const sorts=Object.fromEntries(record(W.sorts,'sorts').map(([k,xs])=>{
   require(dense(xs)&&xs.length>0&&atomType(xs[0])&&xs.every(x=>atomType(x)===atomType(xs[0]))&&
      new Set(xs).size===xs.length,'invalid finite domain '+k);return [k,xs];
 }));
 const known=k=>typeof k==='string'&&own(sorts,k);
 const inhabits=(k,x)=>known(k)&&!Object.is(x,-0)&&sorts[k].includes(x);
 const bool=k=>known(k)&&sorts[k].length===2&&sorts[k].includes(true)&&sorts[k].includes(false);
 const mapSort=(r,kind)=>Object.fromEntries(record(r,kind).map(([k,s])=>{
   require(known(s),'unknown sort at '+kind+'.'+k);return [k,s];
 }));
 const inputSort=mapSort(W.commandInputs,'command inputs'),command=W.commands;
 require(record(command,'commands').length>0,'empty command law');
 function valuation(o,f,label){
   hole(exact(o,objKeys(f)),'missing or misidentified valuation for '+label);
   require(Object.entries(f).every(([k,s])=>inhabits(s,o[k])),'wrong value for '+label);
 }
 for(const [op,a] of Object.entries(command))valuation(a,inputSort,'command.'+op);
 const draw=W.draw;
 require(exact(draw,['scope','fields','atoms'])&&draw.scope==='fresh-joint-per-native-tick',
   'a joint sample with native tick scope must be supplied','unsupported-feedback-profile');
 const noise=mapSort(draw.fields,'joint draw');
 hole(dense(draw.atoms)&&draw.atoms.length>0,'missing whole joint draw law');
 const atoms=draw.atoms.map((row,i)=>{
   require(exact(row,['values','mass']),'bad exact joint atom');
   const {values,mass}=row;
   require(integer(mass)&&BigInt(mass)>=0n,'bad exact joint mass');
   valuation(values,noise,'joint atom '+i);return {values,m:BigInt(mass)};
 });
 require(new Set(atoms.map(a=>key(objKeys(noise).sort().map(k=>a.values[k])))).size===atoms.length,'ambiguous duplicate joint atom');
 const scale=atoms.reduce((s,a)=>s+a.m,0n);require(scale>0n,'empty positive joint support');
 const components=new Map(),outs=new Map(),ins=new Map(),cells={};
 for(const [c,C] of record(W.components,'components')){
   require(exact(C,['states','inputs','outputs','next']),'bad component '+c);
   const state=mapSort(C.states,c+'.state'),input=mapSort(C.inputs,c+'.inputs');
   hole(exact(C.next,objKeys(state)),'missing state-update law for '+c);
   for(const [x,s] of Object.entries(state))cells[stateCell(c,x)]=s;
   for(const [p,s] of Object.entries(input))ins.set(qual(c,p),s);
   for(const [p,d] of record(C.outputs,c+'.outputs')){
     hole(exact(d,['sort','term']),'missing readout law for '+qual(c,p));
     require(known(d.sort),'unknown output sort at '+qual(c,p));
     outs.set(qual(c,p),{...d,c,p});
   }
   components.set(c,{raw:C,state,input});
 }
 require(components.size>0&&outs.size>0,'no component readout laws');
 const regs=new Map(),wires=new Map();
 require(dense(W.registers)&&dense(W.wires),'expected directed wires and delay-register declarations');
 for(const r of W.registers){
   require(exact(r,['id','sort','source'])&&name(r.id)&&known(r.sort)&&!regs.has(r.id),'invalid or duplicate delay register');
   regs.set(r.id,r);cells[delayCell(r.id)]=r.sort;
 }
 function sourceType(src){
   require(dense(src),'explicit signal source is required');
   const [kind,a,b]=src;
   if(kind==='port'&&src.length===3&&name(a)&&name(b)&&outs.has(qual(a,b)))return outs.get(qual(a,b)).sort;
   if(kind==='delay'&&src.length===2&&regs.has(a))return regs.get(a).sort;
   if(kind==='command'&&src.length===2&&own(inputSort,a))return inputSort[a];
   if(kind==='draw'&&src.length===2&&own(noise,a))return noise[a];
   throw new Issue('invalid-feedback-source','untyped, unavailable, or nondirectional signal source');
 }
 for(const w of W.wires){
   require(exact(w,['to','from'])&&dense(w.to)&&w.to.length===2&&w.to.every(name),'invalid signal destination');
   const at=qual(...w.to);require(ins.has(at),'wire destination not an input '+at);
   require(!wires.has(at),'more than one writer for '+at,'ambiguous-feedback-wire');
   require(sourceType(w.from)===ins.get(at),'wire sort mismatch at '+at);wires.set(at,w.from);
 }
 hole(wires.size===ins.size,'unbound input; no default copied cell');
 for(const [id,r] of regs)require(sourceType(r.source)===r.sort,'typed register input differs at '+id);
 require(dense(W.report)&&W.report[0]==='port'&&atomType(sorts[sourceType(W.report)][0])==='text',
   'raw report requires a declared text readout port');
 // A typed term produces a closure only for the lowering. The native
 // comparison evaluates the authored syntax recursively without it.
 function term(t,C,deps){
   require(dense(t)&&typeof t[0]==='string','expected total finite component term');
   const [op,a,b,d]=t,N=n=>t.length===n;
   if(op==='lit'&&N(3)&&inhabits(a,b))return {sort:a,run:()=>b};
   if(op==='old'&&N(2)&&own(C.state,a))return {sort:C.state[a],run:e=>e.old(a)};
   if(op==='in'&&N(2)&&own(C.input,a)){deps.add(a);return {sort:C.input[a],run:e=>e.input(a)};}
   if(op==='not'&&N(2)){
      const u=term(a,C,deps);require(bool(u.sort),'wrong negation sort');
      return {sort:u.sort,run:e=>!u.run(e)};
   }
   if(op==='xor'&&N(3)){
      const u=term(a,C,deps),v=term(b,C,deps);
      require(u.sort===v.sort&&bool(u.sort),'wrong XOR sorts');return {sort:u.sort,run:e=>u.run(e)!==v.run(e)};
   }
   if(op==='eq'&&N(4)){
      const u=term(b,C,deps),v=term(d,C,deps);
      require(u.sort===v.sort&&bool(a),'wrong equality sorts');return {sort:a,run:e=>u.run(e)===v.run(e)};
   }
   if(op==='if'&&N(4)){
      const u=term(a,C,deps),v=term(b,C,deps),w=term(d,C,deps);
      require(bool(u.sort)&&v.sort===w.sort,'wrong tested choice sorts');
      return {sort:v.sort,run:e=>u.run(e)?v.run(e):w.run(e)};
   }
   throw new Issue('invalid-feedback-source','unknown or ill-typed finite term');
 }
 for(const [at,d] of outs){
    const deps=new Set(),u=term(d.term,components.get(d.c),deps);
    require(u.sort===d.sort,'output law sort mismatch at '+at);
    d.run=u.run;d.deps=[...new Set([...deps].map(p=>wires.get(qual(d.c,p)))
       .filter(x=>x[0]==='port').map(x=>qual(x[1],x[2])))];
 }
 for(const [c,C] of components)C.next=Object.fromEntries(Object.entries(C.raw.next).map(([x,t])=>{
   const u=term(t,C,new Set());require(u.sort===C.state[x],'update sort mismatch at '+qual(c,x));return [x,u.run];
 }));
 // Cycle checking validates a structural certificate; it does not guess
 // a fixed point for a possibly solvable instantaneous constraint.
 const marks=new Map();
 function visit(at){
   if(marks.get(at)===2)return;
   require(marks.get(at)!==1,'unqualified zero-delay cycle through '+at,'unresolved-instantaneous-feedback');
   marks.set(at,1);for(const dep of outs.get(at).deps)visit(dep);marks.set(at,2);
 }
 for(const at of outs.keys())visit(at);
 const spec=job.specification;
 require(object(spec)&&exact(spec,['procedure','accept','score','floors',...(own(spec,'invariant')?['invariant']:[])]),
   'expected one original flat specification and supported assertions','unsupported-feedback-profile');
 const proc=spec.procedure;
 require(exact(proc,['op','terms'])&&proc.op==='seq'&&dense(proc.terms)&&proc.terms.length>0,
   'expected a nonempty finite native sequence','unsupported-feedback-profile');
 const menus=proc.terms.map(t=>{
   const actions=exact(t,['op','name'])&&t.op==='act'?[t.name]:exact(t,['op','names'])&&t.op==='choose'?t.names:null;
   require(dense(actions)&&actions.length>0&&new Set(actions).size===actions.length&&actions.every(x=>own(command,x)),
     'invalid native choice/command in the supplied sequence');return actions;
 });
 const stateFields=Object.fromEntries(Object.entries(cells).map(([x,s])=>[x,atomType(sorts[s][0])]));
 const assertions=elaborateSpecification({world:{stateFields},specification:spec});
 if(assertions.status!=='checked')
   throw new Issue(assertions.status==='unresolved'?'unresolved-feedback-law':'invalid-feedback-source',
     assertions.reason??'specification refers to an undeclared physical cell');
 const groups=assertions.input.doctrine.floors.length;
 const root=job.initial;
 hole(dense(root)&&root.length>0,'missing joint initial world law');
 const initial=root.map((a,i)=>{
   hole(object(a)&&own(a,'registers'),'missing initial typed register contents');
   require(exact(a,['local','registers','g','weight'])&&Number.isSafeInteger(a.g)&&a.g>=0&&a.g<groups,
     'invalid initial population atom');
   hole(exact(a.local,[...components.keys()]),'missing joint initial local state');
   for(const [c,C] of components)valuation(a.local[c],C.state,'initial.'+i+'.'+c);
   valuation(a.registers,Object.fromEntries([...regs].map(([id,r])=>[id,r.sort])),'initial registers');
   return {x:Object.fromEntries([...Object.entries(a.local).flatMap(([c,z])=>Object.entries(z).map(([n,v])=>[stateCell(c,n),v])),
      ...Object.entries(a.registers).map(([id,v])=>[delayCell(id),v])]),g:a.g,w:positive(a.weight,'initial')};
 });
 require(new Set(initial.map(x=>x.g)).size===groups,'every required source population must be supplied');
 const tar=job.target;
 require(exact(tar,['ports','delivered'])&&dense(tar.ports),'unsupported native target interface','unsupported-feedback-profile');
 const targetPorts={},addresses=new Set();
 for(const t of tar.ports){
    require(exact(t,['kind','op','address'])&&t.kind==='command'&&own(command,t.op)&&typeof t.address==='string'&&t.address.length>0,
       'invalid directed command port');
    require(!own(targetPorts,t.op)&&!addresses.has(t.address),'ambiguous native command address','unresolved-feedback-law');
    targetPorts[t.op]=t.address;addresses.add(t.address);
 }
 const reportSort=sourceType(W.report),routes=new Map();
 hole(exact(targetPorts,objKeys(command))&&exact(tar.delivered,objKeys(command)),'missing original command or delivery law');
 for(const [op,rules] of Object.entries(tar.delivered)){
   require(dense(rules),'bad target delivery table');const tab=new Map();
   for(const z of rules){
      require(exact(z,['raw','report','delay'])&&inhabits(reportSort,z.raw)&&!tab.has(z.raw)&&
           (typeof z.report==='string'||z.report===null)&&Number.isSafeInteger(z.delay)&&z.delay>=0,
         'ambiguous or invalid delivery on '+op,'unresolved-feedback-law');
      tab.set(z.raw,z);
   }
   hole(tab.size===sorts[reportSort].length,'incomplete raw-report delivery law for '+op);
   routes.set(op,tab);
 }
 return {W,sorts,components,outs,regs,wires,cells,atoms:atoms.filter(a=>a.m>0n),scale,menus,
    assertions:assertions.input,initial,targetPorts,routes};
}
export {digest};
