"use strict";
/*
Timed effectful-prefix experiment. Run with Node: node effectful-cuts.js
No dependencies. All weights are integer, exact after joint aggregation.
P selects a lawful probe at tick 0, before any same-tick report. Its
atomic joint row contains Q's delivery, actual latch grant/address and
physical exit/time. Within a tick, scheduled delivery precedes the latch.
R uses the mode latched at that grant and only then-delivered data.
Synthesis maximizes deadline probability under each prefix's fixed law,
then selects the first best prefix. Transport requests the unit deadline
floor and checks a named mode table, not all optimizers. Below-floor
transport does not rule out preserving a lesser optimum or finding a
different valid witness. Probabilities are not worst-world scores.

Prep-first compiles each conditioned continuation with native view
classes and legal-action intersections. Tail-first builds deadline
predicates on physical exit/time before consulting view or legal-mode
rows; it then pulls them back to an open weighted obligation per mode
variable at each actual key. An independent enumerator executes every
allowed observation policy under each available prefix.

Transport is reuse of the selected downstream witness after the target
prefix, not a claim that the prior action or receipt occurrence stayed
the same. The named grade preserves each selected mode along the
supplied actual-history bridge and protects target receipt/authority.
A comparison that redeploys the old observation rule is separately
reported at target-only grade. The source cache of primitive suffix
evidence is cloned from the selected source histories; changed target
laws are always checked, with misses replayed. No target solve is used
by either reuse engine. Counts exclude input/bridge/index formation and
oracle evaluation; they are logical checks/reads, not timings. The
ordinal native seed alignment is supplied as part of this finite input,
not inferred from report labels or probabilities.
*/
const assert=(x,s)=>{if(!x)throw Error(s);};
const add=(o,k,n=1)=>{o[k]=(o[k]||0)+n;};
const sum=(a,f)=>a.reduce((t,x)=>t+f(x),0);
const canon=x=>JSON.stringify(x);
const key=h=>canon([h.address,h.latch,h.arrives<=h.latch?h.report:null]);
const sig=h=>canon([h.port,h.stop]);
const ID=(p,seed)=>[p,seed].join("/");
const example={
 name:"intervention", deadline:4, delay:[[1,5],[5,1],[2,2]],
 prefixes:[
  ["base",false,false,false],
  ["view-only",true,false,false],
  ["law-only",false,true,false],
  ["both",true,true,false],
  ["cancel",false,true,true]
 ].map(([id,late,law,swap])=>({id,events:[0,1].map(seed=>({
  seed,id:ID(id,seed),receipt:ID(id,"receipt-"+seed),address:"install",
  latch:1, arrives:late?2:(swap?1:0),report:swap?1-seed:seed,
  port:law?1-seed:seed,stop:law?2:1,w:seed?3:1,legal:[0,1,2]
 }))}))
};
const prefix=(w,id)=>w.prefixes.find(x=>x.id===id);

function scoreCache(w,init=new Map(),c={}) {
 return {
  records:new Map(init),
  query(h,m){
   add(c,"suffix_reads");
   const k=canon([h.port,h.stop,m]);
   if(!this.records.has(k)){
    add(c,"primitive_replays");
    this.records.set(k,Object.freeze({physical:sig(h),mode:m,
      timely:h.stop+w.delay[m][h.port]<=w.deadline}));
   }
   return this.records.get(k);
  }
 };
}
function sortedRows(table){
 return [...table].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
}
function result(a,table,n){
 return {prefix:a.id,rows:sortedRows(table),win:n,mass:sum(a.events,h=>h.w)};
}
function better(r,b){
 return !b || r.win*b.mass>b.win*r.mass;
}
function forward(w,c){
 const suffix=scoreCache(w,new Map(),c), roots=[];
 for(const a of w.prefixes){
  const conditional=new Map();
  for(const h of a.events){
   add(c,"conditioned_atoms");
   const k=key(h);
   if(!conditional.has(k))conditional.set(k,{hist:[],mass:0});
   const cell=conditional.get(k);
   cell.hist.push(h);cell.mass+=h.w;
  }
  const table=new Map();let win=0;
  for(const [k,{hist,mass}] of conditional){
   let common=new Set(hist[0].legal);
   for(const h of hist)
    common=new Set([...common].filter(m=>h.legal.includes(m)));
   assert(common.size,"fixture provides a fallback");
   let best=null,bestNumerator=-1;
   for(const m of [...common].sort((a,b)=>a-b)){
    // Each conditional probability has denominator mass; compare numerators.
    const joint=sum(hist,h=>suffix.query(h,m).timely?h.w:0);
    assert(joint<=mass,"conditional numerator larger than mass");
    if(joint>bestNumerator){best=m;bestNumerator=joint;}
   }
   table.set(k,best);win+=bestNumerator;
  }
  roots.push(result(a,table,win));
 }
 return roots;
}
function backward(w,c){
 const suffix=scoreCache(w,new Map(),c), demand=new Map(), roots=[];
 // R is projected to physical-port/time preconditions for all modes,
 // independently of any prefix report or local controller key.
 for(const a of w.prefixes)
  for(const h of a.events)
   if(!demand.has(sig(h)))
    demand.set(sig(h),w.delay.map((_,m)=>suffix.query(h,m).timely));
 for(const a of w.prefixes){
  const open=new Map();
  // Pull back the physical preconditions across Q and then P. Before
  // existential closure retain one variable at each actual grant view.
  for(const h of a.events){
   add(c,"pulled_back_atoms");
   const k=key(h);
   if(!open.has(k))open.set(k,w.delay.map(()=>({possible:true,reward:0})));
   const clauses=open.get(k);
   for(let m=0;m<clauses.length;m++){
    const row=clauses[m];
    if(!h.legal.includes(m))row.possible=false;
    if(demand.get(sig(h))[m])row.reward+=h.w;
   }
  }
  const table=new Map();let win=0;
  for(const [k,scores] of open){
   const ranked=scores.map(({possible,reward},m)=>({possible,reward,m}))
     .filter(x=>x.possible).sort((a,b)=>b.reward-a.reward||a.m-b.m);
   assert(ranked.length,"fixture provides a fallback");
   table.set(k,ranked[0].m);win+=ranked[0].reward;
  }
  roots.push(result(a,table,win));
 }
 return roots;
}

function oracle(w){
 const roots=[];
 for(const a of w.prefixes){
  // Use actual observations and manual atomic replay, no cut evaluators.
  const at=h=>canon([h.address,h.latch,h.arrives>h.latch?null:h.report]);
  const ks=[...new Set(a.events.map(at))].sort();
  let best=null;
  function visit(i,chosen){
   if(i<ks.length){
    for(let m=0;m<w.delay.length;m++){chosen.set(ks[i],m);visit(i+1,chosen);}
    return;
   }
   let n=0;
   for(const h of a.events){
    const m=chosen.get(at(h));
    if(!h.legal.includes(m))return;
    let t=h.stop;
    for(let q=0;q<w.delay[m][h.port];q++)t++;
    if(t<=w.deadline)n+=h.w;
   }
   if(!best||n>best.win)best=result(a,chosen,n);
  }
  visit(0,new Map());roots.push(best);
 }
 return roots;
}
function twoOrders(w){
 const fc={},bc={};
 const a=forward(w,fc),b=backward(w,bc),o=oracle(w);
 assert(canon(a)===canon(o)&&canon(b)===canon(o),"cut routes disagree");
 return {all:a,root:a.reduce((b,r)=>better(r,b)?r:b,null),fc,bc};
}

function policyOf(r){return new Map(r.rows);}
function prepareProofs(w,s,table){
 // Archive only certs that the selected source witness actually used.
 const c={},cache=scoreCache(w,new Map(),c);
 for(const h of s.events)cache.query(h,table.get(key(h)));
 return cache.records;
}
function correspondence(s,t) {
 // Source supplies a common persistent seed and the named counterpart
 // occurring under each prefix. Do not infer this bridge from marginals.
 return t.events.map(h=>{
  const g=s.events.find(q=>q.seed===h.seed);
  return {target:h.id,source:g.id,targetReceipt:h.receipt,sourceReceipt:g.receipt};
 });
}
function compareLips(choice,certificate,c){
 add(c,"join_checks");
 return canon(choice)===canon(certificate);
}
function pasteCells(chooser,tail,c){
 assert(chooser.side==="choice"&&tail.side==="deadline","wrong cell order");
 return compareLips(chooser.right,tail.left,c)?tail.cert:null;
}
function transport(w,s,t,old,baseCache,refs,engine,reuseRule=false){
 const c={},cache=scoreCache(w,baseCache,c),out=new Map(),used=new Set(),
   si=new Map(s.events.map(h=>[h.id,h])),ti=new Map(t.events.map(h=>[h.id,h]));
 let conflict=false,illegal=false,receiptFailure=false,n=0,changed=0,changedView=0,
     differentBehavior=false;
 const marks=[];
 for(const r of refs){
  add(c,"history_lookups",2);
  const g=si.get(r.source),h=ti.get(r.target);
  if(!g||!h||g.seed!==h.seed||used.has(h.id)||g.receipt!==r.sourceReceipt||
       h.receipt!==r.targetReceipt){receiptFailure=true;continue;}
  used.add(h.id);
  const observed=key(h), oldMode=old.get(key(g));
  if(sig(g)!==sig(h)||g.w!==h.w)changed++;
  if(key(g)!==observed)changedView++;
  // Nominal reuse preserves the chosen native mode at each true counterpart.
  // Rule reuse instead reruns the old code on the target's actual observation.
  const m=reuseRule?old.get(observed):oldMode;
  if(m===undefined){conflict=true;continue;}
  if(m!==oldMode)differentBehavior=true;
  add(c,"authorized_mode_checks");
  if(!h.legal.includes(m))illegal=true;
  const proof=cache.query(h,m);
  // Both engines use the same bridge and all the same typed checks. The
  // pasted variant materializes both local cell boundaries, not another
  // solver. Retain target token, chronology, policy key and actual mode.
  const L=[h.id,h.receipt,observed,m], R=[h.id,r.targetReceipt,key(h),proof.mode];
  let assembled;
  if(engine==="pasted"){
   const choice={side:"choice",right:L}, tail={side:"deadline",left:R,cert:proof};
   add(c,"square_records",2);
   assembled=pasteCells(choice,tail,c);
  }else{
   assert(engine==="indexed","unknown engine");
   assembled=compareLips(L,R,c)?proof:null;
  }
  if(!assembled||assembled.physical!==sig(h)){receiptFailure=true;continue;}
  add(c,"view_descent_checks");
  if(out.has(observed)&&out.get(observed)!==m)conflict=true;
  out.set(observed,m);
  add(c,"conditional_mass_reads");
  if(assembled.timely)n+=h.w;
  marks.push([h.id,h.receipt,h.arrives,m,h.w,assembled.timely]);
 }
 if(used.size!==ti.size)receiptFailure=true;
 const mass=sum(t.events,h=>h.w);
 return {valid:!receiptFailure&&!illegal&&!conflict&&n===mass,
   receiptFailure,illegal,conflict,diagnosticWin:n,mass,
   changedLawAtoms:changed,changedViewAtoms:changedView,differentBehavior,
   marks,c};
}
function both(w,s,t,old,refs,reuseRule=false){
 const seed=prepareProofs(w,s,old);
 const a=transport(w,s,t,old,seed,refs,"indexed",reuseRule);
 const b=transport(w,s,t,old,seed,refs,"pasted",reuseRule);
 const {square_records,...plain}=b.c;
 assert(canon(a)===canon({...b,c:plain}),"mixed/indexed outputs or primitives differ");
 return {a,square_records:square_records||0};
}
function summary({a,square_records}){
 const {marks,...brief}=a;
 return {...brief,square_records};
}

function fixture(){
 const w=example, res=twoOrders(w), src=prefix(w,"base"),
   selected=policyOf(res.all[0]), safe=new Map(res.all[0].rows.map(([k])=>[k,2]));
 console.log(JSON.stringify({fixture:"solve",...res}));
 const checks=[
  ["base-recut","base",selected,false,[true,false,4,0,0]],
  ["view-only","view-only",selected,false,[false,true,4,0,2]],
  ["law-only","law-only",selected,false,[false,false,0,2,0]],
  ["both","both",selected,false,[false,true,0,2,2]],
  ["safe-both","both",safe,false,[true,false,4,2,2]],
  ["cancel-named","cancel",selected,false,[false,false,0,2,2]],
  ["cancel-rule","cancel",selected,true,[true,false,4,2,2]]
 ];
 for(const [label,target,table,rule,expected] of checks){
  const t=prefix(w,target),r=both(w,src,t,table,correspondence(src,t),rule);
  const {valid,conflict,diagnosticWin,changedLawAtoms,changedViewAtoms}=r.a;
  assert(canon([valid,conflict,diagnosticWin,changedLawAtoms,changedViewAtoms])===
   canon(expected),label);
  if(label==="cancel-rule")assert(r.a.differentBehavior,"rule did not change mode");
  console.log(JSON.stringify({fixture:label,...summary(r)}));
 }
 const t=prefix(w,"both"),wrong=correspondence(src,t);
 wrong[0]={...wrong[0],targetReceipt:wrong[1].targetReceipt};
 const bad=both(w,src,t,safe,wrong);
 assert(bad.a.receiptFailure&&!bad.a.valid,"lost receipt lineage");
 console.log(JSON.stringify({fixture:"wrong-receipt",...summary(bad)}));
}

function sweep(){
 // Exhaustive small family of unequal/uneven masses, per-action views,
 // variable legal masks and suffix rows. All retain a legal fallback,
 // but its success probability and its optimality are not forced.
 let count=0, viewFail=0, lawFail=0, bothFail=0, passed=0, sameTargetOpt=0;
 const work={};
 for(const weight of [[1,1],[1,3],[3,1]])
 for(const legalBits of [0,1,2,3])
 for(const safeDelay of [1,2,5])
 for(const altPort of [0,1,2])
 for(const lag of [0,1]){
  const w={name:"sweep"+count,deadline:4,
   delay:[[1,5],[5,1],[safeDelay,safeDelay]],prefixes:[]};
  for(const p of example.prefixes.slice(0,4)){
   w.prefixes.push({id:p.id,events:p.events.map((h,i)=>({...h,w:weight[i],
    legal:[2,...(legalBits&1?[0]:[]),...(legalBits&2?[1]:[])],
    port:p.id.includes("law")||p.id==="both"?(altPort===2?1-i:altPort):i,
    arrives:p.id==="view-only"||p.id==="both"?2:lag
   }))});
  }
  const rr=twoOrders(w), s=prefix(w,"base"), t=prefix(w,"both");
  const reuse=both(w,s,t,policyOf(rr.all[0]),correspondence(s,t)).a;
  // When descent and legality pass, independent target replay must see
  // the same transported winnings, not just agree on a decision scalar.
  if(!reuse.conflict&&!reuse.illegal&&!reuse.receiptFailure){
   let scored=0;
   const map=new Map(reuse.marks.map(([e,, ,m])=>[e,m]));
   for(const h of t.events)
    if(h.stop+w.delay[map.get(h.id)][h.port]<=w.deadline)scored+=h.w;
   assert(scored===reuse.diagnosticWin,"independent transport replay");
   const localOpt=rr.all.find(x=>x.prefix===t.id);
   if(scored*localOpt.mass===localOpt.win*reuse.mass)sameTargetOpt++;
  }
  if(reuse.valid)passed++;
  if(reuse.conflict)viewFail++;
  if(reuse.diagnosticWin<reuse.mass){
   lawFail++;
   if(reuse.conflict)bothFail++;
  }
  for(const [k,v] of Object.entries(reuse.c))add(work,k,v);
  count++;
 }
 console.log(JSON.stringify({sweep:{count,passed,viewFail,lawFail,bothFail,sameTargetOpt,work}}));
}
fixture();
sweep();
