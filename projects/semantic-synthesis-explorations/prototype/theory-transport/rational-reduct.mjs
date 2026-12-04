import {readRationalJob} from '../rational-feedback-verifier.mjs';
import {linearBudget,project,together,complement,certificateOfEmpty,checkEmptyCertificate} from '../linear-projection.mjs';
import {show,zero} from '../rational.mjs';

const assert=(v,s)=>{if(!v)throw Error(s);};
const names=(tag,n)=>Array.from({length:n},(_,i)=>tag+i);
const rename=(P,from,to)=>P.map(c=>c.map(r=>({a:new Map([...r.a].map(([k,v])=>{const i=from.indexOf(k);assert(i>=0,'unbound affine name');return [to[i],v];})),b:r.b,strict:r.strict})));
const encode=(P,vars)=>P.map(c=>c.map(r=>({coef:vars.map(v=>show(r.a.get(v)??zero)),bound:show(r.b),strict:r.strict})));
const bind=(P,kept,scope)=>{const chosen=kept.map(i=>scope[i]);return {chosen,hidden:scope.filter((_,i)=>!kept.includes(i))};};
function selection(source,kept){
 assert(Array.isArray(kept)&&kept.length>0&&new Set(kept).size===kept.length&&kept.every(i=>Number.isInteger(i)&&i>=0&&i<source.world.state),'invalid retained rational coordinates');
 return kept;
}
// The law constructor is existential direct image. The assertion constructor
// is its right adjoint. Neither gives an executable synthesis method by itself.
function deriveRationalReduct(source,kept){
 const tick=linearBudget(1000000),M=readRationalJob(source,tick);selection(source,kept);
 const target=structuredClone(source);target.world.state=kept.length;
 const I=bind(M.init,kept,M.state[0]);
 target.world.initial=encode(project(M.init,I.hidden,tick),[...I.chosen,...M.report[0]]);
 target.world.steps=[];target.specification.safe=[];
 for(const [t,c] of M.cuts.entries()){
   const cur=bind(c.relation,kept,c.current),next=bind(c.relation,kept,c.nextState);
   const hidden=[...cur.hidden,...next.hidden],frame=[...cur.chosen,...c.argument,...next.chosen,...c.nextReport];
   target.world.steps.push(encode(project(c.relation,hidden,tick),frame));
   target.specification.safe.push(encode(complement(project(complement(c.safe,tick),hidden,tick),tick),frame));
 }
 const last=bind(M.accept,kept,M.state.at(-1));
 target.specification.goal=encode(complement(project(complement(M.accept,tick),last.hidden,tick),tick),last.chosen);
 return target;
}
// Construct obligations from BOTH supplied presentations. This does not call
// deriveRationalReduct, and its certificate checker does no witness search.
function obligations(source,target,kept){
 const tick=linearBudget(1000000),A=readRationalJob(source,tick),B=readRationalJob(target,tick);selection(source,kept);
 assert(B.state[0].length===kept.length&&A.cuts.length===B.cuts.length,'incompatible state or phase signature');
 assert(JSON.stringify(source.target)===JSON.stringify(target.target),'report/action authority or timing changed');
 const tasks=[];
 const check=(name,P,Q)=>tasks.push({name,dnf:together(P,complement(Q,tick),tick)});
 const liftInitial=rename(B.init,[...B.state[0],...B.report[0]],[...kept.map(i=>A.state[0][i]),...A.report[0]]);
 check('initial-direct-image',A.init,liftInitial);
 for(const [t,a] of A.cuts.entries()){
   const b=B.cuts[t],from=[...b.current,...b.argument,...b.nextState,...b.nextReport],
     to=[...kept.map(i=>a.current[i]),...a.argument,...kept.map(i=>a.nextState[i]),...a.nextReport];
   const lifted=rename(b.relation,from,to);
   check('native-outcomes-covered:'+t,a.relation,lifted);
   // A projected transition must not conceal a disabled native command.
   // Existence is computed by the pre-existing exact LRA projector; checking
   // the resulting implication uses independent positive contradiction sums.
   const srcEnabled=project(a.relation,a.outcome,tick),dstEnabled=rename(project(b.relation,b.outcome,tick),
     [...b.current,...b.argument],[...kept.map(i=>a.current[i]),...a.argument]);
   check('native-enablement-reflection:'+t,dstEnabled,srcEnabled);
   check('safety-pullback:'+t,rename(b.safe,from,to),a.safe);
 }
 check('goal-pullback',rename(B.accept,B.state.at(-1),kept.map(i=>A.state.at(-1)[i])),A.accept);
 return tasks;
}
function proveRationalReduct(source,target,kept){
 try{
   const tick=linearBudget(1000000),tasks=obligations(source,target,kept),groups=[];
   for(const task of tasks){const witnesses=[];for(const rows of task.dnf){const w=certificateOfEmpty(rows,tick);if(!w)return {status:'transport-residual',requires:task.name,reason:'no valid comparison: retained coordinates lose a required distinction'};witnesses.push(w);}groups.push({name:task.name,witnesses});}
   return {status:'rational-reduct-proof',groups};
 }catch(e){return {status:'transport-residual',requires:'rational-comparison',reason:e.message};}
}
function checkRationalReduct(source,target,kept,proof){
 try{
   assert(proof?.status==='rational-reduct-proof'&&Array.isArray(proof.groups),'missing rational witness');
   const tasks=obligations(source,target,kept);
   assert(tasks.length===proof.groups.length,'missing transport obligation');
   for(const [i,t] of tasks.entries()){
     const g=proof.groups[i];assert(g.name===t.name&&g.witnesses?.length===t.dnf.length,'wrong transport scope');
     assert(t.dnf.every((r,j)=>checkEmptyCertificate(r,g.witnesses[j])),'invalid contradiction witness for '+t.name);
   }
   return {status:'checked-theory-edge',mode:'sound-positive-only',law:'rational-existential-image/universal-assertion/v1',obligations:tasks.map(t=>t.name)};
 }catch(e){return {status:'rejected-theory-edge',reason:e.message};}
}
export {deriveRationalReduct,proveRationalReduct,checkRationalReduct};
