import {counted,stable} from '../interruptible-hybrid/source.mjs';
import {solveKnowledge} from '../interruptible-hybrid/knowledge-game.mjs';
import {readJob,PROGRAM} from './native-tape.mjs';
import {openResidual,progress,finish} from './residual.mjs';
import {checkTemporalOriginal,need,scoped,stamp} from './original.mjs';

function close(m,stack,tick){
 const seen=new Set(),groups=new Map();let good=false;
 while(stack.length){
   tick();const h=stack.pop();
   if(h.bad)return {bad:true};
   if(h.complete){good=true;continue;}
   const {n,q}=h.s,k=stable(h.s);
   if(seen.has(k))continue;seen.add(k);
   if(n.wake==='client'){
     const key=m.external(n);
     if(!groups.has(key))groups.set(key,[]);
     groups.get(key).push(h.s);
   }else stack.push(...next(m,h.s,null));
 }
 return {bad:false,good,next:groups};
}
function next(m,{n,q},a){
 return m.search(n,a).map(h=>{
   if(h.bad)return h;
   const r=progress(m.R,q,h.piece);
   if(r.bad||h.complete&&finish(r,h.piece.t))return {bad:true};
   return {s:{n:h.next,q:r},complete:h.complete};
 });
}
export function compileTemporal(job,{budget=1_000_000,checkBudget=budget}={}){
 return scoped(()=>{
   const m=readJob(job),tick=counted(budget).tick;
   const root=close(m,m.start().map(n=>({s:{n,q:openResidual()}})),tick);
   const losing=()=>({status:'no-policy-in-exact-temporal-profile'});
   if(root.bad)return losing();
   need(!root.good&&root.next.size===1&&root.next.has('start'),'no assured original initial grant in this profile');
   const r=solveKnowledge(root.next.get('start'),m.choices,
       (s,a)=>close(m,next(m,s,a),tick),tick);
   if(!r.won)return {...losing(),knowledgeStates:r.count};
   const program={format:PROGRAM,role:'client',initial:0,rows:r.rows};
   const accepted=checkTemporalOriginal(job,program,{budget:checkBudget});
   if(accepted.status!=='original-temporal-verified')return {status:'candidate-temporal-not-certified',original:accepted};
   return {status:'temporal-compiled',knowledgeStates:r.count,original:accepted,
       artifact:{manifest:stamp(job,program),program}};
 });
}
