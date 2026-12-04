// The native timed host determines which event can happen and when. A
// supplied conditional row chooses a joint guard reset/queued-delivery
// outcome; it never adds a wake or chooses a non-urgent event.
import {Budget,Unsupported,parse,show,zero,rat,cmp,add,sub,flow,satisfies,counted} from '../interruptible-hybrid/source.mjs';
import {readBoundary,entries,advance,menu,stable,digest,same,need,exact} from '../timed-open-capabilities/race.mjs';
export const FORMAT='joint-stochastic-interruptible-v1';
export const PROGRAM='addressed-timed-handler/v1';
export const one=rat(1n);
export const key=stable;
const own=(x,k)=>Object.hasOwn(x,k);
export const positive=p=>cmp(p,zero)>0;
export const total=ps=>ps.reduce(add,zero);
const nat=x=>Number.isSafeInteger(x)&&x>=0;
export const meter=o=>counted(o?.budget??1_000_000).tick;
export const cap=(fn,failure='stochastic-timed-unresolved')=>{
 try{return fn();}catch(e){
   return {status:e instanceof Budget||e instanceof Unsupported?'stochastic-timed-unresolved':failure,reason:e.message};
 }
};
function probability(x){
 const p=parse(x,'probability');
 need(cmp(p,zero)>=0&&cmp(p,one)<=0,'probability outside [0,1]');
 return p;
}
export function validateProgram(ctx,role,p){
 const host=ctx.host[role],cs=[...host.start,...Object.values(host.reports).flat()];
 const idx=i=>nat(i)&&i<p.rows.length;
 need(exact(p,['format','role','initial','rows'])&&p.format===PROGRAM&&p.role===role&&
    Array.isArray(p.rows)&&p.rows.length>0&&idx(p.initial),'bad addressed program');
 for(const r of p.rows)need(exact(r,['act','on'])&&cs.some(a=>same(a,r.act))&&
    r.on&&typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(idx),'bad addressed program instruction');
}
export function read(job){
 need(exact(job,['format','native','lower','chance','mission'])&&job.format===FORMAT,'expected joint timed law and supplied addressed plant');
 const ctx=readBoundary(job.native),{j}=ctx;
 need(j.orders.length===1,'profile requires a supplied single priority order, not an unweighted scheduler choice');
 validateProgram(ctx,'provider',job.lower);
 const chance=job.chance;
 need(exact(chance,['initial','rows'])&&Array.isArray(chance.initial)&&chance.initial.length===j.initial.length&&
    Array.isArray(chance.rows),'initial mass must align with fully stated native entry atoms');
 const initialMass=Array.from(chance.initial,probability),rows=new Map();
 need(cmp(total(initialMass),one)===0,'initial probability mass is not one');
 const mode=q=>typeof q==='string'&&own(j.modes,q);
 for(const row of chance.rows){
   need(exact(row,['mode','atoms'])&&mode(row.mode)&&!rows.has(row.mode)&&Array.isArray(row.atoms)&&row.atoms.length,'invalid conditional guard row');
   const atoms=new Map();
   for(const a of row.atoms){
     need(exact(a,['to','delivery','p'])&&mode(a.to),'invalid joint guard atom');
     let d=null;
     if(a.delivery!==null){
       need(Array.isArray(a.delivery)&&a.delivery.length===2&&own(j.routes,a.delivery[0]),'unknown queued report');
       const [label,x]=a.delivery,dt=parse(x);
       need(cmp(dt,zero)>=0,'negative delivery time');
       d=[label,show(dt)];
     }
     const k=key([a.to,d]);need(!atoms.has(k),'duplicate joint guard outcome');
     atoms.set(k,probability(a.p));
   }
   need(cmp(total([...atoms.values()]),one)===0,'conditional joint probability mass is not one');
   rows.set(row.mode,atoms);
 }
 const req=job.mission;
 need(exact(req,['modes','predicates','floor'])&&Array.isArray(req.modes)&&req.modes.length&&req.modes.every(mode)&&
    Array.isArray(req.predicates),'expected separate completion predicate and probability floor');
 const tests=req.predicates.map(h=>{
   need(exact(h,['a','b'])&&Array.isArray(h.a)&&h.a.length===ctx.size,'bad completion predicate dimension');
   return {a:h.a.map(x=>parse(x)),b:parse(h.b)};
 });
 const score=s=>req.modes.includes(s.frame.q)&&satisfies(tests,s.frame.y);
 const threshold=probability(req.floor);
 const initial=entries(ctx).flatMap((s,i)=>positive(initialMass[i])?[{s:{n:s,l:job.lower.initial},p:initialMass[i]}]:[]);
 // Safety is classified AFTER probability is attached. Using #1523's
 // early safety refutation as a selector would erase the losing atom.
 const physical={...ctx,j:{...j,invariant:[]}};
 function step({n,l},a=null){
   const act=n.wake==='provider'?job.lower.rows[l].act:a;
   const out=advance(physical,n,act);
   need(out.length>0,'empty native primitive support');
   const observed=out.map(e=>{
     const event=e.token??{at:show(n.frame.now),kind:'refusal',issuer:n.wake,act};
     if(event.kind!=='guard')return {e,event,k:null};
     need(e.next,'missing native guard outcome');
     const f=e.next.frame, old=n.frame.mail.length;
     need(f.mail.length===old||f.mail.length===old+1,'a guard can enqueue at most one packet');
     const d=f.mail.length===old?null:[f.mail[old][0],show(sub(f.mail[old][1],f.now))];
     return {e,event,k:key([f.q,d])};
   });
   const law=observed.every(x=>x.k!==null)?rows.get(n.frame.q):null;
   if(law){
     const signatures=new Set(observed.map(x=>x.k));
     need(signatures.size===observed.length,'joint signature cannot distinguish simultaneous guard outcomes');
     need(law.size===signatures.size&&[...signatures].every(k=>law.has(k)),
       'authored law must account for the entire actual urgent guard support at '+n.frame.q);
   }else need(out.length===1,'unweighted or ambiguous native event; no default distribution');
   return observed.flatMap(({e,event,k})=>{
     const p=law?law.get(k):one;
     if(!positive(p))return []; // Explicit zero in an audited normalized row.
     const fail=reason=>[{bad:reason,event,p}];
     if(e.bad)return fail(e.bad);
     const before=n.frame.y, dt=sub(e.next.frame.now,n.frame.now);
     need(cmp(dt,zero)>=0,'native time moved backwards');
     const pre=flow(before,j.modes[n.frame.q].v,dt);
     if(!satisfies(j.invariant,before)||!satisfies(j.invariant,pre))
       return fail('positive-mass continuous prefix violates the native invariant');
     if(!satisfies(j.invariant,e.next.frame.y))
       return fail('positive-mass native reset violates the invariant');
     if(e.complete)return [{terminal:score(e.next),event,p}];
     let next=l;
     if(e.next.wake==='provider'&&e.next.view!==null){
       const on=job.lower.rows[l].on;
       if(!own(on,e.next.view))return fail('missing actual lower report handler');
       next=on[e.next.view];
     }
     return [{s:{n:e.next,l:next},event,p}];
   });
 }
 return {ctx,initial,threshold,step,menu:s=>menu(ctx,s.n),
   choices:[...new Map([ctx.host.client.start,...Object.values(ctx.host.client.reports)].flat().map(a=>[key(a),a])).values()]};
}
export {digest,stable};
