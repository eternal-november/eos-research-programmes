// Joint stochastic laws on the original recurrent finite first-event support.
// Selectors depend only on equivariant physical fields, not absolute time.
import {cmp,parse,show,sub,Unsupported,Budget} from '../interruptible-hybrid/source.mjs';
import {one,positive,total} from '../stochastic-interruptible-interaction/law.mjs';
import {digest,exact,need,phase,PROGRAM,read as recurrent,stable} from '../recurring-maintenance-synthesis/source.mjs';
import {original} from '../recurring-maintenance-synthesis/original.mjs';
export {one,total,digest,exact,need,PROGRAM,stable};
export const SOURCE='stochastic-recurrent-maintenance/v1';
export const ARTIFACT='checked-stochastic-recurrent/v1';
export const dense=xs=>Array.isArray(xs)&&Object.keys(xs).length===xs.length;
const own=(x,k)=>Object.hasOwn(x,k);
const same=(a,b)=>stable(a)===stable(b);
const obj=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
export function outcome(f,error='invalid-stochastic-recurrent-source'){
 try{return f();}catch(e){return {status:e instanceof Unsupported||e instanceof Budget?'stochastic-recurrent-unresolved':error,reason:e.message};}
}
function probabilities(xs){
 need(dense(xs)&&xs.length>0,'positive finite conditional support required');
 const ps=xs.map(p=>parse(p));
 need(ps.every(positive)&&cmp(total(ps),one)===0,'conditional probability weights must be positive and sum exactly to one');
 return ps;
}
function match(p,x){
 if(!obj(p))return same(p,x);
 return obj(x)&&Object.keys(p).every(k=>own(x,k)&&match(p[k],x[k]));
}
function pattern(p,root){
 need(obj(p)&&Object.keys(p).every(k=>root.includes(k)),'invalid law selector root');
 function checked(x){
    if(x===null||typeof x==='string'||typeof x==='boolean'||Number.isSafeInteger(x))return;
    if(dense(x)){x.forEach(checked);return;}
    need(obj(x)&&Object.getPrototypeOf(x)===Object.prototype,'not a finite literal law selector');Object.values(x).forEach(checked);
 }
 checked(p);return p;
}

export function read(job){
 need(exact(job,['format','native','chance','maxMemory','rateFloors'])&&job.format===SOURCE,'expected exact stochastic recurrent job');
 const M=recurrent(job.native), N=original(M), C=job.chance;
 need(Number.isSafeInteger(job.maxMemory)&&job.maxMemory>0&&job.maxMemory<=8,
    'declare finite deterministic controller memory bound (1–8)');
 need(exact(job.rateFloors,M.components.map(c=>c.id)),'require physical rate floor at every named site');
 const floors=M.components.map(c=>parse(job.rateFloors[c.id]));
 need(floors.every(positive),'rates must be positive; safety is not a probabilistic floor');
 need(exact(C,['initial','rows'])&&dense(C.rows),'need authored joint probabilities');
 const initial=probabilities(C.initial);
 need(initial.length===N.initial.length,'weight every admitted joint initial atom');
 const base=['pos','locals','timer','actuator','mail','phase','offered','view','debt'];
 const rules=C.rows.map((r,i)=>{
    need(exact(r,['when','atoms'])&&dense(r.atoms)&&r.atoms.every(a=>exact(a,['effect','p'])),'ill-formed joint chance row');
    const ps=probabilities(r.atoms.map(a=>a.p));
    return {when:pattern(r.when,['act',...base]),atoms:r.atoms.map((a,j)=>({
       effect:pattern(a.effect,['event','stage','service','dt','after']),p:ps[j]
    })),id:i};
 });
 const state=(s)=>{
    const left=d=>show(sub(d,s.at));
    return {pos:s.pos,locals:Object.fromEntries(s.c.map((u,i)=>[M.components[i].id,{mode:u.q,x:u.x.map(show)}])),
     timer:s.timer&&[s.timer.op,left(s.timer.due)],actuator:s.actuator&&[s.actuator.op,left(s.actuator.due)],
     mail:s.mail.map(m=>[m.label,left(m.due)]),phase:show(phase(M,s.at)),offered:s.offered,view:s.seen,
     debt:s.age.map(x=>x===null?null:show(x))};
 };
 const normalized=s=>N.normalized(s);
 const key=s=>stable(normalized(s));
 const menu=s=>s.offered==='entry'?M.start:M.routes.get(s.offered)?.grant??[];
 function step(s,act){
    const xs=N.all(s,act);
    const bad=xs.find(e=>e.bad);
    // Every admitted support branch must have positive mass. No probability
    // declaration can erase a physical refusal, bad flow, or quiet loss.
    if(bad)return [{bad:bad.bad,event:bad.event}];
    const distinct=new Map();
    for(const e of xs){
       const dt=sub(e.s.at,s.at), r=e.service??null;
       const {at,...ev}=e.event, effect={event:ev.kind,stage:ev,
         service:r===null?null:M.components[r].id,dt:show(dt),after:state(e.s)};
       const k=stable([normalized(e.s),effect]);
       distinct.set(k,{...e,dt,service:r,effect});
    }
    const ys=[...distinct.values()], info={...state(s),act};
    const use=rules.filter(r=>match(r.when,info));
    if(!use.length&&ys.length===1)return [{...ys[0],p:one}];
    if(use.length!==1)throw new Unsupported('need exactly one joint stochastic row for native cut '+stable(info));
    const rule=use[0], used=new Set();
    const out=ys.map(y=>{
       const pairs=rule.atoms.map((a,j)=>[a,j]).filter(([a])=>match(a.effect,y.effect));
       if(pairs.length!==1||used.has(pairs[0][1]))throw new Unsupported('joint row '+rule.id+' is not a bijection onto native outcomes');
       const [a,j]=pairs[0];used.add(j);return {...y,p:a.p};
    });
    if(used.size!==rule.atoms.length||!out.length)throw new Unsupported('joint row '+rule.id+' retains an unmatched atom');
    return out;
 }
 return {M,N,key,normalized,menu,step,floors,maxMemory:job.maxMemory,
    initial:N.initial.map((s,i)=>({s,p:initial[i]}))};
}
