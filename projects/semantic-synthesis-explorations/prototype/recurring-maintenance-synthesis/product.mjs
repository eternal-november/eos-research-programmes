import {add,cmp,rat,satisfies,show,sub,zero,Unsupported} from '../interruptible-hybrid/source.mjs';
import {nativeInitial} from '../interruptible-hybrid/native.mjs';
import {advance} from '../timed-open-capabilities/race.mjs';
import {checkCut,phase,view} from './source.mjs';

// Lazy native product; no lap boundary resets the world or its obligations.
export function recurrentProduct(M){
 const code=(i,qs)=>JSON.stringify([i,...qs]);
 const decode=q=>JSON.parse(q), modes=new Map();
 const embed=(c,a)=>Array.from({length:M.width},(_,j)=>a[j-c.offset]??zero);
 const section=(c,y)=>y.slice(c.offset,c.offset+c.n);
 const vzero=()=>Array(M.width).fill(zero), one=rat(1n);
 function lift(c,r){
   if(r===null)return null;
   const rows=Array.from({length:M.width},(_,j)=>Array.from({length:M.width},(_,k)=>j===k?one:zero)),bias=vzero();
   for(let i=0;i<c.n;i++){rows[c.offset+i]=embed(c,r.rows[i]);bias[c.offset+i]=r.bias[i];}
   return {rows,bias};
 }
 function change(i,qs,j,q){const r=qs.slice();r[j]=q;return code(i,r);}
 function details(name){
   if(modes.has(name))return modes.get(name);
   const [i,...qs]=decode(name);
   const m={v:[],edges:[]};
   for(const [j,C] of M.components.entries()){
      const l=C.modes[qs[j]];
      m.v.push(...l.v);
      for(const e of l.edges)m.edges.push({...e,a:embed(C,e.a),dwell:zero,to:change(i,qs,j,e.to),r:lift(C,e.r)});
   }
   modes.set(name,m);return m;
 }
 const invariant=M.components.flatMap(c=>c.inv.map(h=>({...h,a:embed(c,h.a)})));
 const base={modes:new Proxy(Object.create(null),{get:(_,k)=>details(k)}),invariant,clock:'none',
    initial:M.states.map(r=>({mode:code(0,r.map(u=>u.q)),x:r.flatMap(u=>u.x)})),
    routes:Object.fromEntries([...M.routes].map(([l,r])=>[l,r.delays])),orders:M.orders,alarmReport:M.alarm};
 const owners=new Map([...M.routes].map(([l,r])=>[l,r.owner]));
 const host={client:{start:M.start,reports:{}},provider:{start:[],reports:{}}};
 for(const [l,r] of M.routes)host[r.owner].reports[l]=r.owner==='client'?r.grant:[['wait']];
 const clocks={provider:'none',client:'none'};
 const initial=nativeInitial(base).map(frame=>({frame,wake:'client',report:null,view:null,
   starting:false,timerOwner:null,pendingOwner:null,debt:M.duties.map(d=>d.age)}));
 for(const {frame} of initial)checkCut(M,M.components.map(c=>({x:section(c,frame.y)})),frame.now,0);
 function ctxAt(s){
   const [i,...qs]=decode(s.frame.q), j=M.positions[i], C=M.components[j],q=qs[j];
   const operations={move:{from:[s.frame.q],require:[],to:code((i+1)%M.positions.length,qs),r:null,report:'arrival'}};
   const latencies={move:M.legs[i]};
   for(const op of ['inspect','repair']){
      const k=C.service[op],e=k.cases[q];
      operations[op]=e?{from:[s.frame.q],require:e.require.map(h=>({...h,a:embed(C,h.a)})),
        to:change(i,qs,j,e.to),r:lift(C,e.r),report:e.report}:{from:[],require:[]};
      latencies[op]=k.latencies;
   }
   return {j:{...base,operations,latencies,deadline:add(s.frame.now,M.horizon)},host,owners,clocks,addresses:M.ports};
 }
 // Quotient by a common shift (periodic if the target clock is periodic).
 // All physical coordinates, private modes, outstanding queue, current
 // callback, actuator and timer state, and debt remain. Only zero-dwell entry
 // date is forgotten. No controller row can read any of this bookkeeping.
 function norm(s){
   const f=s.frame,t=phase(M,f.now),shift=sub(f.now,t);
   const relative=z=>z===null?null:[z[0],sub(z[1],shift)];
   return {...s,frame:{...f,now:t,entered:zero,expiry:relative(f.expiry),pending:relative(f.pending),mail:f.mail.map(relative)}};
 }
 function step(s,action){
    const C=ctxAt(s);
    return advance(C,s,s.wake==='provider'?['wait']:action).map(e=>{
       if(e.bad)return {bad:e.token?.kind==='deadline'?'permanent quiet before next service':e.bad,event:e.token};
       const f=e.next.frame,dt=sub(f.now,s.frame.now),t=e.token,sup=decode(s.frame.q);
       const j=t.kind==='commit'&&s.frame.pending[0]==='repair'?M.positions[sup[0]]:null;
       const service=j!==null&&satisfies(M.duties[j].require,section(M.components[j],f.y))?j:null;
       const debt=s.debt.map(a=>a===null?null:add(a,dt));
       if(debt.some((a,i)=>a!==null&&cmp(a,M.duties[i].gap)>0))
          return {bad:'physical recurring service gap exceeded',event:t};
       if(service!==null&&debt[service]!==null)debt[service]=zero;
       try{checkCut(M,M.components.map(c=>({x:section(c,f.y)})),f.now,f.mail.length);}
       catch(err){if(err instanceof Unsupported)return {unknown:err.message};throw err;}
       const next=norm({...e.next,debt,view:e.next.wake==='client'?view(M,e.next.report,f.now):null});
       return {next,service,dt};
    });
 }
 const grant=s=>s.report===null?M.start:M.routes.get(s.report).grant;
 return {initial:initial.map(norm),step,grant,isOffered:s=>s.wake==='client',modes:()=>modes.size};
}
