// Independently evaluated local trajectories with an absolute physical clock.
// No product modes, finite-game transition, belief result, or compiler witness
// is used to compute these edges.
import {add,cmp,div,dot,mul,parse as parseDelay,reset,satisfies,show,sub,zero} from '../interruptible-hybrid/source.mjs';
import {allow,checkCut,digest,exact,need,meter,phase,PROGRAM,read,result,stable,view} from './source.mjs';

export function original(M){
 const initial=M.states.map(c=>({c,at:zero,pos:0,timer:null,actuator:null,mail:[],
   offered:'entry',seen:null,age:M.duties.map(d=>d.age)}));
 const grant=s=>s.offered==='entry'?M.start:M.routes.get(s.offered).grant;
 const event=(s,kind,x={})=>({at:show(s.at),kind,...x});
 const failure=(s,kind,why)=>[{bad:why,event:event(s,kind)}];
 function physicallySafe(s,dt=zero){
   return s.c.every(({q,x},i)=>{
      const C=M.components[i],y=x.map((z,k)=>add(z,mul(C.modes[q].v[k],dt)));
      return satisfies(C.inv,x)&&satisfies(C.inv,y);
   });
 }
 function all(s,a){
   if(!physicallySafe(s))return failure(s,'safety','native portfolio invariant at a cut');
   if(s.offered!==null){
      if(!allow(grant(s),a))return failure(s,'refusal','action not in actual operator grant');
      const past={...s,offered:null,seen:null};
      if(a[0]==='wait')return [{s:past,event:event(s,'wait')}];
      if(a[0]==='cancel')return [{s:{...past,timer:null},event:event(s,'cancel',{effective:s.timer!==null})}];
      if(a[0]==='arm'){
         if(s.timer!==null)return failure(s,'arm','a timer is already live');
         return [{s:{...past,timer:{op:a[1],due:add(s.at,parseDelay(a[2]))}},event:event(s,'arm',{op:a[1],delay:a[2]})}];
      }
      return submit(past,a[1],'dispatch');
   }
   const A=[];
   for(const [i,{q,x}] of s.c.entries()){
      const m=M.components[i].modes[q];
      for(const [k,h] of m.edges.entries()){
         const dist=sub(h.b,dot(h.a,x)),speed=dot(h.a,m.v);
         if(cmp(dist,zero)<=0)A.push({kind:'guard',at:s.at,i,k});
         else if(cmp(speed,zero)>0)A.push({kind:'guard',at:add(s.at,div(dist,speed)),i,k});
      }
   }
   if(s.timer)A.push({kind:'fire',at:s.timer.due});
   if(s.actuator)A.push({kind:'commit',at:s.actuator.due});
   s.mail.forEach((p,i)=>A.push({kind:'deliver',at:p.due,i}));
   if(!A.length)return failure(s,'permanent-quiet','no further native event; service cannot recur');
   const t=A.reduce((b,n)=>cmp(n.at,b)<0?n.at:b,A[0].at),dt=sub(t,s.at);
   need(cmp(dt,zero)>=0,'native event precedes previous cut');
   const f={...s,at:t,c:s.c.map((u,i)=>({...u,x:u.x.map((x,j)=>add(x,mul(M.components[i].modes[u.q].v[j],dt)))})),
     age:s.age.map(v=>v===null?null:add(v,dt))};
   if(!physicallySafe(s,dt))return failure(f,'safety','native portfolio invariant over real flow');
   if(f.age.some((a,j)=>a!==null&&cmp(a,M.duties[j].gap)>0))
     return failure(f,'overdue','native physical recurring service gap exceeded');
   const ties=A.filter(e=>cmp(e.at,t)===0);
   const kinds=new Set(M.orders.map(o=>o.find(k=>ties.some(e=>e.kind===k))));
   return ties.filter(e=>kinds.has(e.kind)).flatMap(e=>{
       if(e.kind==='deliver'){
          const l=f.mail[e.i].label,r=M.routes.get(l),op=r.owner==='client';
          return [{s:{...f,mail:f.mail.filter((_,j)=>j!==e.i),offered:op?l:null,seen:op?view(M,l,t):null},
            event:event(f,'deliver',{label:l,owner:r.owner})}];
       }
       if(e.kind==='fire')return submit({...f,timer:null},f.timer.op,'fire');
       if(e.kind==='commit'&&f.actuator.op==='move'){
          const pos=(f.pos+1)%M.positions.length;
          return deliver({...f,pos,actuator:null},'arrival',event(f,'commit',{op:'move',address:M.ports.move,pos}));
       }
       const auto=e.kind==='guard', j=auto?e.i:M.positions[f.pos],C=M.components[j],u=f.c[j];
       const op=auto?null:f.actuator.op;
       const k=auto?C.modes[u.q].edges[e.k]:C.service[op].cases[u.q];
       if(!k||!auto&&!satisfies(k.require,u.x))return failure(f,'commit','native irrevocable effect fails at commit');
       const y=reset(k.r,u.x),c=f.c.slice();c[j]={q:k.to,x:y};
       const matured=op==='repair'&&satisfies(M.duties[j].require,y)?j:null;
       const age=f.age.slice();if(matured!==null&&age[j]!==null)age[j]=zero;
       const n={...f,c,age,actuator:auto?f.actuator:null};
       if(!physicallySafe(n))return failure(n,'safety','original invariant violated by reset');
       return deliver(n,k.report,event(n,e.kind,{site:C.id,op,...(op?{address:M.ports[op]}:{})}),matured);
   });
 }
 function deliver(s,label,event,service=null){
    if(label===null)return [{s,event,service}];
    return M.routes.get(label).delays.map(d=>({s:d===null?s:{...s,mail:[...s.mail,{label,due:add(s.at,d)}]},event,service}));
 }
 function submit(s,op,kind){
    if(s.actuator!==null)return failure(s,kind,'single operator already occupies the actuator');
    const C=M.components[M.positions[s.pos]], ds=op==='move'?M.legs[s.pos]:C.service[op].latencies;
    const e=event(s,kind,{op,address:M.ports[op]});
    return ds.flatMap(d=>{
       const f={...s,actuator:{op,due:add(s.at,d)}};
       return kind==='fire'?deliver(f,M.alarm,e):[{s:f,event:e}];
    });
 }
 function normalized(s){
    checkCut(M,s.c,s.at,s.mail.length);
    return [s.c,phase(M,s.at),s.pos,
       s.timer&&[s.timer.op,sub(s.timer.due,s.at)],
       s.actuator&&[s.actuator.op,sub(s.actuator.due,s.at)],
       s.mail.map(m=>[m.label,sub(m.due,s.at)]),s.offered,s.seen,s.age];
 }
 return {initial,all,normalized};
}

function validate(M,p){
 need(exact(p,['format','role','initial','rows'])&&p.format===PROGRAM&&p.role==='client'&&
   Array.isArray(p.rows)&&p.rows.length&&Object.keys(p.rows).length===p.rows.length,'not a recurrent operator image');
 const idx=i=>Number.isSafeInteger(i)&&i>=0&&i<p.rows.length;
 need(idx(p.initial)&&p.rows.every(r=>exact(r,['act','on'])&&allow(M.choices,r.act)&&
   r.on!==null&&typeof r.on==='object'&&!Array.isArray(r.on)&&Object.values(r.on).every(idx)),'invalid native instruction image');
}
function nextPc(p,pc,s){
 if(s.seen===null)return pc;
 return Object.hasOwn(p.rows[pc].on,s.seen)?p.rows[pc].on[s.seen]:null;
}
const unfold=(u,end=[])=>{const r=[];while(u){r.push(u.event);u=u.parent;}return r.reverse().concat(end);};
function graph(M,N,p,tick){
 validate(M,p);
 const nodes=[],seen=new Map(),ids=new Set(),byPC=new Set();
 function put(s,pc,path){
    const key=stable([N.normalized(s),pc]);if(seen.has(key))return seen.get(key);
    const id=digest(key);need(!ids.has(id),'native proof identifier collision');ids.add(id);
    const i=nodes.length;seen.set(key,i);nodes.push({id,s,pc,path,edges:[]});return i;
 }
 const entries=[...new Set(N.initial.map(s=>put(s,p.initial,null)))];
 for(let i=0;i<nodes.length;i++){
   const n=nodes[i];tick();
   if(n.s.offered!==null)byPC.add(n.pc);
   for(const x of N.all(n.s,n.s.offered===null?null:p.rows[n.pc].act)){
      tick();
      if(x.bad)return {bad:x.bad,trace:unfold(n.path,[x.event])};
      const pc=nextPc(p,n.pc,x.s);
      if(pc===null)return {bad:'no branch for actual operator report '+x.s.seen,trace:unfold(n.path,[x.event])};
      const j=put(x.s,pc,{parent:n.path,event:x.event});
      const dt=sub(x.s.at,n.s.at);
      n.edges.push({j,service:x.service??null,progress:cmp(dt,zero)>0,dt});
   }
   need(n.edges.length>0,'native semantics produced no maximal continuation');
 }
 return {nodes,entries,used:byPC.size};
}
// On a fixed original executable, a strict rank on the edges that do
// NOT discharge a duty is a finite induction, not a one-tour test.
const skipped=(edge,k,n)=>k===n?!edge.progress:edge.service!==k;
function ranks(G,k,n){
 const out=G.nodes.map(x=>x.edges.filter(e=>skipped(e,k,n)).length);
 const parents=out.map(()=>[]), values=out.map(()=>0),q=[];
 for(const [i,node] of G.nodes.entries()){
    if(!out[i])q.push(i);
    for(const e of node.edges)if(skipped(e,k,n))parents[e.j].push(i);
 }
 for(let k=0;k<q.length;k++){
    const j=q[k];
    for(const i of parents[j]){
       values[i]=Math.max(values[i],values[j]+1);
       if(--out[i]===0)q.push(i);
    }
 }
 return q.length===out.length?{values}:{cycle:[...out.keys()].find(i=>out[i]>0),remaining:out};
}
function recurrenceEvidence(G,M){
 const tables=[];
 for(let k=0;k<=M.duties.length;k++){
    const r=ranks(G,k,M.duties.length);
    if(r.values){tables.push(r.values);continue;}
    const path=[],seen=new Map();let j=r.cycle;
    while(!seen.has(j)){
       seen.set(j,path.length);path.push(j);
       j=G.nodes[j].edges.find(e=>r.remaining[e.j]>0&&skipped(e,k,M.duties.length)).j;
    }
    return {bad:k===M.duties.length?'possible infinite no-time-advance loop':
      'native cycle omits qualifying repair of '+M.components[k].id,
      trace:unfold(G.nodes[j].path),
      cycle:path.slice(seen.get(j)).map(i=>G.nodes[i].id)};
 }
 return {entries:G.entries.map(i=>G.nodes[i].id).sort(),nodes:Object.fromEntries(G.nodes.map((g,i)=>[g.id,tables.map(t=>t[i])]))};
}
function verifyRanks(G,M,w){
 need(exact(w,['entries','nodes'])&&Array.isArray(w.entries)&&
     stable(w.entries)===stable(G.entries.map(i=>G.nodes[i].id).sort())&&
     w.nodes&&typeof w.nodes==='object'&&!Array.isArray(w.nodes)&&Object.keys(w.nodes).length===G.nodes.length,
     'missing original closed invariant or initial coverage');
 const rs=G.nodes.map(g=>w.nodes[g.id]), n=M.duties.length;
 need(rs.every(v=>Array.isArray(v)&&v.length===n+1&&v.every(x=>Number.isSafeInteger(x)&&x>=0)),
     'missing original native rank coordinates');
 for(const [i,g] of G.nodes.entries()) for(const e of g.edges) for(let k=0;k<=n;k++)
   need(!skipped(e,k,n)||rs[i][k]>rs[e.j][k],'rank fails on original undischarge edge for obligation '+k);
}

function exactGaps(G,M,w){
 const max=(a,b)=>cmp(a,b)<0?b:a;
 return Object.fromEntries(M.components.map((c,k)=>{
    const N=G.nodes.length, lo=[...G.nodes.keys()].sort((i,j)=>w.nodes[G.nodes[i].id][k]-w.nodes[G.nodes[j].id][k]);
    const value=Array(N).fill(zero);
    for(const i of lo)for(const e of G.nodes[i].edges){
       const t=e.service===k?e.dt:add(e.dt,value[e.j]);
       value[i]=max(value[i],t);
    }
    const first=G.entries.map(i=>value[i]).reduce(max,zero);
    const between=G.nodes.flatMap(n=>n.edges.filter(e=>e.service===k).map(e=>value[e.j])).reduce(max,zero);
    return [c.id,{first:show(first),firstWithEntryAge:show(add(M.duties[k].age??zero,first)),between:show(between)}];
 }));
}
export function checkOriginal(source,p,w,options){
 return result(()=>{
    const M=read(source),N=original(M),G=graph(M,N,p,meter(options));
    if(G.bad)return {status:'original-recurrent-rejected',reason:G.bad,trace:G.trace};
    if(w===undefined){
       w=recurrenceEvidence(G,M);
       if(w.bad)return {status:'original-recurrent-rejected',reason:w.bad,trace:w.trace,cycle:w.cycle};
    }
    verifyRanks(G,M,w);
    return {status:'original-recurrent-verified',witness:w,cuts:G.nodes.length,
      transitions:G.nodes.reduce((sum,n)=>sum+n.edges.length,0),controllerRows:G.used,gaps:exactGaps(G,M,w)};
 },'original-recurrent-rejected');
}
export function installOriginal(source,p,w,options){
 const checked=checkOriginal(source,p,w,options);
 if(checked.status!=='original-recurrent-verified')return {status:'refused-before-dispatch',checked};
 // Replay/runner denotation is absolute and indefinite. Copy input image on
 // installation so later mutation cannot change the instance that was verified.
 const P=structuredClone(p),M=read(source),N=original(M);
 return {status:'installed',checked,start(i=0){
    let s=N.initial[i],pc=P.initial;need(s,'unadmitted native entry');
    return {next(choice=0){
       const x=N.all(s,s.offered===null?null:P.rows[pc].act)[choice];
       need(x&&!x.bad,'unadmitted native next choice');
       pc=nextPc(P,pc,x.s);need(pc!==null,'checked image lost an actual branch');
       s=x.s;
       return {...x.event,...(x.service===null||x.service===undefined?{}:{qualifying:M.components[x.service].id})};
    }};
 }};
}
