import {checkOpenAssembly,installOpenAssembly,openAssemblyPlantModel} from './open-assembly.mjs';

// Berwanger–Kaiser–Puchala epistemic tracking, specialized to native
// ordered report tiers and all-path terminating reachability. No local
// memory or search horizon is an author parameter.
const profile='framed-static-hierarchy/forced-grants/sure';
const nat=n=>Number.isSafeInteger(n)&&n>0, clone=structuredClone, J=JSON.stringify;
const need=(b,reason,detail={})=>{if(!b)throw Object.assign(Error(reason),{detail});};
const scope=(b,reason,detail={})=>{if(!b)throw Object.assign(Error(reason),{outside:true,detail});};
function group(xs,key){
 const m=new Map();
 for(const x of xs){const k=key(x);if(!m.has(k))m.set(k,[]);m.get(k).push(x);}
 return m;
}
function unique(xs){return [...new Set(xs)].sort((a,b)=>a-b);}

function plantArena(job,{maxPlantStates,maxPlantEdges}){
 const m=openAssemblyPlantModel(job), {ids}=m;
 scope(job.specification.completion==='sure','this solver requires authored sure completion');
 const states=[],idsByKey=new Map(),samples=[],roots=[];
 let transitions=0;
 const intern=c=>{
   const k=m.key(c);
   if(idsByKey.has(k))return idsByKey.get(k);
   need(states.length<maxPlantStates,'plant state analysis budget exhausted');
   const id=states.length;idsByKey.set(k,id);
   states.push({c,closed:m.closed(c),safe:m.invariant(c.x),accept:m.closed(c)&&m.accept(c.x),commands:new Map(m.grants(c).map(i=>[i,new Map()])),events:[]});
   return id;
 };
 const sample=(to,ds,move)=>{const e={to,ds,move};samples.push(e);return e;};
 for(const c of m.initial)roots.push(sample(intern(c),c.initial,{kind:'initial',actor:null}));
 for(let i=0;i<states.length;i++){
   const s=states[i];
   if(s.closed)continue;
   for(const move of m.menu(s.c)){
     const {actor,op}=move;
     const r=m.step(s.c,move);
     need(!r.unresolved,r.unresolved,{operation:op,raw:r.raw,sourceState:i});
     // A disabled granted command is a losing choice, not a missing menu
     // entry. An actually disabled native event is not a legal edge.
     const edges=r.error?null:r.edges.map(e=>{
       need(transitions++<maxPlantEdges,'native outcome analysis budget exhausted');
       return sample(intern(e.to),e.delivered,{kind:move.kind,actor,op});
     });
     if(actor===null){if(edges)s.events.push(...edges);}
     else{
       s.commands.get(actor).set(op,edges);
     }
   }
 }
 return {ids,states,samples,roots,transitions};
}

function orderedViews(g){
 const {ids,states,samples}=g;
 const alph=ids.map(()=>new Set());
 for(const {ds} of samples)ds.forEach((xs,i)=>xs.forEach(x=>alph[i].add(x)));
 const order=ids.map((_,i)=>i).sort((i,j)=>alph[i].size-alph[j].size||i-j);
 const frames=new Map(),privateLabels=new Set();
 for(const {to,ds,move} of samples){
   const lo=ds[order[0]];
   scope(lo.length===1&&ds.every(word=>word.length&&word.at(-1)===lo[0]),
     'a native cut does not deliver an ordered common closing report',
     {deliveries:ds,operation:move.op});
   const frame=lo[0], closed=states[to].closed;
   const prev=frames.get(frame);
   scope(!prev||prev.closed===closed,'the same closing report does not determine native terminality',
     {frame,firstClosed:prev?.closed,closed});
   // Commands are only taken on a grant. Own issue history adds no new
   // information when the public report identifies the issued actor (or
   // no actor). It need not identify the operation or environment event.
   const issued=move.kind==='initial'?undefined:move.actor;
   scope(!prev||issued===undefined||prev.issued===undefined||prev.issued===issued,
     'a closing report does not determine which actor issued a command',{frame,first:prev?.issued,issued});
   frames.set(frame,{closed,issued:issued===undefined?prev?.issued:issued});
   for(let n=0;n<order.length;n++){
     const i=order[n], ci=ds[i];
     for(const x of ci.slice(0,-1))privateLabels.add(x);
     if(n===0)continue;
     const j=order[n-1];
     scope(J(ci.filter(x=>alph[j].has(x)))===J(ds[j]),
       'actor reports are not ordered projections along one static hierarchy',
       {lower:ids[j],upper:ids[i],lowerWord:ds[j],upperWord:ci});
   }
 }
 for(const x of privateLabels)
   scope(!frames.has(x),'a common closing label was also delivered as a nonclosing report',{label:x});
 return order;
}

// One epistemic model per least-informed (common) history. At each
// higher tier retain a set of inequivalent finer classes. At leaves
// retain the whole native support, including protocol and ordered queue.
function track(g,order,{maxTypes,maxPrescriptions,maxEffects}){
 const n=order.length, types=[],typeIds=new Map(),game=new Map(),queue=[];
 let choices=0,effects=0;
 function intern(level,vals){
   const v=unique(vals), k=J([level,v]);
   if(typeIds.has(k))return typeIds.get(k);
   need(types.length<maxTypes,'epistemic type budget exhausted');
   const id=types.length;typeIds.set(k,id);types.push(v);return id;
 }
 function fold(es,level=0){
   const branch=level===n-1?es.map(e=>e.to):
     [...group(es,e=>J([e.old[level+1],e.ds[order[level+1]]])).values()].map(xs=>fold(xs,level+1));
   const t=intern(level,branch);
   for(const e of es)e.next[level]=t;
   return t;
 }
 const input=es=>[...group(es,e=>e.ds[order[0]][0]).values()].map(es=>{
   const to=fold(es);
   if(!game.has(to)){const node={id:to,final:false,actions:[]};game.set(to,node);queue.push(node);}
   return {to,es};
 });
 const initial=input(g.roots.map(e=>({...e,old:[],next:[]})));
 for(let at=0;at<queue.length;at++){
   const node=queue[at],dims=[],leaves=[];
   const visit=(level,path)=>{
     need(effects++<maxEffects,'epistemic effect budget exhausted');
     const t=path.at(-1), actor=order[level];
     const support=level===n-1?types[t]:unique(types[t].flatMap(c=>visit(level+1,[...path,c])));
     // Port set is authored per actor. Any representative grant supplies
     // the same labels, with per-state disabledness checked below.
     const menu=support.map(s=>g.states[s].commands.get(actor)).find(x=>x);
     if(menu)dims.push({k:J(path),ops:[...menu.keys()]});
     if(level===n-1)leaves.push({path,support});
     return support;
   };
   const sup=visit(0,[node.id]);
   node.final=sup.every(s=>g.states[s].closed);
   need(node.final||sup.every(s=>!g.states[s].closed),'mixed terminality in common observation class');
   if(sup.some(s=>!g.states[s].safe||g.states[s].closed&&!g.states[s].accept))continue;
   if(node.final){node.goal=true;continue;}
   if(dims.some(d=>!d.ops.length))continue;
   // This enumerates current *prescriptions* in a finite knowledge game,
   // not tables with a guessed number of private controller states.
   const counts=dims.map(()=>0);
   do{
     need(choices++<maxPrescriptions,'local prescription analysis budget exhausted');
     const commands=new Map(dims.map((d,i)=>[d.k,d.ops[counts[i]]]));
     const es=[];
     let invalid=false;
     for(const {path,support} of leaves){
       const keys=path.map((_,i)=>J(path.slice(0,i+1)));
       for(const s of support){
         need(effects++<maxEffects,'epistemic effect budget exhausted');
         const p=g.states[s],add=edge=>{
           need(effects++<maxEffects,'epistemic effect budget exhausted');
           es.push({...edge,old:path,next:[]});
         };
         const before=es.length;
         for(const [actor,menu] of p.commands){
           const op=commands.get(keys[order.indexOf(actor)]),xs=menu.get(op);
           if(!xs?.length){invalid=true;break;}
           for(const e of xs)add(e);
         }
         if(invalid)break;
         for(const e of p.events)add(e);
         if(es.length===before){invalid=true;break;}
       }
       if(invalid)break;
     }
     if(!invalid){
       if(!es.length)throw Error('empty continuation outside completion');
       node.actions.push({commands,arms:input(es)});
     }
     let i=counts.length-1;
     while(i>=0&&++counts[i]===dims[i].ops.length)counts[i--]=0;
     if(i<0)break;
   }while(true);
 }
 // Least robust attractor: goal is genuinely quiescent and accepted;
 // every original branch of a chosen prescription must descend.
 const win=new Map(),active=[],back=new Map();
 for(const v of queue){
   if(v.goal){win.set(v.id,{rank:0});active.push(v.id);}
   for(const a of v.actions){
     a.wait=new Set(a.arms.map(e=>e.to));
     for(const t of a.wait){if(!back.has(t))back.set(t,[]);back.get(t).push({v,a});}
   }
 }
 for(let i=0;i<active.length;i++){
   const t=active[i];
   for(const {v,a} of back.get(t)??[]){
     a.wait.delete(t);
     if(!a.wait.size&&!win.has(v.id)){
       win.set(v.id,{rank:1+a.arms.reduce((r,e)=>Math.max(r,win.get(e.to).rank),0),action:a});
       active.push(v.id);
     }
   }
 }
 return {game,initial,win,types:types.length,choices,effects};
}

function emit(g,order,tracked){
 const live=new Set(),pending=tracked.initial.map(e=>e.to);
 // Only emit tracker states reachable under the selected winning
 // prescriptions, and only route branches actually used by the law.
 for(let i=0;i<pending.length;i++){
   const id=pending[i];if(live.has(id))continue;
   live.add(id);
   for(const e of tracked.win.get(id).action?.arms??[])pending.push(e.to);
 }
 const counts={};
 const actors=Object.fromEntries(order.map((actor,tier)=>{
   const rows=[],byKey=new Map();
   function memory(key,final=false,command=null){
     const k=J(key);
     if(byKey.has(k))return byKey.get(k);
     const row=rows.length;
     need(row<4096,'winning strategy exceeds the native row capacity',
       {actor:g.ids[actor],limit:4096,obligation:'finite-state-realization'});
     byKey.set(k,row);
     rows.push({final,command,after:command===null?null:row,on:Object.create(null)});
     return row;
   }
   const start=memory(['initial']);
   function add(e,initial){
     const from=e.old.slice(0,tier+1),to=e.next.slice(0,tier+1),word=e.ds[actor];
     const src=initial?start:memory(['cut',from],false,
       tracked.win.get(from[0]).action?.commands.get(J(from))??null);
     const task=tracked.win.get(to[0]),dest=memory(['cut',to],task.rank===0,task.action?.commands.get(J(to))??null);
     let row=src;
     for(let k=0;k<word.length;k++){
       const target=k===word.length-1?dest:memory(['collect',src,word.slice(0,k+1)]);
       const l=word[k], prior=rows[row].on[l];
       need(prior===undefined||prior===target,'nonfunctional actor-local report update');
       rows[row].on[l]=target;row=target;
     }
   }
   for(const b of tracked.initial)for(const e of b.es)add(e,true);
   for(const id of live)for(const b of tracked.win.get(id).action?.arms??[])for(const e of b.es)add(e,false);
   Object.defineProperty(counts,g.ids[actor],{value:rows.length,enumerable:true});
   return [g.ids[actor],{start,rows}];
 }));
 return {image:{kind:'local-controller-assembly/v1',actors},counts};
}

function synthesizeEpistemicOpenAssembly(job,options={}){
 const {maxPlantStates=20000,maxPlantEdges=100000,maxTypes=40000,maxPrescriptions=100000,
   maxEffects=1200000}=options;
 let summary;
 try{
   need([maxPlantStates,maxPlantEdges,maxTypes,maxPrescriptions,maxEffects].every(nat),
     'positive exploration and proof budgets required');
   const snapshot=clone(job),g=plantArena(snapshot,{maxPlantStates,maxPlantEdges}),order=orderedViews(g);
   const tracked=track(g,order,{maxTypes,maxPrescriptions,maxEffects});
   summary={nativeStates:g.states.length,nativeBranches:g.transitions,
     epistemicTypes:tracked.types,commonStates:tracked.game.size,prescriptions:tracked.choices,
     order:order.map(i=>g.ids[i])};
   const bad=tracked.initial.find(b=>!tracked.win.has(b.to));
   if(bad)return {status:'no-policy-in-framed-hierarchy',profile,summary,
     losingInitialClosingReport:bad.es[0].ds[order[0]][0],
     scope:'exact support; authored scheduler; all granted commands answered until announced native quiescence; no fairness; no controller-memory bound'};
   const {image,counts}=emit(g,order,tracked);
   const checked=checkOpenAssembly(snapshot,image,options);
   need(checked.status==='verified-open-assembly','native checker did not validate the emitted image',{checked});
   const installed=installOpenAssembly(snapshot,image,options);
   need(installed.status==='ready','native terminal observability or installation not established',{reason:installed.reason,obligation:installed.obligation});
   return {status:'epistemic-open-assembly-synthesized',profile,image,checked,installation:installed.observability,
     summary:{...summary,localRows:counts,initialKnowledgeRank:tracked.initial.reduce((r,b)=>Math.max(r,tracked.win.get(b.to).rank),0)}};
 }catch(e){
   return {status:e.outside?'outside-framed-hierarchy':'epistemic-open-synthesis-unresolved',
     profile,reason:e.message,...(e.detail?{detail:e.detail}:{}),...(summary?{summary}:{})};
 }
}
export {synthesizeEpistemicOpenAssembly};
