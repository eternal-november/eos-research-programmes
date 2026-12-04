import {J,need,group} from './arena.mjs';
const unique=xs=>[...new Set(xs)].sort((a,b)=>a-b);

// Every live common-knowledge component is a star. For a physical actor
// one cut memory comprises its common component and, if at a leaf, its
// retained full-configuration support. No counterfactual view is a label.
export function track(g,o){
 const states=[],by=new Map();
 let choices=0,effects=0;
 const charge=()=>need(effects++<o.maxEffects,'epistemic effect budget exhausted');
 const path=(n,leaf,actor)=>actor===n.center?[n.id]:[n.id,leaf];
 function intern(center,leaves){
   const key=J([center,leaves]);if(by.has(key))return by.get(key);
   need(states.length<o.maxKnowledgeStates,'epistemic state budget exhausted');
   const id=states.length,n={id,center,leaves,actions:[],goal:false};
   by.set(key,n);states.push(n);return n;
 }
 function partition(es){
   // Each edge carries the previous class of each actor AND native word.
   // Connectedness identifies new common knowledge: not a global signal.
   const key=(e,i)=>J([e.old[i],e.ds[i]]);
   const adj=[group(es,e=>key(e,0)),group(es,e=>key(e,1))],unseen=new Set(es),out=[];
   while(unseen.size){
     const seed=unseen.values().next().value,component=[seed],groups=[new Set(),new Set()];unseen.delete(seed);
     for(const e of component)for(const i of [0,1]){
        charge();const k=key(e,i);
        if(groups[i].has(k))continue;groups[i].add(k);
        for(const f of adj[i].get(k))if(unseen.delete(f))component.push(f);
     }
     need(groups[0].size===1||groups[1].size===1,'derived component no longer has nested native information');
     const center=groups[0].size===1?0:1;
     const raw=group(component,e=>key(e,1-center)),descriptors=new Map();
     for(const [k,xs] of raw)descriptors.set(k,unique(xs.map(x=>x.to)));
     const distinct=[...new Map([...descriptors.values()].map(h=>[J(h),h])).keys()].sort();
     const n=intern(center,distinct.map(x=>JSON.parse(x))),index=new Map(distinct.map((x,i)=>[x,i]));
     for(const e of component){
       const leaf=index.get(J(descriptors.get(key(e,1-center))));
       e.mem=[path(n,leaf,0),path(n,leaf,1)];
     }
     out.push({to:n.id,es:component});
   }
   return out;
 }
 const begin=partition(g.roots.map(e=>({...e,old:[null,null]})));
 for(const n of states){
   const all=unique(n.leaves.flat()), dims=[];
   const done=all.every(i=>g.states[i].closed);
   need(done||all.every(i=>!g.states[i].closed),'indistinguishable native terminal and active cuts');
   if(all.some(i=>!g.states[i].good||g.states[i].events.some(e=>!g.states[e.to].good)))continue;
   if(done){n.goal=true;continue;}
   for(const actor of [0,1]){
     const local=actor===n.center?[[path(n,0,actor),all]]:n.leaves.map((xs,j)=>[path(n,j,actor),xs]);
     for(const [memory,support] of local){
       charge();const menus=support.map(i=>g.states[i].menus.get(actor)).filter(Boolean);
       if(menus.length)dims.push({memory,ops:[...menus[0].keys()].filter(a=>menus.every(m=>m.get(a)?.length&&m.get(a).every(e=>g.states[e.to].good)))});
     }
   }
   if(dims.some(d=>d.ops.length===0))continue;
   for(const vector of selections(dims.map(d=>d.ops))){
     need(choices++<o.maxPrescriptions,'epistemic prescription budget exhausted');
     // Center and leaf memories have disjoint length; one actor owns each.
     const commands=new Map(dims.map((d,i)=>[J(d.memory),vector[i]]));
     const es=[];let dead=false;
     for(const [j,leaf] of n.leaves.entries()){
       const old=[path(n,j,0),path(n,j,1)];
       for(const id of leaf){
         charge();const s=g.states[id],before=es.length;
         const push=e=>{charge();es.push({...e,old});};
         for(const [actor,menu] of s.menus)for(const e of menu.get(commands.get(J(old[actor])))??[])push(e);
         for(const e of s.events)push(e);
         if(es.length===before){dead=true;break;}
       }
       if(dead)break;
     }
     if(!dead)n.actions.push({commands,arms:partition(es)});
   }
 }
 const wins=new Map(),agenda=[],byNext=new Map();
 for(const s of states){
   if(s.goal){wins.set(s.id,{rank:0});agenda.push(s.id);}
   for(const a of s.actions){
     const remaining=new Set(a.arms.map(e=>e.to));
     for(const i of remaining){
       if(!byNext.has(i))byNext.set(i,[]);
       byNext.get(i).push({from:s.id,a,remaining});
     }
   }
 }
 for(const i of agenda)for(const {from,a,remaining} of byNext.get(i)??[]){
   remaining.delete(i);
   if(!remaining.size&&!wins.has(from)){
     const rank=1+Math.max(...a.arms.map(e=>wins.get(e.to).rank));
     wins.set(from,{rank,a});agenda.push(from);
   }
 }
 return {states,wins,begin,choices,effects};
}
function* selections(dims){
 const p=Array(dims.length).fill(0);
 for(;;){
   yield dims.map((xs,i)=>xs[p[i]]);
   let i=p.length-1;while(i>=0&&++p[i]===dims[i].length){p[i]=0;i--;}
   if(i<0)return;
 }
}

export function emit(g,k,o){
 const todo=k.begin.map(x=>x.to), live=new Set(), handoffs=new Set();
 for(const i of todo){
    if(live.has(i))continue;live.add(i);
    const a=k.states[i];
    for(const arm of k.wins.get(i).a?.arms??[]){
      const b=k.states[arm.to];todo.push(b.id);
      if(a.leaves.length>1&&b.leaves.length>1&&a.center!==b.center)handoffs.add((1-a.center)+'>'+String(1-b.center));
    }
 }
 const actors=Object.fromEntries(g.ids.map((id,i)=>{
    const rows=[],by=new Map();
    function make(tag,command=null,final=false){
      const key=J(tag);
      if(by.has(key))return by.get(key);
      need(rows.length<o.maxControllerRows&&rows.length<4096,'derived strategy exceeds realized native row cap',{actor:id});
      const row=rows.length;by.set(key,row);
      rows.push({command,final,after:command===null?null:row,on:Object.create(null)});
      return row;
    }
    function memory(p){
      const win=k.wins.get(p[0]);
      need(win,'cannot encode losing local memory');
      return make(['cut',p],win.a?.commands.get(J(p))??null,win.rank===0);
    }
    const start=make(['start']);
    function add(e,isStart){
      const from=isStart?start:memory(e.old[i]),to=memory(e.mem[i]),xs=e.ds[i];
      let p=from;
      for(const [j,x] of xs.entries()){
        const q=j===xs.length-1?to:make(['partial',from,xs.slice(0,j+1)]);
        const u=rows[p].on[x];need(u===undefined||u===q,'local transducer would need a peer or proof report',{actor:id,label:x});
        rows[p].on[x]=q;p=q;
      }
    }
    for(const arm of k.begin)for(const e of arm.es)add(e,true);
    for(const i of live)for(const arm of k.wins.get(i).a?.arms??[])for(const e of arm.es)add(e,false);
    return [id,{start,rows}];
 }));
 return {image:{kind:'local-controller-assembly/v1',actors},
   handoffs:[...handoffs].map(s=>s.split('>').map(i=>g.ids[+i])),localRows:Object.fromEntries(g.ids.map(x=>[x,actors[x].rows.length]))};
}
