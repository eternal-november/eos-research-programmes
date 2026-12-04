// Constructive knowledge game: Chatterjee--Doyen--Henzinger--Raskin
// (LMCS 3(3:4), 2007), §3.1, Theorem 3.4, specialized to sure reachability
// of an absorbing safe-completion sink. Paper: https://lmcs.episciences.org/1094
// Positions are sets of actual-cut states, not controller trees or known-state
// guards. The predecessor is existential in the *one common* action and
// universal in its next observations (and in all hidden bad prefixes).
import {stable} from "./source.mjs";

export function solveKnowledge(initial,actions,prefix,tick) {
  const nodes=[], ids=new Map();
  function keyOf(xs) {
    const signs=new Map(xs.map(x=>[stable(x),x]));
    const keys=[...signs.keys()].sort();
    return [JSON.stringify(keys),keys.map(k=>signs.get(k))];
  }
  function add(xs) {
    const [key,set]=keyOf(xs);
    if(!ids.has(key)) {ids.set(key,nodes.length);nodes.push({set,edges:[]});}
    return ids.get(key);
  }
  const start=add(initial);
  for(let p=0;p<nodes.length;p++) {
    const n=nodes[p];tick();
    for(const action of actions) {
      tick();
      const next=new Map();
      let rejected=false,good=false;
      for(const s of n.set) {
        const o=prefix(s,action);
        if(o.bad) {rejected=true;break;}
        good ||= o.good;
        for(const [obs,ys] of o.next) {
          if(!next.has(obs))next.set(obs,[]);
          next.get(obs).push(...ys);
        }
      }
      if(!rejected && (good||next.size)) n.edges.push({action,
        on:Object.fromEntries([...next].map(([obs,ys])=>[obs,add(ys)]))});
    }
  }
  // Reverse propagation of the least sure-winning fixed point. No increase
  // in rank is possible within the emitted image on an observed edge.
  const reverse=nodes.map(()=>[]), winning=new Map(), queue=[];
  function mark(i,e){if(!winning.has(i)){winning.set(i,e);queue.push(i);}}
  nodes.forEach((n,i)=>n.edges.forEach(edge=>{
    const children=new Set(Object.values(edge.on));
    const pending={i,edge,remain:children.size};
    if(!children.size)mark(i,edge);
    for(const other of children)reverse[other].push(pending);
  }));
  for(let i=0;i<queue.length;i++) {
    tick();
    for(const p of reverse[queue[i]]) if(--p.remain===0)mark(p.i,p.edge);
  }
  if(!winning.has(start)) return {won:false,count:nodes.length};
  const selected=[start], rowIds=new Map([[start,0]]), rows=[];
  for(let i=0;i<selected.length;i++){
    const e=winning.get(selected[i]), on={};
    for(const [obs,n] of Object.entries(e.on).sort(([a],[b])=>a<b?-1:a>b?1:0)){
      if(!rowIds.has(n)){rowIds.set(n,selected.length);selected.push(n);}
      on[obs]=rowIds.get(n);
    }
    rows.push({act:e.action,on});
  }
  return {won:true,count:nodes.length,rows};
}
