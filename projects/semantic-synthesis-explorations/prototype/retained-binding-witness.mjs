import {createHash} from 'node:crypto';

const format='retained-register-binding-forest/v1',conflictFormat='retained-register-conflict/v1';
const rec=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const exact=(x,ks)=>rec(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const name=x=>typeof x==='string'&&x.length>0&&x.length<=256;
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const clone=structuredClone,J=JSON.stringify;
const stamp=x=>createHash('sha256').update(J(x)).digest('hex');
function expect(ok,reason,status='invalid-retained-binding-source'){
 if(!ok)throw Object.assign(Error(reason),{status});
}
const check=(ok,reason)=>expect(ok,reason,'invalid-retained-binding-witness');
const caught=(e,status='retained-binding-unresolved')=>({status:e.status??status,reason:e.message});

// Independent source meaning:
// each named occurrence has exactly one register value, each authored
// equality preserves that identity, and each anchor fixes its exact
// cell. Quantity/shape checks never create equality facts.
function sourceOf(world){
 expect(rec(world),'expected a world description');
 const present=Object.hasOwn(world,'registerBindings');
 if(!present)return {world,sites:new Map(),anchors:new Map(),edges:[],present:false};
 const b=world.registerBindings;
 expect(exact(b,['slots','anchors','equalities'])&&rec(b.slots)&&rec(b.anchors)&&
   Array.isArray(b.equalities)&&[world.sorts,world.cells,world.components,world.operations].every(rec),
   'invalid named register binding declarations');
 const sites=new Map(),seen=new Set(),anchors=new Map();
 expect(Object.keys(b.slots).length<=4096&&b.equalities.length<=32768,
   'retained binding analysis budget exhausted','retained-binding-unresolved');
 for(const [id,slot] of Object.entries(b.slots)){
   expect(name(id)&&exact(slot,['sort','at'])&&name(slot.sort)&&Array.isArray(slot.at)&&
     slot.at.length===4&&Array.from(slot.at).every(name),'malformed scoped register occurrence');
   const [op,role,inst,port]=slot.at;
   expect(role==='read'||role==='write','a retained binding occurrence needs explicit read or write scope');
   const o=Object.hasOwn(world.operations,op)?world.operations[op]:null;
   const component=o&&rec(o.instances)&&Object.hasOwn(o.instances,inst)?o.instances[inst]:null;
   const c=Object.hasOwn(world.components,component)?world.components[component]:null;
   const t=Object.hasOwn(world.sorts,slot.sort)?world.sorts[slot.sort]:null;
   expect(rec(o?.[role])&&name(component)&&rec(c?.ports)&&Object.hasOwn(c.ports,port)&&
     name(t?.quantity)&&c.ports[port]===t.quantity,
     'register occurrence must name a real typed port in its authored operation and role');
   expect(!seen.has(J(slot.at))&&!Object.values(o[role]).some(p=>J(p)===J([inst,port])),
     'a register occurrence is already separately bound at that scope');
   seen.add(J(slot.at));sites.set(id,{id,sort:slot.sort,at:slot.at});
 }
 for(const [id,cell] of Object.entries(b.anchors)){
   expect(sites.has(id)&&name(cell)&&Object.hasOwn(world.cells,cell)&&world.cells[cell]===sites.get(id).sort,
     'anchor must name the exact cell of the declared retained sort');
   anchors.set(id,cell);
 }
 const edges=Array.from(b.equalities,pair=>{
   expect(Array.isArray(pair)&&pair.length===2&&Array.from(pair).every(id=>name(id)&&sites.has(id))&&
     sites.get(pair[0]).sort===sites.get(pair[1]).sort,
     'an equality needs two declared occurrences of the same retained sort');
   return pair;
 });
 return {world,sites,anchors,edges,present};
}
function edgeJoins(edges,index,a,b){
 return nat(index)&&index<edges.length&&(
   edges[index][0]===a&&edges[index][1]===b||edges[index][1]===a&&edges[index][0]===b);
}
function checkConflict(m,w){
 check(exact(w,['kind','source','path'])&&w.kind===conflictFormat&&w.source===stamp(m.world)&&
   Array.isArray(w.path)&&w.path.length>0&&w.path.length<=m.sites.size,
   'expected checked path between conflicting anchors for this source');
 let begin,end;
 for(const k of w.path){
   check(exact(k,['from','to','edge'])&&edgeJoins(m.edges,k.edge,k.from,k.to)&&
     (end===undefined||k.from===end),'bad equality step in the conflict proof');
   if(begin===undefined)begin=k.from;end=k.to;
 }
 check(m.anchors.has(begin)&&m.anchors.has(end)&&m.anchors.get(begin)!==m.anchors.get(end),
   'conflict path does not join distinct named cells');
 return {status:'retained-binding-conflict',reason:'one authored equality class is anchored to distinct cells',
   anchors:[{slot:begin,cell:m.anchors.get(begin)},{slot:end,cell:m.anchors.get(end)}],
   conflict:w};
}

function deriveRetainedBindings(world){
 try{
   const m=sourceOf(clone(world)),graph=new Map([...m.sites.keys()].map(k=>[k,[]])),mark=new Set(),rows=new Map();
   m.edges.forEach(([a,b],edge)=>{graph.get(a).push({to:b,edge});graph.get(b).push({to:a,edge});});
   for(const s of m.sites.keys()){
     if(mark.has(s))continue;
     const component=[s];mark.add(s);
     for(let i=0;i<component.length;i++)
       for(const {to} of graph.get(component[i]))if(!mark.has(to)){mark.add(to);component.push(to);}
     const anchored=component.filter(i=>m.anchors.has(i)),root=anchored[0]??s,cell=m.anchors.get(root)??null;
     const list=[root];rows.set(root,{root,cell,parent:null,edge:null,rank:0});
     for(let i=0;i<list.length;i++){
       const parent=list[i],rank=rows.get(parent).rank+1;
       for(const {to,edge} of graph.get(parent)){
         if(rows.has(to))continue;
         rows.set(to,{root,cell,parent,edge,rank});list.push(to);
       }
     }
     const other=anchored.find(k=>m.anchors.get(k)!==cell);
     if(other!==undefined){
       const path=[];
       for(let j=other;j!==root;){
         const n=rows.get(j);path.push({from:n.parent,to:j,edge:n.edge});j=n.parent;
       }
       return checkConflict(m,{kind:conflictFormat,source:stamp(m.world),path:path.reverse()});
     }
   }
   return {status:'retained-binding-witness',witness:{kind:format,source:stamp(m.world),nodes:Object.fromEntries(rows)}};
 }catch(e){return caught(e);}
}

// Checker does not infer roots or look up a replacement cell. It replays
// every rooted equality step, and separately verifies global coverage
// of authored equality/anchor restrictions (including non-tree edges).
function checkRetainedBindings(world,witness){
 try{
   const m=sourceOf(clone(world)),w=clone(witness);
   if(w?.kind===conflictFormat)return checkConflict(m,w);
   check(exact(w,['kind','source','nodes'])&&w.kind===format&&w.source===stamp(m.world)&&
     exact(w.nodes,[...m.sites.keys()]),'binding witness does not cover exactly this authored source');
   for(const [id,s] of m.sites){
     const n=w.nodes[id];
     check(exact(n,['root','cell','parent','edge','rank'])&&name(n.root)&&m.sites.has(n.root)&&
       nat(n.rank)&&n.rank<m.sites.size&&
       (n.cell===null||name(n.cell)&&Object.hasOwn(m.world.cells,n.cell)&&m.world.cells[n.cell]===s.sort),
       'malformed witness node or mismatched register sort');
   }
   const residual=new Map();
   for(const [id,s] of m.sites){
     const n=w.nodes[id];
     if(n.parent===null){
       check(n.rank===0&&n.root===id&&n.edge===null&&
         (n.cell===null?!m.anchors.has(id):m.anchors.get(id)===n.cell),
         'root needs its exact scoped authored cell anchor or an open class');
     }else{
       const p=m.sites.has(n.parent)?w.nodes[n.parent]:null;
       check(p&&p.rank<n.rank&&p.root===n.root&&p.cell===n.cell&&
         edgeJoins(m.edges,n.edge,n.parent,id),'parent step must be an authored equality in this scope');
     }
     if(m.anchors.has(id))check(m.anchors.get(id)===n.cell,'witness contradicts an authored anchor');
     if(n.cell===null){
       if(!residual.has(n.root))residual.set(n.root,{sort:s.sort,root:n.root,occurrences:[]});
       residual.get(n.root).occurrences.push({slot:id,at:s.at});
     }
   }
   for(const [a,b] of m.edges)
     check(w.nodes[a].root===w.nodes[b].root&&w.nodes[a].cell===w.nodes[b].cell,
       'witness dropped an authored equality obligation');
   if(residual.size)return {status:'retained-binding-holes',holes:[...residual.values()],witness:w};
   if(!m.present)return {status:'checked-retained-bindings',world:m.world,witness:w};
   const {registerBindings:_b,...result}=m.world;
   for(const [id,{at:[op,role,inst,port]}] of m.sites){
     const cell=w.nodes[id].cell,dict=result.operations[op][role];
     expect(!Object.hasOwn(dict,cell),'more than one occurrence for a retained cell in this native operation and role',
       'retained-binding-layout-unresolved');
     // The source, not the witness, fixes the occurrence and its phase.
     Object.defineProperty(dict,cell,{value:[inst,port],enumerable:true,configurable:true,writable:true});
   }
   return {status:'checked-retained-bindings',world:result,witness:w};
 }catch(e){return caught(e);}
}
function qualifyRetainedBindings(world,provided){
 if(provided!==undefined)return checkRetainedBindings(world,provided);
 const found=deriveRetainedBindings(world);
 return found.status==='retained-binding-witness'?checkRetainedBindings(world,found.witness):found;
}
export {deriveRetainedBindings,checkRetainedBindings,qualifyRetainedBindings};
