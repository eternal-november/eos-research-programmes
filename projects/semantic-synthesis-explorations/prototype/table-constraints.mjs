import {acceptsTerminal} from "./core.mjs";
import {finiteAtom,eventContinuation} from "./event-pullback.mjs";
import {takeEdge,checkEdgeRules} from "./edge-rules.mjs";
import {OpenKernelCase} from "./world.mjs";
import {MissingDelivery} from "./target.mjs";

class OutsideTableProfile extends Error {}

// These keys are only for exact finite data, not identities of JS objects
// or equality of opaque executors. Pending delivery belongs to the state.
function key(x){
 if(x===null)return "nil";
 if(typeof x==="bigint")return "int:"+x;
 if(typeof x==="string")return "str:"+JSON.stringify(x);
 if(typeof x==="boolean")return "bool:"+x;
 if(typeof x==="number"&&Number.isFinite(x))return "num:"+(Object.is(x,-0)?"-0":x);
 if(Array.isArray(x)&&Object.keys(x).length===x.length)
   return "["+Array.from(x,key).join(",")+"]";
 if(typeof x==="object"&&Object.getPrototypeOf(x)===Object.prototype)
   return "{"+Object.keys(x).map(k=>JSON.stringify(k)+":"+key(x[k])).join(",")+"}";
 throw new OutsideTableProfile("controller constraints need finite plain state data");
}

function compileContexts(input,reasoning,commands){
 const {initial,world,doctrine}=input;
 const groups=doctrine.floors.length;
 const names=[null,...commands], ops=new Map(commands.map((v,i)=>[v,i+1]));
 const contexts=[], intern=new WeakMap(), labels=new Map(), entries=[];
 const holes=new Map(), blockedBounds=new Map();
 function remember(map, item){map.set(JSON.stringify(item),item);}

 function put(e,state,remaining){
   if(!intern.has(e))intern.set(e,new Map());
   const byState=intern.get(e), k=key([state,remaining]);
   if(!byState.has(k)){
     if(contexts.length>=5000)throw new OutsideTableProfile("forward context limit");
     byState.set(k,contexts.length);
     contexts.push({e,state,remaining,options:new Map()});
   }
   return byState.get(k);
 }
 const valid=z=>finiteAtom(z,groups)&&z.w>0n;
 if(!initial.length||!initial.every(valid))throw new OutsideTableProfile("invalid initial support");
 for(const z of initial){
   const id=put(reasoning.root,z,reasoning.budgets??[]);
   entries.push(id);
 }
 function candidates(e){
   if(e.kind==="alternatives")return e.terms.flatMap(candidates);
   return [e];
 }
 for(const ctx of contexts){
   const {e,state,remaining,options}=ctx;
   if(reasoning.initialGuard&&!reasoning.initialGuard.holds(state.x))continue;
   const selected=new Map();
   for(const branch of candidates(e)){
     if(branch.kind==="terminal"){
       if(acceptsTerminal(doctrine,state)&&doctrine.score(state.x)===0n)options.set(0,[]);
       continue;
     }
     const op=ops.get(branch.name);
     if(!op)throw new OutsideTableProfile("undeclared command");
     if(selected.has(op)){
       const previous=selected.get(op);
       if(previous!==branch&&(previous.next!==branch.next||previous.routes||branch.routes))
         throw new OutsideTableProfile("ambiguous source residual");
       continue;
     }
     selected.set(op,branch);
     let moves;
     try{moves=world.ops[branch.name](takeEdge(state).state);}
     catch(e){
       if(e instanceof OpenKernelCase)
         remember(holes,{requires:{...e.requires,command:branch.name}});
       else if(e instanceof MissingDelivery)
         remember(holes,{requires:{sort:"target-delivery-law",operation:e.op,raw:e.raw,cut:"command-completion"}});
       else throw e;
       continue;
     }
     if(moves==null)continue;
     if(!Array.isArray(moves)||!moves.length)throw new OutsideTableProfile("ill-formed support row");
     const edges=[];
     let blocked=false;
     for(const [report,z] of moves){
       if(typeof report!=="string"||!valid(z)||z.w!==state.w||z.g!==state.g)
         throw new OutsideTableProfile("ill-formed support outcome");
       const step=takeEdge(z);
       if(branch.cutGuard&&!branch.cutGuard.holds(step.state.x)){blocked=true;break;}
       const check=checkEdgeRules(branch.obligations,step.evidence,state,step.state,remaining);
       if(check.status){remember(blockedBounds,check);blocked=true;break;}
       const continuation=eventContinuation(branch,report);
       if(continuation.status){
         remember(holes,{requires:continuation.obligation});blocked=true;break;
       }
       edges.push([report,step.state,check.remaining,continuation.next]);
     }
     if(!blocked)options.set(op,edges.map(([report,z,budget,next])=>{
       if(!labels.has(report))labels.set(report,labels.size);
       return [labels.get(report),put(next,z,budget)];
     }));
   }
 }
 return {contexts,entries,names,labels,holes:[...holes.values()],blockedBounds:[...blockedBounds.values()]};
}

// Refine by the labeled successor sets of the elaborated support
// transition system. A context's allowed command set includes its
// justified stopping option. No physical states or provider inputs
// are merged before their action and effect obligations are evaluated.
function coarsenSupportGraph(graph){
 const order=([a,x],[b,y])=>a-b||x-y;
 function moveOptions(context,classes){
   const result=new Map();
   for(const [op,edges] of [...context.options].sort(([a],[b])=>a-b)){
     const unique=new Map();
     for(const [report,to] of edges){
       const pair=[report,classes[to]];
       unique.set(pair.join(":"),pair);
     }
     result.set(op,[...unique.values()].sort(order));
   }
   return result;
 }
 let classes=graph.contexts.map(()=>0);
 for(;;){
   const partition=new Map(),representatives=[];
   const revised=graph.contexts.map((context,i)=>{
     const selected=moveOptions(context,classes);
     const signature=JSON.stringify([classes[i],[...selected]]);
     if(!partition.has(signature)){
       partition.set(signature,representatives.length);
       representatives.push({options:selected});
     }
     return partition.get(signature);
   });
   if(revised.every((block,i)=>block===classes[i])){
     const entries=[...new Set(graph.entries.map(entry=>classes[entry]))];
     return {...graph,contexts:representatives,entries};
   }
   classes=revised;
 }
}

function boundedTableQuery(graph,K){
 const decl=[], checks=[], wanted=[];
 const act=p=>"a_"+p, next=(p,label)=>"d_"+p+"_"+label;
 const reach=(i,p)=>"(r_"+i+" "+p+")";
 const eq=(a,b)=>"(= "+a+" "+b+")";
 const implication=(a,b)=>"(=> "+a+" "+b+")";
 const and=xs=>xs.length===0?"true":xs.length===1?xs[0]:"(and "+xs.join(" ")+")";
 const or=xs=>xs.length===0?"false":xs.length===1?xs[0]:"(or "+xs.join(" ")+")";
 function range(v,n,output){
   decl.push("(declare-const "+v+" Int)");
   checks.push(and(["(<= 0 "+v+")","(< "+v+" "+n+")"]));
   if(output)wanted.push(v);
 }
 for(let p=0;p<K;p++){
   range(act(p),graph.names.length,true);
   for(const l of graph.labels.values())range(next(p,l),K,true);
 }
 for(let i=0;i<graph.contexts.length;i++)decl.push("(declare-fun r_"+i+" (Int) Bool)");
 for(const entry of graph.entries)checks.push(reach(entry,0));
 graph.contexts.forEach(({options},i)=>{
   for(let p=0;p<K;p++){
     checks.push(implication(reach(i,p),or([...options.keys()].map(op=>eq(act(p),op)))));
     for(const [op,edges] of options){
       if(edges.length)checks.push(implication(and([reach(i,p),eq(act(p),op)]),
          and(edges.map(([label,j])=>reach(j,next(p,label))))));
     }
   }
 });
 return {smt:["(set-logic QF_UFLIA)",...decl,...checks.map(s=>"(assert "+s+")")].join("\n"),
   wanted, constraints:checks.length};
}

function decodeTable(graph,K,binding,values){
 const rows=Array(K).fill(null), seen=new Set(), pending=graph.entries.map(i=>[i,0]);
 const labels=[...graph.labels.keys()];
 for(const [i,p] of pending){
   const bit=i+":"+p;if(seen.has(bit))continue;
   seen.add(bit);
   const a=values["a_"+p], options=graph.contexts[i].options;
   if(!options.has(a))throw new OutsideTableProfile("solver action does not meet local obligations");
   if(a===0){rows[p]={done:true};continue;}
   rows[p]??={port:binding.resolved[graph.names[a]],exits:Object.create(null)};
   for(const [l,j] of options.get(a)){
     const q=values["d_"+p+"_"+l];
     if(!Number.isInteger(q)||q<0||q>=K)throw new OutsideTableProfile("solver returned an invalid target row");
     rows[p].exits[labels[l]]=q;
     pending.push([j,q]);
   }
 }
 const repr=new Map(rows.flatMap((x,p)=>x?[[p,0]]:[]));
 let n=0;for(const p of repr.keys())repr.set(p,n++);
 return {start:repr.get(0),rows:rows.filter(Boolean).map(row=>row.done?row:{
   port:row.port,exits:Object.fromEntries(Object.entries(row.exits).map(([l,q])=>[l,repr.get(q)]))
 })};
}
export {compileContexts,coarsenSupportGraph,boundedTableQuery,decodeTable,OutsideTableProfile};
