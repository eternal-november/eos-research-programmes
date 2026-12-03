import {initialBudget} from "./edge-rules.mjs";
import {deriveEventPullback,finiteAtom,eventContinuation} from "./event-pullback.mjs";
const terminal=Object.freeze({kind:"terminal"});
class SourceProcedureError extends Error {
 result(){return {status:"invalid-specification",reason:this.message};}
}
class UnsupportedObjective extends Error {
 result(){return {status:"unresolved",holes:[{requires:{sort:"quantitative interpretation",interpretation:"support",objective:"terminal score"}}]};}
}
function checkObjective(semantics,doctrine,sourceAssertion){
 if(semantics==="support"&&(doctrine.floors.some(v=>v!==0n)||(sourceAssertion&&sourceAssertion.score!==0)))
  throw new UnsupportedObjective("support outcomes have no weights for a quantitative objective");
}
function acceptsTerminal(doc,state){
 return doc.done(state.x)&&(!doc.acceptAtom||doc.acceptAtom(state));
}
function terminalContribution(semantics,doc,state){
 const score=doc.score(state.x);
 if(semantics==="support"){
  if(score!==0n)throw new UnsupportedObjective("support endpoint has a nonzero score");
  return 0n;
 }
 return state.w*score;
}
function generate(world,source,edgeRules=[],cutGuard) {
 const effects=[];
 const need=(ok,reason)=>{if(!ok)throw new SourceProcedureError(reason);};
 const record=(s,keys)=>s&&typeof s==="object"&&!Array.isArray(s)&&
   Object.keys(s).length===keys.length&&keys.every(k=>Object.hasOwn(s,k));
 function event(name,next,kind,extra={},description={}){
   if(!Object.hasOwn(world.ops,name))throw Error("unknown port "+name);
   const obligations=edgeRules.filter(r=>r.operation===name);
   const checked={...(obligations.length?{obligations}:{}),...(cutGuard?{cutGuard}:{})};
   effects.push({name,kind,law:"event-indexed pullback",...description,...checked});
   return {kind:"event",name,next,...extra,...checked};
 }
 function lower(s,next) {
   need(s&&typeof s==="object"&&!Array.isArray(s),"expected an authored procedure");
   if(s.op==="seq")return s.terms.reduceRight((k,x)=>lower(x,k),next);
   if(s.op==="stop")return terminal;
   if(s.op==="act"||s.op==="choose"){
      const terms=(s.op==="act"?[s.name]:s.names).map(name=>event(name,next,s.op));
      return {kind:"alternatives",terms};
   }
   if(s.op==="receive"){
      const hasDefault=Object.hasOwn(s,"otherwise");
      need(record(s,hasDefault?["op","command","cases","otherwise"]:["op","command","cases"])&&
        typeof s.command==="string"&&s.command.length&&Array.isArray(s.cases),"invalid receive procedure");
      const branches=new Map();
      for(const row of s.cases){
        need(record(row,["report","then"])&&Array.isArray(row.report)&&
          Array.from(row.report).every(label=>typeof label==="string"),"expected an exact delivered report vector");
        const key=JSON.stringify(row.report);
        need(!branches.has(key),"duplicate authored report case");
        branches.set(key,lower(row.then,next));
      }
      const routes=Object.fromEntries(branches);
      const terms=[event(s.command,next,"receive",{routes,...(hasDefault?{otherwise:lower(s.otherwise,next)}:{})},
        {authoredReports:[...branches.keys()],authoredDefault:hasDefault})];
      return {kind:"alternatives",terms};
   }
   if(s.op==="budget"){
      const fan=[];
      let k=terminal;
      for(let i=0;i<s.count;i++){
        k={kind:"alternatives",terms:[terminal,...s.names.map(name=>lower({op:"act",name},k).terms[0])]};
        fan.push(k);
      }
      if(next!==terminal)throw Error("prototype budget must be final");
      return k;
   }
   throw new SourceProcedureError("unknown authored procedure");
 }
 const budgets=initialBudget(edgeRules);
 return {root:lower(source,terminal), effects,...(budgets.length?{budgets}:{}),
   ...(cutGuard?{initialGuard:cutGuard}:{})};
}
function solve(world,ir,initial,doctrine,semantics,{preserveWitnesses=false}={}) {
 checkObjective(semantics,doctrine);
 const n=doctrine.floors.length,zero=()=>Array(n).fill(0n);
 const add=(a,b)=>a.map((x,i)=>x+b[i]);
 const dom=(a,b)=>a.every((x,i)=>x>=b[i]);
 const blocked=new Map();
 const valid=z=>finiteAtom(z,n), pullbacks=new WeakMap();
 if(!initial.length||initial.some(z=>!valid(z)||z.w===0n))throw Error("invalid initial population");
 if(semantics!=="weighted"&&semantics!=="support")throw Error("unknown transition semantics");
 function insert(A,x) {
  // The score quotient is valid only when the target does not inspect
  // the structure of a witness. A later layout must see the alternatives.
  if(preserveWitnesses){A.push(x);return A;}
  if(A.some(v=>dom(v.value,x.value)))return A;
  return [...A.filter(v=>!dom(x.value,v.value)),x];
 }
 function visit(e,B) {
  if(e.kind==="terminal"){
   if(!B.every(({state})=>acceptsTerminal(doctrine,state)))return [];
   const value=zero();
   for(const {state:z} of B)value[z.g]+=terminalContribution(semantics,doctrine,z);
   return [{value, tree:{done:true}}];
  }
  if(e.kind==="alternatives"){
   let acc=[];
   for(const child of e.terms)for(const x of visit(child,B))acc=insert(acc,x);
   return acc;
  }
  if(e.kind!=="event")throw Error("unknown IR");
  if(!pullbacks.has(e))pullbacks.set(e,deriveEventPullback(world,e,semantics,n));
  const applied=pullbacks.get(e)(B,(report,ys)=>{
    const continuation=eventContinuation(e,report);
    if(continuation.status){blocked.set(JSON.stringify(continuation.obligation),continuation);return [];}
    return visit(continuation.next,ys);
  },branches=>{
    let choices=[{value:zero(),obs:{}}];
    for(const [o,frontier] of branches){
      let acc=[];
      for(const b of frontier)for(const a of choices)
        acc=insert(acc,{value:add(a.value,b.value),obs:{...a.obs,[o]:b.tree}});
      choices=acc;
    }
    return choices.map(a=>({value:a.value,tree:{a:e.name,obs:a.obs}}));
  });
  if(applied.status==="unjustified"){
    const next=applied.reason;
    blocked.set(JSON.stringify(next.obligation),next);
  }
  return applied.status==="applied"?applied.value:[];
 }
 const front=ir.initialGuard&&!initial.every(z=>ir.initialGuard.holds(z.x))?[]:
  visit(ir.root,initial.map(state=>({state,remaining:ir.budgets??[]})));
 return {front, plan:front.find(x=>dom(x.value,doctrine.floors))??null,blocked:[...blocked.values()]};
}
function emit(plan,binding){
 if(binding.status!=="checked")throw Error("unbound target");
 const rows=[];
 function write(t){
  const n=rows.length;rows.push(null);
  rows[n]=t.done?{done:true}:{port:binding.resolved[t.a],exits:Object.fromEntries(Object.entries(t.obs).map(([o,b])=>[o,write(b)]))};
  return n;
 }
 const start=write(plan);return {start,rows};
}
// Exact suffix sharing: a row identity is the command address and the
// complete delivered-event-to-child function. No merge across different
// domains or optimistic inference about unreachable reports is attempted.
function emitShared(plan,binding){
 if(binding.status!=="checked")throw Error("unbound target");
 const rows=[],index=new Map();
 function write(t){
  const exits=t.done?null:Object.entries(t.obs)
   .sort(([a],[b])=>a<b?-1:a>b?1:0).map(([event,child])=>[event,write(child)]);
  const address=t.done?null:binding.resolved[t.a], key=JSON.stringify([address,exits]);
  if(index.has(key))return index.get(key);
  const id=rows.length;index.set(key,id);
  rows.push(t.done?{done:true}:{port:address,exits:Object.fromEntries(exits)});
  return id;
 }
 const start=write(plan);return {start,rows};
}
function advance(program,n,event){
 const instruction=program.rows[n];
 if(!instruction||instruction.done||!Object.hasOwn(instruction.exits,event))return {status:"outside-contract"};
 return {status:"running",pc:instruction.exits[event]};
}


function elaborateBindings({domains,equalities=[],requirements={}}){
 const names=Object.keys(domains), parent=Object.fromEntries(names.map(n=>[n,n]));
 function root(n){
  if(!Object.hasOwn(parent,n))throw Error("unknown binding "+n);
  return parent[n]===n?n:(parent[n]=root(parent[n]));
 }
 for(const [a,b] of equalities)parent[root(a)]=root(b);
 const choices=new Map();
 for(const name of names){
   const id=root(name), allowed=new Set(domains[name]);
   if(!choices.has(id))choices.set(id,allowed);
   else choices.set(id,new Set([...choices.get(id)].filter(v=>allowed.has(v))));
 }
 const holes=names.flatMap(name=>{
   const candidates=[...choices.get(root(name))];
   return candidates.length===1?[]:[{name,candidates,requires:requirements[name]??null}];
 });
 const lookup=Object.fromEntries(names.filter(name=>choices.get(root(name)).size===1).map(name=>[name,[...choices.get(root(name))][0]]));
 return holes.some(h=>!h.candidates.length)?{status:"inconsistent",holes}:
        holes.length?{status:"ambiguous",holes,lookup}:{status:"checked",lookup};
}
function prepareTarget(target,required){
 const limited=Object.hasOwn(target,"maxRows");
 if(limited&&(!Number.isSafeInteger(target.maxRows)||target.maxRows<0))
  return {status:"invalid-target",reason:"expected a nonnegative exact instruction row bound"};
 const kind=Object.hasOwn(target,"eventProtocol")?"offer":"command";
 const ports=target.ports.filter(p=>p.kind===kind).map((p,i)=>({...p,id:i}));
 const domains=Object.fromEntries(required.map(n=>[n,ports.filter(p=>p.op===n).map(p=>p.id)]));
 const requirements=Object.fromEntries(required.map(n=>[n,{sort:"target-port",direction:kind,worldOperation:n}]));
 const found=elaborateBindings({domains,requirements});
 if(found.status!=="checked")return {status:"unresolved",holes:found.holes};
 const resolved=Object.fromEntries(required.map(n=>[n,ports[found.lookup[n]].address]));
 if(new Set(Object.values(resolved)).size!==Object.keys(resolved).length)return {status:"unresolved",holes:[{requires:{sort:"unambiguous physical address"}}]};
 return {status:"checked",resolved,...(limited?{maxRows:target.maxRows}:{})};
}

function compileController({world,source,initial,doctrine,target,semantics,interpretation,edgeRules,cutGuard}){
 const reasoning=generate(world,source,edgeRules,cutGuard);
 const binding=prepareTarget(target,[...new Set(reasoning.effects.map(x=>x.name))]);
 if(binding.status!=="checked")return binding;
 const limited=Object.hasOwn(binding,"maxRows");
 if(limited)reasoning.realization={kind:"instruction-row-limit",layout:"exact-suffix-sharing",maxRows:binding.maxRows};
 let choices;
 try{choices=solve(world,reasoning,initial,doctrine,semantics,{preserveWitnesses:limited});}catch(e){if(e instanceof UnsupportedObjective)return e.result();throw e;}
 const residualCases=choices.blocked.filter(b=>b.status==="open-world-case"||b.status==="open-authored-branch").map(b=>({requires:b.obligation}));
 const pending=residualCases.length?{deferred:residualCases}:{};
 if(!choices.plan)return {status:residualCases.length?"unresolved":interpretation==="exact"&&!choices.blocked.length?"unrealizable-within-source":"uncertified",
   reasoning,candidates:choices.front.length,...(residualCases.length?{holes:residualCases}:{}),
   ...(choices.blocked.length?{blocked:choices.blocked}:{})};
 if(!limited)return {status:"emitted",reasoning,plan:choices.plan,program:emit(choices.plan.tree,binding),candidates:choices.front.length,...pending};
 const passing=choices.front.filter(candidate=>candidate.value.every((v,i)=>v>=doctrine.floors[i]));
 let best, smallestPassingRows=Infinity;
 for(const plan of passing){
  const program=emitShared(plan.tree,binding);
  smallestPassingRows=Math.min(smallestPassingRows,program.rows.length);
  if(program.rows.length>binding.maxRows)continue;
  const strict=!best||plan.value.some((v,i)=>v>best.plan.value[i]);
  if(!best||(strict&&plan.value.every((v,i)=>v>=best.plan.value[i]))||
     (plan.value.every((v,i)=>v===best.plan.value[i])&&program.rows.length<best.program.rows.length))best={plan,program};
 }
 if(!best)return {status:residualCases.length?"unresolved":interpretation==="exact"&&!choices.blocked.length?"no-realization-in-exact-suffix-layout":"uncertified",
   reasoning,smallestPassingRows,candidates:choices.front.length,...(residualCases.length?{holes:residualCases}:{}),
   ...(choices.blocked.length?{blocked:choices.blocked}:{})};
 return {status:"emitted",reasoning,...best,candidates:choices.front.length,...pending};
}
const sq=(...terms)=>({op:"seq",terms});
const act=name=>({op:"act",name});
const budget=(count,names)=>({op:"budget",count,names});

export {elaborateBindings,prepareTarget,compileController,generate,solve,emit,advance,sq,act,budget,UnsupportedObjective,SourceProcedureError,checkObjective,acceptsTerminal,terminalContribution};
