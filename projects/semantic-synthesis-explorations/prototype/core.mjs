import {initialBudget,checkEdgeRules,takeEdge} from "./edge-rules.mjs";
const terminal=Object.freeze({kind:"terminal"});
class UnsupportedObjective extends Error {
 result(){return {status:"unresolved",holes:[{requires:{sort:"quantitative interpretation",interpretation:"support",objective:"terminal score"}}]};}
}
function checkObjective(semantics,doctrine,sourceAssertion){
 if(semantics==="support"&&(doctrine.floors.some(v=>v!==0n)||(sourceAssertion&&sourceAssertion.score!==0)))
  throw new UnsupportedObjective("support outcomes have no weights for a quantitative objective");
}
function terminalContribution(semantics,doc,state){
 const score=doc.score(state.x);
 if(semantics==="support"){
  if(score!==0n)throw new UnsupportedObjective("support endpoint has a nonzero score");
  return 0n;
 }
 return state.w*score;
}
function generate(world,source,edgeRules=[]) {
 const effects=[];
 function lower(s,next) {
   if(s.op==="seq")return s.terms.reduceRight((k,x)=>lower(x,k),next);
   if(s.op==="stop")return terminal;
   if(s.op==="act"||s.op==="choose"){
      const terms=(s.op==="act"?[s.name]:s.names).map(name=>{
         if(!Object.hasOwn(world.ops,name))throw Error("unknown port "+name);
         const obligations=edgeRules.filter(r=>r.operation===name);
         const checked=obligations.length?{obligations}:{};
         effects.push({name, kind:s.op, law:"event-indexed pullback",...checked});
         return {kind:"event",name,next,...checked};
      });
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
   throw Error("unknown source");
 }
 const budgets=initialBudget(edgeRules);
 return {root:lower(source,terminal), effects,...(budgets.length?{budgets}:{})};
}
function solve(world,ir,initial,doctrine,semantics) {
 checkObjective(semantics,doctrine);
 const n=doctrine.floors.length,zero=()=>Array(n).fill(0n);
 const add=(a,b)=>a.map((x,i)=>x+b[i]);
 const dom=(a,b)=>a.every((x,i)=>x>=b[i]);
 const blocked=new Map();
 const valid=(z)=>Number.isInteger(z.g)&&z.g>=0&&z.g<n&&typeof z.w==="bigint"&&z.w>=0n;
 if(!initial.length||initial.some(z=>!valid(z)||z.w===0n))throw Error("invalid initial population");
 if(semantics!=="weighted"&&semantics!=="support")throw Error("unknown transition semantics");
 function insert(A,x) {
  if(A.some(v=>dom(v.value,x.value)))return A;
  return [...A.filter(v=>!dom(x.value,v.value)),x];
 }
 function visit(e,B) {
  if(e.kind==="terminal"){
   if(!B.every(({state})=>doctrine.done(state.x)))return [];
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
  const map=new Map();
  for(const {state:z,remaining} of B){
    const rows=world.ops[e.name](takeEdge(z).state);
    if(rows===null||rows===undefined)return [];
    if(!Array.isArray(rows)||rows.length===0)throw Error("enabled primitive has no declared outcomes");
    if(rows.some(([o,q])=>typeof o!=="string"||!valid(q)||q.g!==z.g))throw Error("invalid observation outcome");
    if(semantics==="weighted"&&rows.reduce((a,[,q])=>a+q.w,0n)!==z.w)throw Error("transition loses or invents mass");
    if(semantics==="support"&&rows.some(([,q])=>q.w!==z.w))throw Error("support outcome changes witness weight");
    for(const [o,q] of rows){
      if(q.w===0n)continue;
      const edge=takeEdge(q), next=checkEdgeRules(e.obligations,edge.evidence,z,edge.state,remaining);
      if(next.status){blocked.set(JSON.stringify(next.obligation),next);return [];}
      if(!map.has(o))map.set(o,[]);
      map.get(o).push({state:edge.state,remaining:next.remaining});
    }
  }
  let choices=[{value:zero(),obs:{}}];
  for(const [o,ys] of map){
    let acc=[];
    for(const b of visit(e.next,ys))for(const a of choices){
      const v={value:add(a.value,b.value),obs:{...a.obs,[o]:b.tree}};
      if(!acc.some(c=>dom(c.value,v.value)))acc=[...acc.filter(c=>!dom(v.value,c.value)),v];
    }
    choices=acc;
  }
  return choices.map(a=>({value:a.value,tree:{a:e.name,obs:a.obs}}));
 }
 const front=visit(ir.root,initial.map(state=>({state,remaining:ir.budgets??[]})));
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
 const ports=target.ports.filter(p=>p.kind==="command").map((p,i)=>({...p,id:i}));
 const domains=Object.fromEntries(required.map(n=>[n,ports.filter(p=>p.op===n).map(p=>p.id)]));
 const requirements=Object.fromEntries(required.map(n=>[n,{sort:"target-port",direction:"command",worldOperation:n}]));
 const found=elaborateBindings({domains,requirements});
 if(found.status!=="checked")return {status:"unresolved",holes:found.holes};
 const resolved=Object.fromEntries(required.map(n=>[n,ports[found.lookup[n]].address]));
 if(new Set(Object.values(resolved)).size!==Object.keys(resolved).length)return {status:"unresolved",holes:[{requires:{sort:"unambiguous physical address"}}]};
 return {status:"checked",resolved};
}

function compileController({world,source,initial,doctrine,target,semantics,interpretation,edgeRules}){
 const reasoning=generate(world,source,edgeRules);
 const binding=prepareTarget(target,[...new Set(reasoning.effects.map(x=>x.name))]);
 if(binding.status!=="checked")return binding;
 let choices;
 try{choices=solve(world,reasoning,initial,doctrine,semantics);}catch(e){if(e instanceof UnsupportedObjective)return e.result();throw e;}
 if(!choices.plan)return {status:interpretation==="exact"&&!choices.blocked.length?"unrealizable-within-source":"uncertified",reasoning,candidates:choices.front.length,
   ...(choices.blocked.length?{blocked:choices.blocked}:{})};
 return {status:"emitted",reasoning,plan:choices.plan,program:emit(choices.plan.tree,binding),candidates:choices.front.length};
}
const sq=(...terms)=>({op:"seq",terms});
const act=name=>({op:"act",name});
const budget=(count,names)=>({op:"budget",count,names});

export {elaborateBindings,prepareTarget,compileController,generate,solve,emit,advance,sq,act,budget,UnsupportedObjective,checkObjective,terminalContribution};
