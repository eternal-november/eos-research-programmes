import {takeEdge} from "./edge-rules.mjs";

class UnjustifiedInteraction extends Error {
 constructor(sort,detail){super(sort);this.requires={sort,...detail};}
}
const owns=(x,k)=>x!==null&&typeof x==="object"&&Object.hasOwn(x,k);
const identifiers=xs=>Array.isArray(xs)&&Array.from(xs).every(x=>typeof x==="string"&&x.length)&&new Set(xs).size===xs.length;
const checkedOfferWorlds=new WeakSet();
const isOfferAnalysis=world=>checkedOfferWorlds.has(world);
const invalid=reason=>({status:"invalid-target",reason});
const unresolved=sort=>({status:"unresolved",holes:[{requires:{sort}}]});

// A declared target admits new grants only at observation cuts; there is
// no host-created tick, implicit fairness, or scheduler-chosen plant event.
// All executions between cuts occur under the one issued grant, including
// autonomously enabled events. The gate property is a target premise.
function prepareOfferInteraction(input){
 const protocol=input.target?.eventProtocol;
 if(!protocol||protocol.kind!=="observation-gated-offers"||protocol.boundary!=="atomic-observation-handoff")
   return invalid("offer target needs a declared atomic observation handoff");
 if(input.semantics!=="support"||input.interpretation!=="exact")
   return unresolved("exact support law for offer segments");
 if(Object.hasOwn(input.target,"delivered")||Object.hasOwn(input.target,"rowSemantics")||
    Object.hasOwn(input.target,"maxRows"))
   return unresolved("declared offer target layout and delivery without command-only framing");
 const native=input.world, events=Object.keys(native.ops).sort(), {automatic,grantable,observations}=protocol;
 if(!identifiers(automatic)||!identifiers(grantable)||
    JSON.stringify([...automatic,...grantable].sort())!==JSON.stringify(events)||
    !observations||typeof observations!=="object"||Array.isArray(observations)||
    JSON.stringify(Object.keys(observations).sort())!==JSON.stringify(events))
   return invalid("offer target needs a complete event ownership and observation declaration");
 const views=new Map();
 for(const name of events){
   const rules=observations[name],lookup=new Map();
   if(!Array.isArray(rules)||!rules.length)return invalid("missing event observation map for "+name);
   for(const rule of rules){
     if(typeof rule?.raw!=="string"||!(rule.observed===null||typeof rule.observed==="string")||lookup.has(rule.raw))
       return invalid("ambiguous event observation for "+name);
     lookup.set(rule.raw,rule.observed);
   }
   views.set(name,lookup);
 }
 const grants=input.target.ports;
 if(!Array.isArray(grants)||!grants.length||
    grants.some(g=>g?.kind!=="offer"||typeof g.op!=="string"||!g.op||events.includes(g.op)||
      typeof g.address!=="string"||!g.address||!identifiers(g.events)||
      g.events.some(e=>!grantable.includes(e)))||
    new Set(grants.map(g=>g.op)).size!==grants.length||
    new Set(grants.map(g=>g.address)).size!==grants.length)
   return invalid("offered moves must have distinct names, addresses, and eligible event sets");
 const maxStates=protocol.maxSilentStates??1024;
 if(!Number.isSafeInteger(maxStates)||maxStates<1||maxStates>4096)
   return invalid("invalid silent-state analysis bound");

 const scalar=v=>typeof v==="boolean"||typeof v==="string"||Number.isSafeInteger(v)&&!Object.is(v,-0);
 const stateKey=z=>{
   const pairs=Object.entries(z.x).sort(([a],[b])=>a<b?-1:a>b?1:0);
   if(pairs.some(([,v])=>!scalar(v)))throw new UnjustifiedInteraction("finite scalar state for offer closure",{});
   return JSON.stringify(pairs);
 };
 function derive(grant){
   const mayOccur=[...automatic,...grant.events], details={offer:grant.op};
   return original=>{
     const queue=[original], states=new Map([[stateKey(original),0]]), silent=[], exits=new Map();
     function put(z){
       const k=stateKey(z);
       if(!states.has(k)){
         if(states.size>=maxStates)
           throw new UnjustifiedInteraction("silent-state analysis bound",{...details,maxStates});
         states.set(k,queue.length);queue.push(z);
       }
       return states.get(k);
     }
     for(const [i,z] of queue.entries()){
       const children=new Set();
       let hasEvent=false;
       for(const event of mayOccur){
         const result=native.ops[event](z);
         if(result===null||result===undefined)continue;
         if(!Array.isArray(result)||!result.length)
           throw new UnjustifiedInteraction("nonempty supported event law",{...details,event});
         hasEvent=true;
         for(const [raw,s] of result){
           if(typeof raw!=="string"||s?.w!==z.w||s?.g!==z.g)
             throw new UnjustifiedInteraction("weight-preserving support event law",{...details,event});
           const step=takeEdge(s);
           if(step.evidence)throw new UnjustifiedInteraction("qualified microstep effect law",{...details,event});
           if(input.cutGuard&&!input.cutGuard.holds(step.state.x))
             throw new UnjustifiedInteraction("intermediate invariant violated",{...details,event});
           const lookup=views.get(event);
           if(!lookup.has(raw))throw new UnjustifiedInteraction("event observation law",{...details,event,raw});
           const observation=lookup.get(raw);
           if(observation===null)children.add(put(step.state));
           else{
             const observationKey=JSON.stringify([observation]);
             const id=JSON.stringify([observationKey,stateKey(step.state)]);
             if(!exits.has(id))exits.set(id,[observationKey,step.state]);
           }
         }
       }
       if(!hasEvent)throw new UnjustifiedInteraction("admitted offer deadlock",details);
       silent[i]=children;
     }
     const incoming=queue.map(()=>0);
     for(const group of silent)for(const j of group)incoming[j]++;
     const roots=incoming.flatMap((n,i)=>n===0?[i]:[]);
     for(const i of roots)for(const j of silent[i])if(--incoming[j]===0)roots.push(j);
     if(roots.length!==queue.length)throw new UnjustifiedInteraction("admitted silent divergence",details);
     return [...exits.values()];
   };
 }
 const world={stateFields:native.stateFields,ops:Object.fromEntries(grants.map(g=>[g.op,derive(g)]))};
 checkedOfferWorlds.add(world);
 return {status:"checked",input:{...input,world},nativeEvents:events};
}
export {prepareOfferInteraction,isOfferAnalysis,UnjustifiedInteraction};
