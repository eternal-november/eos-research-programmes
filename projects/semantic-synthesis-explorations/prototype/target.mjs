
import {generate, compileController} from "./core.mjs";
import {withResponseMonitor} from "./response-monitor.mjs";
import {isOfferAnalysis} from "./offer-target.mjs";

// A target contract is supplied evidence, not a fitted world or a planner.
// Delays here count completed command boundaries, not wall-clock seconds.
class MissingDelivery extends Error {
 constructor(op,raw){super(`Missing delivery rule for ${op}`);this.op=op;this.raw=raw;}
}
function deliverOutcome(rule,before,after){
 const elapsed=before.pending.map(({delay,report})=>({delay:delay-1,report}));
 // A list is unweighted support, freshly chosen at this cut. When two
 // choices produce the same delivery, both latent queues are retained.
 return rule.delays.map(delay=>{
   const updated=rule.report===null?elapsed:[...elapsed,{report:rule.report,delay}];
   const delivered=updated.filter(q=>q.delay===0).map(q=>q.report);
   return [JSON.stringify(delivered),{...after,pending:updated.filter(q=>q.delay>0)}];
 });
}
function composeTarget(input) {
 const {world,source,target}=input;
 if(Object.hasOwn(target,"eventProtocol")){
   if(!isOfferAnalysis(world))return {status:"unresolved",holes:[{requires:{sort:"checked offer interaction"}}]};
   return {status:"checked",input:{...input,initial:input.initial.map(z=>({...z,pending:[]}))}};
 }
 const required=[...new Set(generate(world,source).effects.map(effect=>effect.name))];
 const holes=[], views=new Map();
 for(const op of required){
   const choices=target.delivered?.[op];
   if(!Array.isArray(choices)||!choices.length){
      holes.push({requires:{sort:"target-delivery-law",operation:op,cut:"command-completion"}});
      continue;
   }
   const byRaw=new Map();
   for(const rule of choices){
      if(Array.isArray(rule?.delay)&&input.semantics!=="support")
        return {status:"unresolved",holes:[{requires:{sort:"weighted target delivery law",operation:op}}]};
      const delays=Array.isArray(rule?.delay)?rule.delay:[rule?.delay];
      if(typeof rule?.raw!=="string"||!(rule.report===null||typeof rule.report==="string")||
         !delays.length||delays.length!==new Set(delays).size||
         Array.from(delays).some(delay=>!Number.isSafeInteger(delay)||delay<0)||
         (rule.report===null&&Array.isArray(rule.delay))||byRaw.has(rule.raw))
          return {status:"unresolved",holes:[{requires:{sort:"unambiguous target-delivery-law",operation:op}}]};
      byRaw.set(rule.raw,{report:rule.report,delays:[...delays]});
   }
   views.set(op,byRaw);
 }
 if(holes.length)return {status:"unresolved",holes};
 const ops=Object.fromEntries(required.map(op=>[op,z=>{
   const rows=world.ops[op](z);
   if(rows===null||rows===undefined)return rows;
   return rows.flatMap(([raw,s])=>{
     const rule=views.get(op).get(raw);
     if(!rule)throw new MissingDelivery(op,raw);
     return deliverOutcome(rule,z,s);
   });
 }]));
 return {status:"checked",input:withResponseMonitor({...input,world:{ops},initial:input.initial.map(z=>({...z,pending:[]}))})};
}

function compileForTarget(input){
 const prepared=composeTarget(input);
 if(prepared.status!=="checked")return prepared;
 return compileComposed(prepared.input);
}
// The continuation path already has a composed target and a replayed entry.
function compileComposed(input){
 try{return compileController(input);}catch(e){
   if(!(e instanceof MissingDelivery))throw e;
   return {status:"unresolved",holes:[{requires:{sort:"target-delivery-law",operation:e.op,raw:e.raw,cut:"command-completion"}}]};
 }
}
export {deliverOutcome,composeTarget,compileForTarget,compileComposed,MissingDelivery};
