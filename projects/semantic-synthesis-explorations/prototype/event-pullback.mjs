import {checkEdgeRules,takeEdge} from "./edge-rules.mjs";
import {OpenKernelCase} from "./world.mjs";
import {UnjustifiedInteraction} from "./offer-target.mjs";

function finiteAtom(z,groups){
 return Number.isInteger(z.g)&&z.g>=0&&z.g<groups&&typeof z.w==="bigint"&&z.w>=0n;
}

// Interpret a generated event as a backward operation on the current
// information state. Its continuation receives a whole population for each
// delivered report. The supplied combination interprets those results; the
// pullback itself does not choose a command or search for a policy.
function deriveEventPullback(world,event,semantics,groups){
 if(event.kind!=="event"||!Object.hasOwn(world.ops,event.name))
  throw Error("expected a generated event bound to a primitive");
 if(semantics!=="weighted"&&semantics!=="support")throw Error("unknown transition semantics");
 const outcomes=world.ops[event.name],valid=z=>finiteAtom(z,groups);
 return (information,post,combine)=>{
   if(!information.length||information.some(({state})=>!valid(state)||state.w===0n))
    throw Error("invalid current population");
   const byReport=new Map();
   for(const {state:z,remaining} of information){
     let rows;
     try{rows=outcomes.call(world.ops,takeEdge(z).state);}catch(error){
       if(error instanceof OpenKernelCase)return {status:"unjustified",reason:{status:"open-world-case",obligation:{...error.requires,command:event.name}}};
       if(error instanceof UnjustifiedInteraction)return {status:"unjustified",reason:{status:"offer-segment-uncertified",obligation:error.requires}};
       throw error;
     }
     if(rows===null||rows===undefined)return {status:"disabled"};
     if(!Array.isArray(rows)||rows.length===0)throw Error("enabled primitive has no declared outcomes");
     if(rows.some(([o,q])=>typeof o!=="string"||!valid(q)||q.g!==z.g))throw Error("invalid observation outcome");
     if(semantics==="weighted"&&rows.reduce((a,[,q])=>a+q.w,0n)!==z.w)
      throw Error("transition loses or invents mass");
     if(semantics==="support"&&rows.some(([,q])=>q.w!==z.w))
      throw Error("support outcome changes witness weight");
     for(const [o,q] of rows){
       if(q.w===0n)continue;
       const edge=takeEdge(q);
       if(event.cutGuard&&!event.cutGuard.holds(edge.state.x))return {status:"cut-violated",assertion:event.cutGuard.assertion};
       const next=checkEdgeRules(event.obligations,edge.evidence,z,edge.state,remaining);
       if(next.status)return {status:"unjustified",reason:next};
       if(!byReport.has(o))byReport.set(o,[]);
       byReport.get(o).push({state:edge.state,remaining:next.remaining});
     }
   }
   return {status:"applied",value:combine([...byReport].map(([report,b])=>[report,post(report,b)]))};
 };
}

// The event key is the actual delivered observation, after target framing.
// A missing authored branch is an open source obligation, not a stop.
function eventContinuation(event,report){
 if(!event.routes)return {next:event.next};
 if(Object.hasOwn(event.routes,report))return {next:event.routes[report]};
 if(Object.hasOwn(event,"otherwise"))return {next:event.otherwise};
 return {status:"open-authored-branch",obligation:{sort:"authored continuation",operation:event.name,report}};
}
export {deriveEventPullback,finiteAtom,eventContinuation};
