// Finite response clauses are specification-side state over the trace of
// completed commands and actual deliveries. They are not world predicates or
// extra reports. Every trigger must have a strictly later matching delivery.
function elaborateResponses(specification,commandNames,target){
 const clauses=specification?.responses;
 if(clauses===undefined)return {status:"checked",rules:[]};
 const invalid=reason=>({status:"invalid-specification",reason});
 if(!Array.isArray(clauses)||!clauses.length)
   return invalid("responses must be a nonempty list");
 const labels=new Set(commandNames.flatMap(op=>Array.isArray(target.delivered?.[op])?
   target.delivered[op].filter(rule=>rule&&typeof rule.report==="string").map(rule=>rule.report):[]));
 const seen=new Set(),rules=[];
 for(const rule of clauses){
   if(!rule||typeof rule!=="object"||Object.keys(rule).length!==2||
      !Object.hasOwn(rule,"after")||!Object.hasOwn(rule,"thenDelivered")||
      !commandNames.includes(rule.after)||typeof rule.thenDelivered!=="string"||!rule.thenDelivered.length)
     return invalid("each response needs an authored trigger command and a delivery name");
   const pair=JSON.stringify([rule.after,rule.thenDelivered]);
   if(seen.has(pair))return invalid("duplicate response clause");
   if(!labels.has(rule.thenDelivered))return {status:"unresolved",holes:[{
     requires:{sort:"response delivery",command:rule.after,report:rule.thenDelivered}
   }]};
   seen.add(pair);rules.push({after:rule.after,thenDelivered:rule.thenDelivered});
 }
 return {status:"checked",rules};
}

function withResponseMonitor(input){
 const rules=input.responseRules??[];
 if(!rules.length)return input;
 const world={ops:Object.fromEntries(Object.entries(input.world.ops).map(([command,law])=>[command,z=>{
   const {responseMemory,...atom}=z;
   const outcomes=law(atom);
   if(!Array.isArray(outcomes))return outcomes;
   return outcomes.map(([event,next])=>{
     const delivered=JSON.parse(event);
     // Clear an older debt first. This command's own trigger, if any,
     // still needs a strictly later delivery.
     const memory=rules.map((r,i)=>command===r.after||
       (responseMemory[i]&&!delivered.includes(r.thenDelivered)));
     return [event,{...next,responseMemory:memory}];
   });
 }]))};
 return {...input,world,initial:input.initial.map(z=>({...z,responseMemory:rules.map(()=>false)})),
   doctrine:{...input.doctrine,acceptAtom:z=>z.responseMemory.every(value=>value===false)}};
}
export {elaborateResponses,withResponseMonitor};
