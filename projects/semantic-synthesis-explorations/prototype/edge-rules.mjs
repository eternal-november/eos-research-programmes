// Finite universal assertions about a primitive's joint outcomes. A
// declared evidence contract identifies a supplied premise, not an oracle proof.
function elaborateEdgeRules(clauses,world,commands){
 const holes=[], rules=[];
 if(!Array.isArray(clauses))return {status:"invalid-specification",reason:"expected transition clauses"};
 for(const c of clauses){
  if(!c||typeof c.measure!=="string"||!c.measure.length||!["at-least","at-most"].includes(c.relation)||
     !Number.isFinite(c.limit)||!Array.isArray(c.commands)||!c.commands.length||
     c.commands.some(a=>typeof a!=="string"||!commands.has(a)))
   return {status:"invalid-specification",reason:"invalid effect clause or command scope"};
  for(const operation of new Set(c.commands)){
   const measures=world.effectEvidence?.[operation];
   const contract=measures&&Object.hasOwn(measures,c.measure)?measures[c.measure]:null;
   if(typeof contract!=="string"||!contract.length)
     holes.push({requires:{sort:"qualified effect bound",operation,measure:c.measure}});
   else rules.push({operation,measure:c.measure,relation:c.relation,limit:c.limit,contract,
     endpoint:c.relation==="at-least"?"lo":"hi",
     law:c.relation==="at-least"?"lower-bound implication":"upper-bound implication"});
  }
 }
 return holes.length?{status:"unresolved",holes}:{status:"checked",rules};
}
function checkEdgeRules(rules,evidence){
 for(const r of rules??[]){
   const b=evidence&&Object.hasOwn(evidence,r.measure)?evidence[r.measure]:null;
   if(!b||b.contract!==r.contract||!Number.isFinite(b.lo)||!Number.isFinite(b.hi)||b.lo>b.hi)
     return {status:"missing-evidence",obligation:r};
   if(r.endpoint==="lo"?b.lo<r.limit:b.hi>r.limit)
     return {status:"not-certified",obligation:r,endpoint:b[r.endpoint]};
 }
 return null;
}
// Reserved transition metadata is not a state field or a controller event.
function takeEdge(state){
 if(!Object.hasOwn(state,"edgeEvidence"))return {state,evidence:undefined};
 const {edgeEvidence,...rest}=state;
 return {state:rest,evidence:edgeEvidence};
}
export {elaborateEdgeRules,checkEdgeRules,takeEdge};
