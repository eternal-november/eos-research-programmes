// Finite universal assertions about a primitive's joint outcomes. A
// declared evidence contract identifies a supplied premise, not an oracle proof.
const scalar=x=>x===null||typeof x==="string"||typeof x==="boolean"||(typeof x==="number"&&Number.isFinite(x)&&!Object.is(x,-0));
const datum=x=>scalar(x)||(Array.isArray(x)&&Array.from(x).every(datum));
const deps=paths=>Array.isArray(paths)&&paths.every(path=>Array.isArray(path)&&path.length&&path.every(k=>typeof k==="string"&&k.length)&&!["pending","edgeEvidence"].includes(path[0]));
const key=parts=>parts.every(datum)?JSON.stringify(parts):null;
function project(state,paths){
 return paths.map(path=>path.reduce((v,k)=>v&&typeof v==="object"&&Object.hasOwn(v,k)?v[k]:undefined,state));
}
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
   const claim=measures&&Object.hasOwn(measures,c.measure)?measures[c.measure]:null;
   if(!claim)
     holes.push({requires:{sort:"qualified effect bound",operation,measure:c.measure}});
   else if(typeof claim.contract!=="string"||!claim.contract||typeof claim.revision!=="string"||!claim.revision||
     !deps(claim.before)||!deps(claim.after)||!claim.before.length&&!claim.after.length)
     return {status:"invalid-world",reason:"missing evidence scope for "+operation+"."+c.measure};
   else rules.push({operation,measure:c.measure,relation:c.relation,limit:c.limit,contract:claim.contract,revision:claim.revision,
     before:structuredClone(claim.before),after:structuredClone(claim.after),
     endpoint:c.relation==="at-least"?"lo":"hi",
     law:c.relation==="at-least"?"lower-bound implication":"upper-bound implication"});
  }
 }
 return holes.length?{status:"unresolved",holes}:{status:"checked",rules};
}
function checkEdgeRules(rules,evidence,before,after){
 for(const r of rules??[]){
   const b=evidence&&Object.hasOwn(evidence,r.measure)?evidence[r.measure]:null;
   if(!b||b.contract!==r.contract||!Number.isFinite(b.lo)||!Number.isFinite(b.hi)||b.lo>b.hi)
     return {status:"missing-evidence",obligation:r};
   const expected=key([...project(before,r.before),...project(after,r.after)]);
   if(b.operation!==r.operation||b.measure!==r.measure||b.revision!==r.revision||expected===null||
     !Array.isArray(b.at)||key(b.at)!==expected)return {status:"mismatched-evidence",obligation:r};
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
