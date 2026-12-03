// All actual authored command positions are included conservatively.
// A field absent from the terminal predicate may still be needed by a
// future command, or indirectly by its eventual reported observation.
function deriveProjectionDemand(world,commands,assertion){
 const retained=new Set(Object.keys(assertion.fields));
 for(const operation of commands){
   const scope=world.footprints&&Object.hasOwn(world.footprints,operation)?world.footprints[operation]:null;
   if(!scope)return {status:"unresolved",holes:[{requires:{sort:"authored command read footprint",operation}}]};
   for(const field of scope.reads)retained.add(field);
 }
 return {status:"derived",retained:[...retained].sort(),operations:[...commands]};
}
export {deriveProjectionDemand};
