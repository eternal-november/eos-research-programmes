import {elaborateWorldTables} from "./world-tables.mjs";

const rec=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const owns=(x,k)=>rec(x)&&Object.hasOwn(x,k);
const exact=(x,keys)=>rec(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const scalar=x=>typeof x==="boolean"||typeof x==="string"||Number.isSafeInteger(x)&&!Object.is(x,-0);
const unresolved=requires=>({status:"unresolved",holes:[{requires}]});
const invalid=reason=>({status:"invalid-world",reason});

// An index of possible fixed primitive laws, not a distribution and not an
// input the installed controller may inspect. An authored joint restriction
// on the model parameters is preserved across all commands.
function elaborateWorldFamily(description,providers){
 if(!owns(description,"parameterContext"))return {status:"ordinary"};
 const raw=description.parameterContext;
 if(!exact(raw,["parameters","admitted","initialPopulation"])||
    !rec(raw.parameters)||!Object.keys(raw.parameters).length||
    raw.initialPopulation!=="same-in-each-completion")
   return invalid("expected finite parameter context with explicit initial population semantics");
 if(!rec(description.sorts)||!rec(description.modules))return invalid("world declarations required");
 const names=Object.keys(raw.parameters).sort(),domains=new Map();
 for(const name of names){
   const sort=raw.parameters[name], values=description.sorts[sort];
   if(typeof sort!=="string"||!Array.isArray(values)||!values.length||
      !Array.from(values).every(scalar)||new Set(values).size!==values.length)
     return unresolved({sort:"finite model parameter domain",parameter:name});
   domains.set(name,values);
 }
 const limit=128;
 let admitted;
 if(raw.admitted==="all"){
   const count=[...domains.values()].reduce((n,vs)=>n*BigInt(vs.length),1n);
   if(count>BigInt(limit))
     return unresolved({sort:"model completion analysis bound",count:String(count),limit});
   admitted=names.reduce((rows,k)=>rows.flatMap(r=>domains.get(k).map(v=>({...r,[k]:v}))),[{}]);
 }else if(Array.isArray(raw.admitted)){
   if(!raw.admitted.length)return {status:"inconsistent-model-context"};
   if(raw.admitted.length>limit)return unresolved({sort:"model completion analysis bound",count:String(raw.admitted.length),limit});
   if(!Array.from(raw.admitted).every(row=>exact(row,names)&&names.every(k=>domains.get(k).includes(row[k]))))
     return invalid("invalid admissible model binding");
   admitted=raw.admitted.map(row=>Object.fromEntries(names.map(k=>[k,row[k]])));
   if(new Set(admitted.map(row=>JSON.stringify(row))).size!==admitted.length)
     return invalid("duplicate admissible model binding");
 }else return unresolved({sort:"admitted model parameter bindings"});
 const refs=[];
 for(const [component,ops] of Object.entries(description.modules)){
   if(!rec(ops))return invalid("invalid local operation declarations");
   for(const [operation,body] of Object.entries(ops)){
     if(owns(body,"provider"))return unresolved({sort:"provider validity across model bindings",component,operation});
     if(!owns(body,"law")||!rec(body.law?.arguments))continue;
     for(const [slot,value] of Object.entries(body.law.arguments)){
       if(!rec(value))continue;
       if(!exact(value,["parameter"])||typeof value.parameter!=="string"||!domains.has(value.parameter))
         return unresolved({sort:"declared model parameter",component,operation,slot});
       const wanted=description.deterministicLaws?.[body.law.name]?.parameters?.[slot];
       if(wanted!==raw.parameters[value.parameter])return invalid("model parameter sort differs from local law argument");
       refs.push({component,operation,slot,parameter:value.parameter});
     }
   }
 }
 const worlds=[];
 for(const [i,binding] of admitted.entries()){
   const filled=structuredClone(description);
   delete filled.parameterContext;
   for(const {component,operation,slot,parameter} of refs)
     filled.modules[component][operation].law.arguments[slot]=binding[parameter];
   const result=elaborateWorldTables(filled,providers);
   if(result.status!=="checked")return {...result,completion:i,binding};
   worlds.push(result);
 }
 return {status:"elaborated-family",bindings:structuredClone(admitted),worlds};
}

function indexWorldFamily(family,initial,groups){
 if(!Array.isArray(initial)||!initial.length||!Number.isSafeInteger(groups)||groups<1||
    initial.some(z=>!exact(z,["x","g","w"])||!rec(z.x)||typeof z.w!=="bigint"||z.w<=0n||
      !Number.isSafeInteger(z.g)||z.g<0||z.g>=groups))
   return {status:"invalid-entry-population"};
 const present=new Set(initial.map(z=>z.g));
 if(present.size!==groups)return unresolved({sort:"initial population for every authored scenario"});
 const world=family.worlds[0].world;
 const ops=Object.fromEntries(Object.keys(world.ops).map(op=>[op,z=>{
   const g=z.g, model=Math.floor(g/groups);
   const selected=family.worlds[model];
   if(!selected)throw Error("unknown model index");
   const outcomes=selected.world.ops[op]({...z,g:g%groups});
   return outcomes?.map(([label,s])=>[label,{...s,g}])??outcomes;
 }]));
 return {status:"indexed",world:{stateFields:world.stateFields,ops},
   initial:family.worlds.flatMap((_,model)=>initial.map(z=>({...z,g:model*groups+z.g})))};
}
export {elaborateWorldFamily,indexWorldFamily};
