// A checked presentation of terminal assertions over a declared state interface.
// This does not infer state fields or add them to a primitive's denotation.
const sortOf=x=>typeof x==="boolean"?"bool":typeof x==="string"?"text":
 Number.isSafeInteger(x)?"int":null;
const own=(o,k)=>o!==null&&typeof o==="object"&&Object.hasOwn(o,k);
class MissingStateValue extends Error {
 constructor(field,sort,contradiction=false){super("state does not supply "+field);this.field=field;this.sort=sort;this.contradiction=contradiction;}
 result(){return this.contradiction?{status:"invalid-evidence",reason:"wrong terminal sort for "+this.field}:
   {status:"unresolved",holes:[{requires:{sort:this.sort,stateField:this.field,at:"terminal state"}}]};}
}
class InvalidSource extends Error {}
function elaborateSpecification(input) {
 if(!Object.hasOwn(input,"specification"))return {status:"checked",input};
 const spec=input.specification, fields=input.world.stateFields??{}, used=new Map(), missing=new Set();
 const need=(ok,message)=>{if(!ok)throw new InvalidSource(message);};
 function check(expr){
   if(!Array.isArray(expr)){
     const sort=sortOf(expr);need(sort,"expected a literal or assertion form");
     return {sort,run:()=>expr};
   }
   const [op,...xs]=expr;
   if(op==="field"){
     const [name,sort]=xs;
     need(xs.length===2&&typeof name==="string"&&name.length&&["bool","text","int"].includes(sort),"invalid state field");
     need(!used.has(name)||used.get(name)===sort,"conflicting uses of "+name);
     used.set(name,sort);
     if(!own(fields,name))missing.add(name);
     else need(fields[name]===sort,"wrong sort for "+name);
     return {sort,run:x=>{
       if(!own(x,name))throw new MissingStateValue(name,sort);
       if(sortOf(x[name])!==sort)throw new MissingStateValue(name,sort,true);
       return x[name];
     }};
   }
   const terms=xs.map(check);
   if(op==="indicator"){
     need(terms.length===1&&terms[0].sort==="bool","indicator requires one Boolean operand");
     return {sort:"int",run:x=>Number(terms[0].run(x))};
   }
   let apply;
   if(op==="and"||op==="or"){
     need(terms.length>=2&&terms.every(t=>t.sort==="bool"),"expected Boolean operands");
     apply=op==="and"?v=>v.every(Boolean):v=>v.some(Boolean);
   }else if(op==="not"){
     need(terms.length===1&&terms[0].sort==="bool","expected one Boolean operand");
     apply=([a])=>!a;
   }else if(op==="eq"||op==="le"){
     need(terms.length===2&&terms[0].sort===terms[1].sort&&(op==="eq"||terms[0].sort==="int"),"incompatible comparison operands");
     apply=op==="eq"?([a,b])=>a===b:([a,b])=>a<=b;
   }else throw new InvalidSource("unknown assertion form");
   return {sort:"bool",run:x=>apply(terms.map(t=>t.run(x)))};
 }
 try{
   need(spec&&typeof spec==="object"&&own(spec,"procedure"),"expected a procedure and terminal assertion");
   need(!own(input,"source")&&!own(input,"doctrine"),"specification supplied twice");
   const done=check(spec.accept), score=check(spec.score);
   need(done.sort==="bool"&&score.sort==="int","expected Boolean acceptance and integer score");
   need(Array.isArray(spec.floors)&&spec.floors.length>0&&spec.floors.every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x)),"expected decimal integer floors");
   if(missing.size)return {status:"unresolved",holes:[...missing].sort().map(name=>({requires:{sort:used.get(name),stateField:name,at:"world interface"}}))};
   return {status:"checked",input:{...input,source:spec.procedure,
     doctrine:{done:done.run,score:x=>BigInt(score.run(x)),floors:spec.floors.map(BigInt)}},
     assertion:{accept:structuredClone(spec.accept),score:structuredClone(spec.score),fields:Object.fromEntries([...used].sort(([a],[b])=>a<b?-1:a>b?1:0))}};
 }catch(e){if(e instanceof InvalidSource)return {status:"invalid-specification",reason:e.message};throw e;}
}
export {elaborateSpecification,MissingStateValue};
