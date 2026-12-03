// A checked presentation of terminal and command-cut assertions over declared state.
// This does not infer state fields or add them to a primitive's denotation.
const sortOf=x=>typeof x==="boolean"?"bool":typeof x==="string"?"text":
 Number.isSafeInteger(x)?"int":null;
const own=(o,k)=>o!==null&&typeof o==="object"&&Object.hasOwn(o,k);
class MissingStateValue extends Error {
 constructor(field,sort,contradiction=false,at="terminal state"){super("state does not supply "+field);this.field=field;this.sort=sort;this.contradiction=contradiction;this.at=at;}
 result(){return this.contradiction?{status:"invalid-evidence",reason:"wrong sort at "+this.at+" for "+this.field}:
   {status:"unresolved",holes:[{requires:{sort:this.sort,stateField:this.field,at:this.at}}]};}
}
class InvalidSource extends Error {}
function elaborateSpecification(input,{runner=false}={}) {
 if(Object.hasOwn(input,"cutGuard"))return {status:"invalid-specification",reason:"cut guard must come from the specification"};
 if(!Object.hasOwn(input,"specification"))return {status:"checked",input};
 const spec=input.specification, fields=input.world.stateFields??{}, used=new Map(), missing=new Set();
 const need=(ok,message)=>{if(!ok)throw new InvalidSource(message);};
 function check(expr,at="terminal state"){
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
       if(!own(x,name))throw new MissingStateValue(name,sort,false,at);
       if(sortOf(x[name])!==sort)throw new MissingStateValue(name,sort,true,at);
       return x[name];
     }};
   }
   const terms=xs.map(x=>check(x,at));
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
   const invariant=own(spec,"invariant")?check(spec.invariant,"command cut"):null;
   need(runner||!own(spec,"duringRunner"),"internal runner invariant requires a checked runner interpretation");
   const runnerInvariant=own(spec,"duringRunner")?check(spec.duringRunner,"internal runner cut"):null;
   need(!runnerInvariant||runnerInvariant.sort==="bool","expected Boolean internal runner invariant");
   need(!invariant||invariant.sort==="bool","expected Boolean command-cut invariant");
   need(done.sort==="bool"&&score.sort==="int","expected Boolean acceptance and integer score");
   need(Array.isArray(spec.floors)&&spec.floors.length>0&&spec.floors.every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x)),"expected decimal integer floors");
   if(missing.size)return {status:"unresolved",holes:[...missing].sort().map(name=>({requires:{sort:used.get(name),stateField:name,at:"world interface"}}))};
   return {status:"checked",input:{...input,source:spec.procedure,
     doctrine:{done:done.run,score:x=>BigInt(score.run(x)),floors:spec.floors.map(BigInt)},
     ...(invariant?{cutGuard:{assertion:structuredClone(spec.invariant),holds:invariant.run}}:{}),
     ...(runnerInvariant?{runnerGuard:{holds:runnerInvariant.run}}:{})},
     assertion:{accept:structuredClone(spec.accept),score:structuredClone(spec.score),
       ...(invariant?{invariant:structuredClone(spec.invariant)}:{}),
       ...(runnerInvariant?{duringRunner:structuredClone(spec.duringRunner)}:{}),fields:Object.fromEntries([...used].sort(([a],[b])=>a<b?-1:a>b?1:0))}};
 }catch(e){if(e instanceof InvalidSource)return {status:"invalid-specification",reason:e.message};throw e;}
}
// This is a threshold on a conditional expectation, not permission to
// reuse the old aggregate floor or to renormalize a primitive kernel.
// All masses come from the checked prefix in the supplied exact model.
function conditionScore(specification,observed,groups){
 const requested=specification?.conditionalFloors;
 const signed=s=>typeof s==="string"&&/^(0|-?[1-9][0-9]*)$/.test(s);
 const positive=s=>typeof s==="string"&&/^[1-9][0-9]*$/.test(s);
 if(Object.hasOwn(specification??{},"floors")||!Array.isArray(requested)||
    requested.length!==groups||!Array.from(requested).every(r=>r&&Object.keys(r).length===2&&
      Object.hasOwn(r,"numerator")&&Object.hasOwn(r,"denominator")&&signed(r.numerator)&&positive(r.denominator)))
   return {status:"invalid-specification",reason:"expected one explicit rational conditional floor for each prior scenario, without absolute floors"};
 const mass=Array(groups).fill(0n);
 for(const z of observed){
   if(!Number.isInteger(z.g)||z.g<0||z.g>=groups||typeof z.w!=="bigint"||z.w<=0n)
     return {status:"invalid-prefix-evidence"};
   mass[z.g]+=z.w;
 }
 const holes=mass.flatMap((m,scenario)=>m===0n?[{requires:{sort:"positive conditional mass",scenario}}]:[]);
 if(holes.length)return {status:"unresolved",holes};
 const normalization=requested.map(({numerator,denominator},scenario)=>{
   const n=BigInt(numerator)*mass[scenario],d=BigInt(denominator);
   const ceil=n>=0n?(n+d-1n)/d:n/d;
   return {scenario,numerator,denominator,mass:String(mass[scenario]),minimumRawScore:String(ceil)};
 });
 const {conditionalFloors,...suffix}=specification;
 return {status:"checked",specification:{...suffix,floors:normalization.map(r=>r.minimumRawScore)},normalization};
}

export {elaborateSpecification,MissingStateValue,conditionScore};
