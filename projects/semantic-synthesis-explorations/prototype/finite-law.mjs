// Deterministic finite maps are interpreted as unit-mass kernels only
// after checking every declared input. Parameters are literals supplied
// by the world, not policy choices. Conditional writes retain omission.
const rec=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,keys)=>rec(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const integer=x=>Number.isSafeInteger(x)&&!Object.is(x,-0);
const base=x=>typeof x==="boolean"?"bool":typeof x==="string"?"text":integer(x)?"int":null;
class LawError extends Error {}

function lawCases(def,read,write,given,type,semantics){
 const need=(ok,why)=>{if(!ok)throw new LawError(why);};
 const matches=(formal,actual)=>exact(formal,Object.keys(actual))&&
   Object.entries(actual).every(([name,t])=>formal[name]===t);
 need(exact(def,["read","parameters","write","report","patch"])&&matches(def.read,read)&&
      matches(def.write,write)&&rec(def.parameters)&&exact(def.patch,Object.keys(write)),
      "deterministic law signature does not match the local ports");
 need(rec(given)&&Object.keys(given).every(k=>Object.hasOwn(def.parameters,k)),
      "unexpected deterministic law parameter");
 need([...Object.values(read),...Object.values(def.parameters),...Object.values(write)].every(t=>type.get(t)?.values),
      "deterministic law needs finite scalar sorts");
 const holes=[];
 for(const [name,t] of Object.entries(def.parameters)){
   if(!Object.hasOwn(given,name))holes.push({sort:"deterministic law parameter",name,expectedSort:t});
   else need(type.get(t).has(given[name]),"argument outside parameter sort "+name);
 }
 if(holes.length)return {holes};
 const slots=Object.entries(read);
 const count=slots.reduce((n,[,t])=>n*BigInt(type.get(t).values.length),1n);
 if(count>4096n||slots.length>128)return {holes:[{sort:"finite law totality check",cases:String(count),limit:"4096",inputSlots:slots.length}]};
 let nodes=0;
 const typed=(sort,evaluate)=>({sort,evaluate});
 function term(source,depth=0){
   need(++nodes<=4096&&depth<=128,"deterministic law expression exceeds the finite term budget");
   if(!Array.isArray(source)){
     const sort=base(source);need(sort,"expected finite scalar term");return typed(sort,()=>source);
   }
   const [op,...xs]=source;
   if(op==="read"||op==="parameter"){
     const scope=op==="read"?read:def.parameters, name=xs[0];
     need(xs.length===1&&typeof name==="string"&&Object.hasOwn(scope,name),"unknown "+op+" "+String(name));
     return typed(type.get(scope[name]).base,op==="read"?x=>x[name]:()=>given[name]);
   }
   const a=xs.map(x=>term(x,depth+1)), arity=(n,type)=>a.length===n&&a.every(t=>t.sort===type);
   const apply=(out,f)=>typed(out,x=>f(a.map(t=>t.evaluate(x))));
   switch(op){
     case "if":
       need(a.length===3&&a[0].sort==="bool"&&a[1].sort===a[2].sort,"invalid conditional term");
       return typed(a[1].sort,x=>a[a[0].evaluate(x)?1:2].evaluate(x));
     case "eq":
       need(a.length===2&&a[0].sort===a[1].sort,"equality needs one scalar type");
       return apply("bool",([x,y])=>x===y);
     case "at":
       need(a.length===2&&a[0].sort==="text"&&a[1].sort==="int","text indexing needs text and integer");
       return apply("text",([x,i])=>{
         const ch=Array.from(x)[i];need(typeof ch==="string","text index outside declared inputs");return ch;
       });
     case "indicator":
       need(arity(1,"bool"),"indicator needs a Boolean");return apply("int",([x])=>Number(x));
     case "intText":
       need(arity(1,"int"),"intText needs an integer");return apply("text",([x])=>String(x));
     case "concat":
       need(a.length>0&&a.every(t=>t.sort==="text"),"concat needs text");return apply("text",x=>x.join(""));
     case "add": case "min": case "sub":
       need(a.every(t=>t.sort==="int")&&(op==="sub"?a.length===2:a.length>=1),op+" needs integers");
       return apply("int",x=>{
         const value=op==="add"?x.reduce((sum,v)=>sum+BigInt(v),0n):
           op==="sub"?BigInt(x[0])-BigInt(x[1]):BigInt(Math.min(...x));
         const v=Number(value);need(integer(v)&&BigInt(v)===value,"integer result outside exact scalar range");return v;
       });
     default: throw new LawError("unsupported deterministic term "+String(op));
   }
 }
 const report=term(def.report);need(report.sort==="text","report term must be text");
 const patch=Object.entries(def.patch).map(([slot,branch])=>{
   need(exact(branch,["value"])||exact(branch,["when","value"]),"malformed partial write "+slot);
   const test=Object.hasOwn(branch,"when")?term(branch.when):null, value=term(branch.value), t=type.get(write[slot]);
   need((!test||test.sort==="bool")&&value.sort===t.base,"wrong expression sort for write "+slot);
   return [slot,test,value,t];
 });
 const cases=[];
 function enumerate(i,binding){
   if(i<slots.length){
     const [name,t]=slots[i];
     for(const v of type.get(t).values)enumerate(i+1,{...binding,[name]:v});
     return;
   }
   const out={label:report.evaluate(binding),patch:Object.fromEntries(patch.flatMap(([name,gate,value,t])=>{
     if(gate&&!gate.evaluate(binding))return [];
     const v=value.evaluate(binding);need(t.has(v),"write outside declared sort "+name);return [[name,v]];
   }))};
   if(semantics==="weighted")out.mass="1";
   cases.push({when:binding,outcomes:[out]});
 }
 enumerate(0,{});
 return {cases};
}
export {lawCases,LawError};
