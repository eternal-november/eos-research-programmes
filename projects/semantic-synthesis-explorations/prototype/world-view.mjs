import {OpenKernelCase} from "./world.mjs";

const fail=requires=>({status:"unresolved",holes:[{requires}]});
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const ratio=(n,d)=>{const g=gcd(n,d);return {n:n/g,d:d/g};};
const plus=(a,b)=>ratio(a.n*b.d+b.n*a.d,a.d*b.d);
const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const kinds=new Set(["support","weighted"]);

// Check the square on actual assembled joint laws, including raw report
// labels and disabledness. No cell separation or independent latent draw
// is inferred from component typing.
function deriveWorldView({description,world,semantics,operations,retain,maxStates=4096}){
 if(!kinds.has(semantics)||!record(description?.cells)||!record(world?.kernels))
   return fail({sort:"finite assembled world"});
 if(!Array.isArray(retain)||!Array.from(retain).every(k=>typeof k==="string"&&Object.hasOwn(description.cells,k))||
    new Set(retain).size!==retain.length||!Number.isSafeInteger(maxStates)||maxStates<1)
   return {status:"invalid-world-view"};
 if(Object.values(description.modules).some(c=>Object.values(c).some(o=>Object.hasOwn(o,"provider"))))
   return fail({sort:"closed typed laws for world view"});
 const entries=Object.entries(description.cells).sort(([a],[b])=>a<b?-1:a>b?1:0);
 const names=retain.slice().sort(), allNames=entries.map(([name])=>name);
 const domains=entries.map(([name,t])=>[name,description.sorts?.[t]]);
 if(domains.some(([,domain])=>!Array.isArray(domain)||!domain.length))
   return fail({sort:"finite state domain for world view"});
 const stateCount=domains.reduce((n,[,d])=>n*BigInt(d.length),1n);
 if(stateCount>BigInt(maxStates))return fail({sort:"world view state bound",stateCount:String(stateCount),maxStates});
 if(!operations.every(op=>Object.hasOwn(world.kernels,op)))return fail({sort:"assembled command law"});
 const stateKey=x=>JSON.stringify(names.map(k=>x[k]));
 const project=x=>Object.fromEntries(names.map(k=>[k,x[k]]));
 const admissible=x=>record(x)&&domains.every(([k,d])=>Object.hasOwn(x,k)&&d.includes(x[k]));
 let X=[{}];
 for(const [name,domain] of domains)X=X.flatMap(x=>domain.map(value=>({...x,[name]:value})));
 const collected=new Map(), support=semantics==="support";
 function distribution(rows){
   if(rows===null)return null;
   const out=new Map();
   for(const row of rows){
     if(row.qualifiedEffects)return undefined;
     if(row.n===0n)continue;
     const x=project(row.x), label=row.label, key=JSON.stringify([label,stateKey(x)]);
     const old=out.get(key);
     const mass=support?{n:1n,d:1n}:old?plus(old.mass,row):ratio(row.n,row.d);
     out.set(key,{label,x,mass});
   }
   return out;
 }
 function equal(a,b){
   if(a===null||b===null)return a===b;
   if(a.size!==b.size)return false;
   return [...a].every(([k,r])=>{
     const s=b.get(k);
     return s&&r.mass.n===s.mass.n&&r.mass.d===s.mass.d;
   });
 }
 try{
   for(const x of X){
     const key=stateKey(x), prior=collected.get(key), laws=new Map();
     for(const op of operations){
       const law=distribution(world.kernels[op](x));
       if(law===undefined)return fail({sort:"preserved qualified effect law",operation:op});
       if(prior&&!equal(law,prior.laws.get(op)))
         return {status:"incompatible-world-view",operation:op,retained:project(x),
           witness:[prior.representative,x]};
       laws.set(op,law);
     }
     if(!prior)collected.set(key,{representative:x,laws});
   }
 }catch(e){
   if(e instanceof OpenKernelCase)return fail({...e.requires});
   throw e;
 }
 const ops=Object.fromEntries(operations.map(op=>[op,z=>{
   const branch=collected.get(stateKey(z.x));
   if(!branch)throw Error("world view outside checked domain");
   const rows=branch.laws.get(op);
   if(rows===null)return null;
   return [...rows.values()].map(({label,x,mass})=>{
     const n=z.w*mass.n;
     if(n%mass.d!==0n)throw Error("insufficient integer units");
     return [label,{...z,w:n/mass.d,x:{...x}}];
   });
 }]));
 return {status:"derived",project,admissible,
   world:{ops,stateFields:Object.fromEntries(names.map(k=>[k,world.stateFields[k]]))},
   proof:{interpretation:semantics,retained:names,originalCells:allNames,
     states:X.length,classes:collected.size,operations:[...operations]}};
}
export {deriveWorldView};
