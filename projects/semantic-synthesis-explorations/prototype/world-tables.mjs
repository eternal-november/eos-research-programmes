import {assemble} from "./world.mjs";

// Finite kernel tables present supplied laws, not solutions. Every declared
// argument tuple either has a complete row or an explicit disabled case.
const shape=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const sort=x=>typeof x==="boolean"?"bool":typeof x==="string"?"text":
 Number.isSafeInteger(x)&&!Object.is(x,-0)?"int":null;
const exactKeys=(x,names)=>shape(x)&&Object.keys(x).length===names.length&&names.every(n=>Object.hasOwn(x,n));
const natural=x=>typeof x==="string"&&/^(0|[1-9][0-9]*)$/.test(x);
class TableError extends Error {}
function elaborateWorldTables(spec){
 const need=(p,msg)=>{if(!p)throw new TableError(msg);};
 try{
  need(shape(spec)&&shape(spec.sorts)&&shape(spec.cells)&&shape(spec.modules)&&shape(spec.bind)&&shape(spec.sync),"world tables and wiring required");
  const {sorts,cells,modules,bind,sync,semantics}=spec;
  need(semantics==="weighted"||semantics==="support","invalid world interpretation");
  const type=new Map();
  for(const [name,values] of Object.entries(sorts)){
   const base=Array.isArray(values)&&sort(values[0]);
   need(base&&values.every(v=>sort(v)===base)&&new Set(values).size===values.length,"invalid finite sort "+name);
   type.set(name,{base,values:new Set(values)});
  }
  const cellSort=new Map(Object.entries(cells));
  for(const [name,t] of cellSort)need(type.has(t),"unknown sort for cell "+name);
  const holes=[];
  const ready=Object.fromEntries(Object.entries(modules).map(([module,commands])=>{
   need(shape(commands),"invalid component "+module);
   return [module,Object.fromEntries(Object.entries(commands).map(([name,op])=>{
    const where=module+"."+name;
    need(shape(op)&&shape(op.read)&&shape(op.write)&&Array.isArray(op.cases),"invalid table "+where);
    const read=Object.keys(op.read).sort(),write=Object.keys(op.write).sort();
    for(const [slot,t] of [...Object.entries(op.read),...Object.entries(op.write)]){
      need(type.has(t),"unknown sort at "+where+"."+slot);
      const connected=bind[module]?.[slot];
      if(connected!==undefined&&cellSort.has(connected))
       need(cellSort.get(connected)===t,"wrong cell sort at "+where+"."+slot);
      else holes.push({sort:"world-cell",module,op:name,slot,expectedSort:t});
    }
    need(semantics==="support"||natural(op.scale)&&BigInt(op.scale)>0n,"invalid mass scale at "+where);
    const scale=semantics==="support"?1n:BigInt(op.scale),rows=new Map();
    for(const segment of op.cases){
      need(shape(segment)&&exactKeys(segment.when,read),"invalid case arguments at "+where);
      const signature=read.map(k=>segment.when[k]);
      need(read.every((k,i)=>type.get(op.read[k]).values.has(signature[i])),"argument outside domain at "+where);
      const key=JSON.stringify(signature);
      need(!rows.has(key),"duplicate case at "+where);
      if(segment.disabled===true){
       need(!Object.hasOwn(segment,"outcomes"),"disabled case has outcomes at "+where);
       rows.set(key,null);continue;
      }
      need((segment.disabled===undefined||segment.disabled===false)&&Array.isArray(segment.outcomes)&&segment.outcomes.length,"enabled case lacks outcomes at "+where);
      const cooked=segment.outcomes.map(row=>{
       need(shape(row)&&shape(row.patch)&&typeof row.label==="string","invalid successor at "+where);
       for(const [slot,v] of Object.entries(row.patch))
        need(Object.hasOwn(op.write,slot)&&type.get(op.write[slot]).values.has(v),"invalid write at "+where+"."+slot);
       need(semantics==="support"||natural(row.mass),"invalid outcome mass at "+where);
       return {label:row.label,patch:{...row.patch},mass:semantics==="support"?1n:BigInt(row.mass)};
      });
      if(semantics==="weighted")need(cooked.reduce((n,r)=>n+r.mass,0n)===scale,"unbalanced mass at "+where);
      rows.set(key,cooked);
    }
    const count=read.reduce((n,k)=>n*BigInt(type.get(op.read[k]).values.size),1n);
    if(BigInt(rows.size)!==count)holes.push({sort:"world-kernel-cases",module,op:name,supplied:rows.size,required:String(count)});
    return [name,{read,write,scale,run:data=>{
     const key=JSON.stringify(read.map(k=>data[k]));
     if(!rows.has(key))throw Error("world state outside supplied kernel at "+where);
     return rows.get(key);
    }}];
   }))];
  }));
  for(const [name,s] of Object.entries(sync)){
   need(shape(s)&&Array.isArray(s.with)&&s.with.length>0&&s.with.every(p=>Array.isArray(p)&&p.length===2&&p.every(k=>typeof k==="string")),"invalid synchronization "+name);
   need(s.report===null||typeof s.report==="string","invalid report provider "+name);
   need(name!=="__proto__","invalid command name");
   for(const [module,op] of s.with)if(!Object.hasOwn(ready,module)||!Object.hasOwn(ready[module],op))
    holes.push({sort:"world-command",module,op});
  }
  if(holes.length)return {status:"unresolved",holes};
  const lowered=assemble({modules:ready,bind,sync,semantics});
  if(lowered.status!=="checked")return lowered;
  return {status:"checked",world:{...lowered.world,stateFields:Object.fromEntries([...cellSort].map(([name,t])=>[name,type.get(t).base]))}};
 }catch(e){if(e instanceof TableError)return {status:"invalid-world",reason:e.message};throw e;}
}
export {elaborateWorldTables};
