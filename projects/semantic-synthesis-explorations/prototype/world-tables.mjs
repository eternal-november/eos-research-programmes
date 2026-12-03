import {assemble,OpenKernelCase} from "./world.mjs";
import {resolveSameCells} from "./world-wiring.mjs";
import {lawCases,LawError} from "./finite-law.mjs";
import {prepareRegionalLaw,regionalConstraints,checkRegionalProjection} from "./regional-evidence.mjs";

// Registered providers and exact tables both present local laws, not
// solutions. Only finite table input domains are enumerated.
const shape=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const sort=x=>typeof x==="boolean"?"bool":typeof x==="string"?"text":
 Number.isSafeInteger(x)&&!Object.is(x,-0)?"int":null;
const exactKeys=(x,names)=>shape(x)&&Object.keys(x).length===names.length&&names.every(n=>Object.hasOwn(x,n));
const natural=x=>typeof x==="string"&&/^(0|[1-9][0-9]*)$/.test(x);
class TableError extends Error {
 result(){return {status:"invalid-world",reason:this.message};}
}
function elaborateWorldTables(spec,providers=new Map(),{projection,captureScopes=false}={}){
 let usesProjectedOutcomes=false;
 const warrants=[];
 const need=(p,msg)=>{if(!p)throw new TableError(msg);};
 try{
  need(shape(spec)&&shape(spec.sorts)&&shape(spec.cells)&&shape(spec.modules)&&shape(spec.bind)&&shape(spec.sync),"world tables and wiring required");
  const {sorts,cells,modules,sync,semantics}=spec;
  const laws=Object.hasOwn(spec,"deterministicLaws")?spec.deterministicLaws:{};
  need(shape(laws),"deterministic laws must be named");
  const wiring=resolveSameCells(spec);
  if(wiring.status!=="checked")return wiring;
  const bind=wiring.bind;
  need(semantics==="weighted"||semantics==="support","invalid world interpretation");
  const type=new Map();
  for(const [name,values] of Object.entries(sorts)){
   const base=Array.isArray(values)&&sort(values[0]);
   if(base){
    need(values.every(v=>sort(v)===base)&&new Set(values).size===values.length,"invalid finite sort "+name);
    const domain=new Set(values);
    type.set(name,{base,size:domain.size,values:[...domain],has:v=>domain.has(v)});
   }else{
    need(exactKeys(values,["domain"])&&["real","closed-real-interval"].includes(values.domain),"invalid declared sort "+name);
    const real=x=>typeof x==="number"&&Number.isFinite(x)&&!Object.is(x,-0);
    type.set(name,{base:values.domain,has:values.domain==="real"?real:
     x=>Array.isArray(x)&&x.length===2&&x.every(real)&&x[0]<=x[1]});
   }
  }
  const cellSort=new Map(Object.entries(cells));
  for(const [name,t] of cellSort)need(type.has(t),"unknown sort for cell "+name);
  const holes=[];
  const ready=Object.fromEntries(Object.entries(modules).map(([module,commands])=>{
   need(shape(commands),"invalid component "+module);
   return [module,Object.fromEntries(Object.entries(commands).map(([name,op])=>{
    const where=module+"."+name;
    need(shape(op)&&shape(op.read)&&shape(op.write),"invalid primitive interface "+where);
    const linked=Object.hasOwn(op,"provider"),expressed=Object.hasOwn(op,"law");
    const openCases=Object.hasOwn(op,"openCases");
    need(!openCases||op.openCases===true&&!linked&&!expressed&&semantics==="weighted","invalid open case declaration at "+where);
    need(Number(linked)+Number(expressed)+Number(Object.hasOwn(op,"cases"))===1&&
      (linked||expressed||Array.isArray(op.cases)),"expected one primitive law at "+where);
    const read=Object.keys(op.read).sort(),write=Object.keys(op.write).sort();
    const sample=Object.hasOwn(op,"sample")?op.sample:null;
    if(Object.hasOwn(op,"sample")){
     need(!linked&&Array.isArray(sample)&&sample.length===2&&
       typeof sample[0]==="string"&&sample[0].length&&!Object.hasOwn(op.read,sample[0])&&!Object.hasOwn(op.write,sample[0])&&
       typeof sample[1]==="string"&&type.get(sample[1])?.size!==undefined,"invalid local draw argument at "+where);
    }
    const inputSort=new Map(Object.entries(op.read));
    if(sample)inputSort.set(...sample);
    const inputNames=[...inputSort.keys()].sort();
    for(const [slot,t] of [...Object.entries(op.read),...Object.entries(op.write)]){
      need(type.has(t),"unknown sort at "+where+"."+slot);
      const connected=bind[module]?.[slot];
      if(connected!==undefined&&cellSort.has(connected))
       need(cellSort.get(connected)===t,"wrong cell sort at "+where+"."+slot);
      else holes.push({sort:"world-cell",module,op:name,slot,expectedSort:t});
    }
    const argumentsFit=data=>inputNames.every(k=>type.get(inputSort.get(k)).has(data[k]));
    const checkOutcome=row=>{
     need(shape(row)&&shape(row.patch)&&typeof row.label==="string","invalid successor at "+where);
     for(const [slot,v] of Object.entries(row.patch))
      need(Object.hasOwn(op.write,slot)&&type.get(op.write[slot]).has(v),"invalid write at "+where+"."+slot);
    };
    if(linked){
     const request=op.provider;
     const certified=request?.mode==="proof-regional-support";
     const projected=certified||request?.mode==="projected-support";
     need(exactKeys(request,projected?["id","revision","mode"]:["id","revision"])&&
      typeof request.id==="string"&&request.id.length&&typeof request.revision==="string"&&request.revision.length,
      "invalid provider reference at "+where);
     const supplied=providers instanceof Map?providers.get(request.id):undefined;
     if(!supplied||supplied.revision!==request.revision){
      holes.push({sort:"primitive implementation",module,op:name,id:request.id,revision:request.revision});
      return [name,{}];
     }
     if(semantics!=="support"||supplied.semantics!==semantics){
      holes.push({sort:"primitive interpretation",module,op:name,semantics,id:request.id});
      return [name,{}];
     }
     need((projected?typeof supplied.projectOutcomes==="function":typeof supplied.run==="function")&&
      (!Object.hasOwn(supplied,"analyze")||typeof supplied.analyze==="function")&&
      exactKeys(supplied.read,read)&&exactKeys(supplied.write,write)&&
      read.every(k=>supplied.read[k]===type.get(op.read[k]).base)&&
      write.every(k=>supplied.write[k]===type.get(op.write[k]).base),"provider interface mismatch at "+where);
     if(projected){
       usesProjectedOutcomes=true;
       need(!Object.hasOwn(supplied,"effects")&&!Object.hasOwn(supplied,"analyze"),
         "projected outcome provider needs separate effect qualification at "+where);
       const requested=projection?write.filter(slot=>projection.retained.includes(bind[module][slot])):null;
       let regional;
       if(certified){
         need(read.every(slot=>type.get(op.read[slot]).base==="closed-real-interval"),
           "regional proof needs closed real interval arguments at "+where);
         regional=prepareRegionalLaw(op.regionalLaw,read,checkOutcome);
         need(regional,"invalid authored affine branch cover at "+where);
       }
       warrants.push({component:module,operation:name,mode:certified?"checked-affine-cover":"assumed-outer-cover"});
       return [name,{read,write,run(data){
         need(argumentsFit(data),"arguments outside provider domain at "+where);
         const query={component:module,operation:name,revision:request.revision,
           inputs:read.map(slot=>[slot,structuredClone(data[slot])]),
           outputs:requested?.slice()??null,view:"joint-raw-report-and-patch"};
         const missing=()=>{
           const hole=new OpenKernelCase(module,name,data);
           hole.requires={sort:certified?"checked regional outcome certificate":"qualified projected outcome law",...query};
           throw hole;
         };
         if(!requested)return missing();
         if(certified){
           const rows=regionalConstraints(regional,query.inputs);
           if(!rows)return missing();
           query.regional=rows;
         }
         const answer=supplied.projectOutcomes(structuredClone(query));
         if(!answer||JSON.stringify(answer.query)!==JSON.stringify(query))return missing();
         if(certified){
           const certifiedRows=checkRegionalProjection(regional,query,answer);
           return certifiedRows?.length?certifiedRows:missing();
         }
         if(answer.status==="disabled")return Object.hasOwn(answer,"outcomes")?missing():null;
         if(answer.status!=="covered"||!Array.isArray(answer.outcomes)||!answer.outcomes.length)return missing();
         return Array.from(answer.outcomes,row=>{
           checkOutcome(row);
           need(Object.keys(row.patch).every(slot=>requested.includes(slot)),"projection returned an unrequested field at "+where);
           return {label:row.label,patch:{...row.patch}};
         });
       }}];
     }
     return [name,{read,write,effects:supplied.effects,analyze:supplied.analyze,run:data=>{
       need(argumentsFit(data),"arguments outside provider domain at "+where);
       const rows=supplied.run(data);
       if(rows===null)return null;
       need(Array.isArray(rows)&&rows.length,"provider returned no outcomes at "+where);
       return rows.map(row=>{checkOutcome(row);return row;});
     }}];
    }
    if(expressed){
     const use=op.law;
     need(!Object.hasOwn(op,"scale")&&exactKeys(use,["name","arguments"])&&
       typeof use.name==="string"&&use.name.length&&shape(use.arguments),"invalid deterministic law instance at "+where);
     if(!Object.hasOwn(laws,use.name)){
       holes.push({sort:"deterministic local law",module,op:name,name:use.name});return [name,{sample}];
     }
     let expanded;
     try {expanded=lawCases(laws[use.name],Object.fromEntries(inputSort),op.write,use.arguments,type,semantics);}
     catch(e){if(e instanceof LawError)throw new TableError(where+": "+e.message);throw e;}
     if(expanded.holes){holes.push(...expanded.holes.map(h=>({...h,module,op:name,law:use.name})));return [name,{sample}];}
     op={...op,cases:expanded.cases,scale:"1"};
    }
    need(inputNames.every(k=>type.get(inputSort.get(k)).size!==undefined),"table needs finite input domain at "+where);
    need(semantics==="support"||natural(op.scale)&&BigInt(op.scale)>0n,"invalid mass scale at "+where);
    const scale=semantics==="support"?1n:BigInt(op.scale),rows=new Map();
    for(const segment of op.cases){
      need(shape(segment)&&exactKeys(segment.when,inputNames),"invalid case arguments at "+where);
      const signature=inputNames.map(k=>segment.when[k]);
      need(argumentsFit(segment.when),"argument outside domain at "+where);
      const key=JSON.stringify(signature);
      need(!rows.has(key),"duplicate case at "+where);
      if(segment.disabled===true){
       need(!Object.hasOwn(segment,"outcomes"),"disabled case has outcomes at "+where);
       rows.set(key,null);continue;
      }
      need((segment.disabled===undefined||segment.disabled===false)&&Array.isArray(segment.outcomes)&&segment.outcomes.length,"enabled case lacks outcomes at "+where);
      const cooked=segment.outcomes.map(row=>{
       checkOutcome(row);
       need(semantics==="support"||natural(row.mass),"invalid outcome mass at "+where);
       return {label:row.label,patch:{...row.patch},mass:semantics==="support"?1n:BigInt(row.mass)};
      });
      if(semantics==="weighted")need(cooked.reduce((n,r)=>n+r.mass,0n)===scale,"unbalanced mass at "+where);
      rows.set(key,cooked);
    }
    const count=inputNames.reduce((n,k)=>n*BigInt(type.get(inputSort.get(k)).size),1n);
    if(BigInt(rows.size)!==count&&!openCases)holes.push({sort:"world-kernel-cases",module,op:name,supplied:rows.size,required:String(count)});
    return [name,{read,write,scale,sample,run:data=>{
     const key=JSON.stringify(inputNames.map(k=>data[k]));
     if(!argumentsFit(data))throw Error("world state outside declared input sorts at "+where);
     if(!rows.has(key)){
      if(openCases)throw new OpenKernelCase(module,name,Object.fromEntries(inputNames.map(k=>[k,data[k]])));
      throw Error("world state outside supplied kernel at "+where);
     }
     return rows.get(key);
    }}];
   }))];
  }));
  const resolvedSync={},commandScopes=new Map();
  for(const [name,s] of Object.entries(sync)){
   need(shape(s)&&Array.isArray(s.with)&&s.with.length>0&&s.with.every(p=>Array.isArray(p)&&(p.length===2||p.length===3)&&p.every(k=>typeof k==="string"&&k.length)),"invalid synchronization "+name);
   need(s.report===null||typeof s.report==="string","invalid report provider "+name);
   need(name!=="__proto__","invalid command name");
   const named=s.joint==="named-draw-product";
   const sources=new Map(),used=new Set();
   if(named){
    if(!Object.hasOwn(s,"draws"))holes.push({sort:"joint draw laws",name});
    else{
     need(shape(s.draws)&&Object.keys(s.draws).length>0,"expected a nonempty draw declaration at "+name);
     for(const [id,d] of Object.entries(s.draws)){
      if(semantics==="support"){
       need(id.length&&exactKeys(d,["sort","values"])&&typeof d.sort==="string"&&
        type.get(d.sort)?.size!==undefined&&Array.isArray(d.values)&&d.values.length>0&&
        new Set(d.values).size===d.values.length&&d.values.every(v=>type.get(d.sort).has(v)),
        "invalid unweighted draw support at "+name+"."+id);
       sources.set(id,{sort:d.sort,scale:1n,weights:d.values.map(value=>({value,mass:1n}))});
       continue;
      }
      need(id.length&&exactKeys(d,["sort","scale","weights"])&&typeof d.sort==="string"&&
       type.get(d.sort)?.size!==undefined&&natural(d.scale)&&BigInt(d.scale)>0n&&Array.isArray(d.weights),"invalid draw law at "+name+"."+id);
      const domain=type.get(d.sort),seen=new Set(),scale=BigInt(d.scale);
      const weights=d.weights.map(row=>{
       need(exactKeys(row,["value","mass"])&&domain.has(row.value)&&!seen.has(row.value)&&natural(row.mass),"invalid draw row at "+name+"."+id);
       seen.add(row.value);
       return {value:row.value,mass:BigInt(row.mass)};
      });
      need(seen.size===domain.size&&weights.reduce((n,r)=>n+r.mass,0n)===scale,"incomplete or unbalanced draw law at "+name+"."+id);
      sources.set(id,{sort:d.sort,scale,weights});
     }
    }
   }else need(!Object.hasOwn(s,"draws")&&s.with.every(p=>p.length===2),"draw declarations require an explicit joint draw law");
   for(const [module,op,draw] of s.with){
    if(!Object.hasOwn(ready,module)||!Object.hasOwn(ready[module],op)){
     holes.push({sort:"world-command",module,op});continue;
    }
    const actual=ready[module][op].sample;
    if(!actual){need(draw===undefined,"unexpected draw binding at "+name+"."+module);continue;}
    const law=sources.get(draw);
    if(!named||!law){holes.push({sort:"qualified command-local draw",name,module,op,draw:draw??null,expectedSort:actual[1]});continue;}
    need(law.sort===actual[1],"wrong draw sort at "+name+"."+module);
    used.add(draw);
   }
   if(named&&holes.length===0)need(used.size===sources.size,"unused declared draw at "+name);
   resolvedSync[name]={...s,...(named?{sources:[...sources]}:{})};
   if(captureScopes&&!holes.length&&s.with.every(([module,op])=>
     !Object.hasOwn(modules[module][op],"provider")&&!Object.hasOwn(modules[module][op],"openCases"))){
     // Resolved binding values, joint draws, shared data types, ordered
     // synchronization and the actual primitive definitions supply the law.
     commandScopes.set(name,{s,semantics,sorts,cells,laws,
       primitives:s.with.map(([module,op])=>{
         const p=ready[module][op];
         return [modules[module][op],[...p.read,...p.write].map(port=>[port,bind[module]?.[port]])];
       })});
   }
  }
  if(holes.length)return {status:"unresolved",holes};
  const lowered=assemble({modules:ready,bind,sync:resolvedSync,semantics});
  if(lowered.status!=="checked")return lowered;
  return {status:"checked",wiring:wiring.derived,usesProjectedOutcomes,warrants,...(captureScopes?{commandScopes}:{}),world:{...lowered.world,stateFields:Object.fromEntries([...cellSort].map(([name,t])=>[name,type.get(t).base]))}};
 }catch(e){if(e instanceof TableError)return {status:"invalid-world",reason:e.message};throw e;}
}
export {elaborateWorldTables,TableError};
