import {deferredBound} from "./edge-rules.mjs";

// An omitted case in an explicitly partial law is not a disabled command.
class OpenKernelCase extends Error {
 constructor(module,operation,args){
  super("open world case at "+module+"."+operation);
  this.requires={sort:"world-kernel-case",component:module,operation,arguments:structuredClone(args)};
 }
}

function assemble({modules,bind,sync,semantics}){
 if(semantics!=="weighted"&&semantics!=="support")throw Error("Unknown world interpretation");
 const clauses={}, holes=[], scopes=new Map();
 for(const [name,{with:parts,report,joint,sources=[]}] of Object.entries(sync)){
  if(parts.length>1&&joint!=="product"&&joint!=="named-draw-product")holes.push({sort:"declared joint outcome law",name});
  const entries=[], measures=new Map();
  for(const [module,op,draw] of parts){
   const def=modules[module]?.[op], link=bind[module]??{};
   if(!def){holes.push({sort:"world-command",module,op});continue;}
   for(const slot of [...def.read,...def.write])if(typeof link[slot]!=="string")holes.push({sort:"world-cell",module,op,slot});
   const local=new Set();
   for(const [measure,spec] of Object.entries(def.effects??{})){
    const admissible=(paths,slots)=>Array.isArray(paths)&&paths.every(path=>
     Array.isArray(path)&&path.length>0&&path.every(k=>typeof k==="string"&&k.length)&&slots.includes(path[0]));
    const lift=paths=>paths.map(([slot,...rest])=>["x",link[slot],...rest]);
    if(!spec||typeof spec.contract!=="string"||!spec.contract||
       typeof spec.revision!=="string"||!spec.revision||
       !admissible(spec.before,def.read)||!admissible(spec.after,def.write)||
       spec.before.length+spec.after.length===0){
     holes.push({sort:"component-effect-scope",name,module,op,measure});continue;
    }
    if(measures.has(measure)){
     holes.push({sort:"unique effect-bound producer",name,measure});continue;
    }
    local.add(measure);
    measures.set(measure,{contract:spec.contract,revision:spec.revision,
     before:lift(spec.before),after:lift(spec.after)});
   }
   entries.push({module,op,def,link,local,draw});
  }
  const writes=entries.flatMap(({def,link})=>def.write.map(key=>link[key])).filter(Boolean);
  if(new Set(writes).size!==writes.length)holes.push({sort:"unique writer",name});
  if(report!==null&&entries.filter(e=>e.module===report).length!==1)holes.push({sort:"report provider",name,report});
  clauses[name]={entries,report,measures,sources};
  if(measures.size)scopes.set(name,Object.fromEntries(measures));
 }
 if(holes.length)return {status:"unresolved",holes};
 const ops={}, kernels={};
 for(const [name,{entries,report,measures,sources}] of Object.entries(clauses)){
  // This product is over distinct authored source names, not the consumers.
  // Each name is sampled once within this execution of the command.
  const draws=sources.reduce((as,[id,{scale,weights}])=>as.flatMap(a=>weights.filter(w=>w.mass>0n).map(w=>({
    values:{...a.values,[id]:w.value},mass:a.mass*w.mass,scale:a.scale*scale
  }))),[{values:{},mass:1n,scale:1n}]);
  const jointRows=z=>{
   const mixed=[];
   for(const assignment of draws){
   let joint=[{patch:{},label:"ack",mass:assignment.mass,scale:assignment.scale,evidence:{}}];
   for(const {module,op,def,link,local,draw} of entries){
    const data=Object.fromEntries(def.read.map(k=>{
      if(!Object.hasOwn(z.x,link[k]))throw Error("missing cell "+link[k]);
      return [k,z.x[link[k]]];
    }));
    if(def.sample)Object.defineProperty(data,def.sample[0],{value:assignment.values[draw],enumerable:true});
    const raw=def.run(data);
    if(raw===null)return null;
    if(!raw.length)throw Error("empty");
    const scale=semantics==="weighted"?def.scale:1n;
    if(typeof scale!=="bigint"||scale<1n)throw Error("Invalid local denominator");
    const converted=raw.map(({label,patch,mass,edgeEvidence})=>{
      const n=semantics==="weighted"?mass:1n;
      if(typeof n!=="bigint"||n<0n||Object.keys(patch).some(k=>!def.write.includes(k)))throw Error("invalid rows");
      if(module===report&&typeof label!=="string")throw Error("missing label");
      // Legacy unscoped measures are left alone. A composed scope belongs
      // only to its declared local producer, even under a command alias.
      const evidence=measures.size?Object.fromEntries(Object.entries(edgeEvidence??{}).flatMap(([measure,claim])=>{
       if(!measures.has(measure))return [[measure,claim]];
       return local.has(measure)&&claim?.operation===op?[[measure,{...claim,operation:name}]]:[];
      })):(edgeEvidence??{});
      if(def.analyze){
       // Project the provider's own declared dependencies; never pass a
       // goal, target address, controller policy or unrelated shared state.
       const scoped=(paths,successor)=>paths.map(([slot,...rest])=>{
        const root=successor&&Object.hasOwn(patch,slot)?patch[slot]:z.x[link[slot]];
        return rest.reduce((v,k)=>v&&typeof v==="object"&&Object.hasOwn(v,k)?v[k]:undefined,root);
       });
       for(const measure of local){
        if(Object.hasOwn(evidence,measure))continue;
        const spec=def.effects[measure];
        const request=structuredClone({operation:op,measure,contract:spec.contract,revision:spec.revision,
          before:scoped(spec.before,false),after:scoped(spec.after,true)});
        evidence[measure]=deferredBound(()=>{
         const claim=def.analyze(structuredClone(request));
         return claim?.operation===op?{...claim,operation:name}:null;
        });
       }
      }
      return {label,n,evidence,patch:Object.fromEntries(Object.entries(patch).map(([k,v])=>[link[k],v]))};
    });
    if(semantics==="weighted"&&converted.reduce((v,o)=>v+o.n,0n)!==scale)throw Error("mass");
    joint=joint.flatMap(a=>converted.map(b=>{
      if(Object.keys(b.evidence).some(k=>Object.hasOwn(a.evidence,k)))throw Error("multiple producers for one effect bound");
      return {patch:{...a.patch,...b.patch},label:module===report?b.label:a.label,mass:a.mass*b.n,scale:a.scale*scale,evidence:{...a.evidence,...b.evidence}};
    }));
   }
   for(const row of joint)mixed.push(row);
   }
   return mixed;
  };
  ops[name]=z=>jointRows(z)?.map(a=>{
     const w=z.w*a.mass;
     if(w%a.scale!==0n)throw Error("insufficient integer units");
     return [a.label,{...z,w:w/a.scale,x:{...z.x,...a.patch},...(Object.keys(a.evidence).length?{edgeEvidence:a.evidence}:{})}];
   })??null;
  // The assembled law before choosing integer population units. This is
  // an analysis operation, not a controller report or a runtime action.
  kernels[name]=x=>{
   const rows=jointRows({x});
   return rows===null?null:rows.map(r=>({label:r.label,x:{...x,...r.patch},n:r.mass,d:r.scale,
     qualifiedEffects:Object.keys(r.evidence).length!==0}));
  };
 }
 const footprints=Object.fromEntries(Object.entries(clauses).map(([name,{entries}])=>[name,{
   reads:[...new Set(entries.flatMap(({def,link})=>def.read.map(k=>link[k])))].sort(),
   writes:[...new Set(entries.flatMap(({def,link})=>def.write.map(k=>link[k])))].sort()
 }]));
 return {status:"checked",world:{ops,kernels,footprints,...(scopes.size?{effectEvidence:Object.fromEntries(scopes)}:{})}};
}

export {assemble,OpenKernelCase};
