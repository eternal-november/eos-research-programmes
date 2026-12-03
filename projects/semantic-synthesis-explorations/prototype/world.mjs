function assemble({modules,bind,sync,semantics}){
 if(semantics!=="weighted"&&semantics!=="support")throw Error("Unknown world interpretation");
 const clauses={}, holes=[];
 for(const [name,{with:parts,report,joint}] of Object.entries(sync)){
  if(parts.length>1&&joint!=="product")holes.push({sort:"declared joint outcome law",name});
  const entries=[];
  for(const [module,op] of parts){
   const def=modules[module]?.[op], link=bind[module]??{};
   if(!def){holes.push({sort:"world-command",module,op});continue;}
   for(const slot of [...def.read,...def.write])if(typeof link[slot]!=="string")holes.push({sort:"world-cell",module,op,slot});
   entries.push({module,def,link});
  }
  const writes=entries.flatMap(({def,link})=>def.write.map(key=>link[key])).filter(Boolean);
  if(new Set(writes).size!==writes.length)holes.push({sort:"unique writer",name});
  if(report!==null&&entries.filter(e=>e.module===report).length!==1)holes.push({sort:"report provider",name,report});
  clauses[name]={entries,report};
 }
 if(holes.length)return {status:"unresolved",holes};
 const ops={};
 for(const [name,{entries,report}] of Object.entries(clauses)){
  ops[name]=z=>{
   let joint=[{patch:{},label:"ack",mass:1n,scale:1n,evidence:{}}];
   for(const {module,def,link} of entries){
    const data=Object.fromEntries(def.read.map(k=>{
      if(!Object.hasOwn(z.x,link[k]))throw Error("missing cell "+link[k]);
      return [k,z.x[link[k]]];
    }));
    const raw=def.run(data);
    if(raw===null)return null;
    if(!raw.length)throw Error("empty");
    const scale=semantics==="weighted"?def.scale:1n;
    if(typeof scale!=="bigint"||scale<1n)throw Error("Invalid local denominator");
    const converted=raw.map(({label,patch,mass,edgeEvidence})=>{
      const n=semantics==="weighted"?mass:1n;
      if(typeof n!=="bigint"||n<0n||Object.keys(patch).some(k=>!def.write.includes(k)))throw Error("invalid rows");
      if(module===report&&typeof label!=="string")throw Error("missing label");
      return {label,n,evidence:edgeEvidence??{},patch:Object.fromEntries(Object.entries(patch).map(([k,v])=>[link[k],v]))};
    });
    if(semantics==="weighted"&&converted.reduce((v,o)=>v+o.n,0n)!==scale)throw Error("mass");
    joint=joint.flatMap(a=>converted.map(b=>{
      if(Object.keys(b.evidence).some(k=>Object.hasOwn(a.evidence,k)))throw Error("multiple producers for one effect bound");
      return {patch:{...a.patch,...b.patch},label:module===report?b.label:a.label,mass:a.mass*b.n,scale:a.scale*scale,evidence:{...a.evidence,...b.evidence}};
    }));
   }
   return joint.map(a=>{
     const w=z.w*a.mass;
     if(w%a.scale!==0n)throw Error("insufficient integer units");
     return [a.label,{...z,w:w/a.scale,x:{...z.x,...a.patch},...(Object.keys(a.evidence).length?{edgeEvidence:a.evidence}:{})}];
   });
  };
 }
 return {status:"checked",world:{ops}};
}

export {assemble};
