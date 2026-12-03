import {elaborateBindings} from "./core.mjs";

// An equality is a supplied wiring fact, not a claim that matching sorts
// imply identity. An unanchored class stays open even with one named cell.
function resolveSameCells(world){
 if(!Object.hasOwn(world,"sameCells"))return {status:"checked",bind:world.bind,derived:[]};
 const fail=reason=>({status:"invalid-world",reason});
 if(!Array.isArray(world.sameCells))return fail("invalid same-cell declarations");
 const ports=new Map(), equalities=[];
 const key=port=>JSON.stringify(port);
 const cellSort=port=>{
   const [module,slot]=port,ops=world.modules[module];
   if(!Object.hasOwn(world.modules,module)||!ops||typeof ops!=="object")return null;
   const types=new Set();
   for(const command of Object.values(ops))
    for(const face of [command?.read,command?.write])
     if(face&&Object.hasOwn(face,slot))types.add(face[slot]);
   return types.size===1?[...types][0]:null;
 };
 for(const pair of world.sameCells){
   if(!Array.isArray(pair)||pair.length!==2||pair.some(port=>!Array.isArray(port)||
      port.length!==2||port.some(part=>typeof part!=="string"||!part.length)))
    return fail("invalid same-cell equation");
   const sorts=pair.map(cellSort);
   if(!sorts[0]||sorts[0]!==sorts[1]||!Object.hasOwn(world.sorts,sorts[0]))
    return fail("incompatible or undeclared ports in same-cell equation");
   for(const port of pair)ports.set(key(port),{port,sort:sorts[0]});
   equalities.push(pair.map(key));
 }
 const open=new Map(),domains={},requirements={},anchors=new Map();
 for(const [id,{port:[module,slot],sort}] of ports){
   const provided=world.bind[module];
   if(provided&&Object.hasOwn(provided,slot)){
    const cell=provided[slot];
    if(typeof cell!=="string"||!Object.hasOwn(world.cells,cell)||world.cells[cell]!==sort)
     return fail("invalid same-cell anchor");
    domains[id]=[cell];anchors.set(id,cell);
   }else{
    if(!open.has(sort))open.set(sort,Symbol(sort));
    domains[id]=[...Object.keys(world.cells).filter(c=>world.cells[c]===sort),open.get(sort)];
   }
   requirements[id]={sort:"named world cell",module,slot,expectedSort:sort};
 }
 const found=elaborateBindings({domains,equalities,requirements});
 if(found.status==="inconsistent")return fail("conflicting named cells in same-cell declarations");
 const unresolved=[...ports.keys()].filter(id=>typeof found.lookup[id]!=="string");
 if(unresolved.length)return {status:"unresolved",holes:unresolved.map(id=>requirements[id])};
 const graph=new Map([...ports.keys()].map(id=>[id,[]]));
 for(const [a,b] of equalities){graph.get(a).push(b);graph.get(b).push(a);}
 let bind=world.bind;const derived=[];
 for(const [id,{port:[module,slot]}] of ports){
   if(anchors.has(id))continue;
   const queue=[[id]],seen=new Set([id]);
   let witness;
   for(let i=0;i<queue.length;i++){
    const path=queue[i],last=path.at(-1);
    if(anchors.has(last)){witness=path;break;}
    for(const other of graph.get(last))if(!seen.has(other)){
     seen.add(other);queue.push([...path,other]);
    }
   }
   if(!witness||anchors.get(witness.at(-1))!==found.lookup[id])throw Error("no same-cell anchor");
   bind={...bind,[module]:{...bind[module],[slot]:found.lookup[id]}};
   derived.push({module,slot,cell:found.lookup[id],through:witness.map(at=>ports.get(at).port)});
 }
 return {status:"checked",bind,derived};
}

export {resolveSameCells};
