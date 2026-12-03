// Scoped reuse for exact authored command laws. Never key opaque callbacks
// or policy choices by name. Rows are conditional on the complete raw input;
// target delivery, monitor and budget reasoning still run after this layer.
function dataKey(x){
 if(x===null)return "null";
 if(x===undefined)return "undefined";
 if(typeof x==="bigint")return "integer:"+x;
 if(typeof x==="number"){
   if(!Number.isFinite(x))throw Error("nonfinite field");
   return "number:"+(Object.is(x,-0)?"-0":String(x));
 }
 if(typeof x==="string"||typeof x==="boolean")return JSON.stringify(x);
 if(Array.isArray(x)&&Object.getPrototypeOf(x)===Array.prototype&&Reflect.ownKeys(x).length===x.length+1&&
    Array.from({length:x.length},(_,i)=>Object.getOwnPropertyDescriptor(x,i)).every(d=>d?.enumerable&&Object.hasOwn(d,"value")))
   return "["+x.map(dataKey).join(",")+"]";
 if(typeof x==="object"&&Object.getPrototypeOf(x)===Object.prototype&&Reflect.ownKeys(x).every(k=>
    typeof k==="string"&&Object.getOwnPropertyDescriptor(x,k)?.enumerable&&Object.hasOwn(Object.getOwnPropertyDescriptor(x,k),"value")))
   return "{"+Object.keys(x).map(k=>JSON.stringify(k)+":"+dataKey(x[k])).join(",")+"}";
 throw Error("outside plain data");
}

function makeAnchorRows(limit=5000){
 const rows=new Map(), reuse=new Map();
 function use(input,scopes,phase){
   if(!scopes||phase==="revision"&&rows.size===0)return input;
   const ops=Object.fromEntries(Object.entries(input.world.ops).map(([name,run])=>{
     if(!scopes.has(name))return [name,run];
     let law;
     try{law=dataKey([name,scopes.get(name)]);}catch{return [name,run];}
     return [name,z=>{
       let key;
       try{key=law+" "+dataKey(z);}catch{return run(z);}
       if(phase==="revision"&&rows.has(key)){
         reuse.set(name,(reuse.get(name)??0)+1);
         return structuredClone(rows.get(key));
       }
       const result=run(z);
       if(phase==="anchor"&&rows.size<limit)rows.set(key,structuredClone(result));
       return result;
     }];
   }));
   return {...input,world:{...input.world,ops}};
 }
 return {use,reuse:()=>Object.fromEntries(reuse)};
}
export {makeAnchorRows};
