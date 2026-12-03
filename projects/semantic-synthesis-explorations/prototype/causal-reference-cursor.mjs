// A finite, checked reference language. Each current cursor describes
// proof possibilities for one concrete native history, not one observed
// history. The caller must not expose this proof cursor as an observation.
const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const own=(x,k)=>obj(x)&&Object.hasOwn(x,k);
const name=x=>typeof x==="string"&&x.length>0;
const scalar=x=>typeof x==="boolean"||typeof x==="string"||
  Number.isSafeInteger(x)&&!Object.is(x,-0);
const bad=(reason)=>({status:"invalid-causal-comparison",reason});
function decodeComparison(data,reference,native){
 const keys=["commands","fields","nativeReports","referenceReports"];
 if(!obj(data)||Object.keys(data).length!==keys.length||!keys.every(k=>own(data,k)))
   return bad("expected declared command, report and cut-field comparison");
 if(!Array.isArray(data.fields)||data.fields.length>64||!obj(data.commands)||
    !obj(data.referenceReports)||!obj(data.nativeReports))
   return bad("invalid causal comparison fields or maps");
 const left=new Set(),right=new Set();
 for(const field of data.fields){
   if(!Array.isArray(field)||field.length!==2||!field.every(name))return bad("invalid cut field pair");
   const [x,y]=field;
   if(left.has(x)||right.has(y)||!own(reference.fields,x)||!own(native.fields,y)||
      reference.fields[x]!==native.fields[y]||!["bool","int","text"].includes(native.fields[y]))
     return bad("expected distinct corresponding scalar fields of the same type");
   left.add(x);right.add(y);
 }
 const commands=new Map(Object.entries(data.commands));
 if(commands.size!==native.commands.length||!native.commands.every(c=>commands.has(c))||
    ![...commands.values()].every(c=>reference.commands.includes(c)))
   return bad("every compared native command needs a declared reference command");
 function reportMap(o){
   const m=new Map(Object.entries(o));
   if(![...m.values()].every(v=>v===null||typeof v==="string"))
     throw Error("comparison reports must use labels or explicit omission");
   return m;
 }
 function view(x,fields){
   return fields.map(([k,sort])=>{
     const v=own(x,k)?x[k]:null;
     const actual=typeof v==="boolean"?"bool":typeof v==="string"?"text":
       Number.isSafeInteger(v)&&!Object.is(v,-0)?"int":null;
     if(!scalar(v)||actual!==sort)throw Error("missing or mistyped protected field at actual cut: "+k);
     return v;
   });
 }
 function reportView(encoded,labels){
   const parsed=JSON.parse(encoded);
   if(!Array.isArray(parsed)||!parsed.every(x=>typeof x==="string"))throw Error("expected delivered report vector");
   return parsed.flatMap(x=>{
     if(!labels.has(x))throw Error("missing comparison for delivered report: "+x);
     const answer=labels.get(x);
     return answer===null?[]:[answer];
   });
 }
 try{
   const r=reportMap(data.referenceReports),n=reportMap(data.nativeReports);
   const R=[...left].map(k=>[k,reference.fields[k]]),
     N=[...right].map(k=>[k,native.fields[k]]);
   const root=(group,x,fields)=>JSON.stringify([group,view(x,fields)]);
   const letter=(command,encoded,state,fields,labels)=>
     JSON.stringify([command,reportView(encoded,labels),view(state,fields)]);
   return {status:"checked-causal-alphabet",
     referenceRoot:z=>root(z.g,z.x,R),
     nativeRoot:z=>root(z.g,z.x,N),
     referenceLetter:(op,o,z)=>letter(op,o,z.x,R,r),
     nativeLetter:(op,o,z)=>letter(commands.get(op),o,z.x,N,n)};
 }catch(e){return bad(e.message);}
}

// Build a prefix language from successful old proof paths. A merged prefix
// carries the union of its admissible suffixes, but the admitting root
// keeps scenario and the protected entry coordinate.
function deriveReferenceCursor(initial,calls,alphabet){
 const rows=[],starts=new Map();
 function fresh(){
   if(rows.length>=50000)throw Error("reference language budget");
   rows.push({accept:false,next:new Map()});
   return rows.length-1;
 }
 for(const {entry,protocol,cutStates,state} of calls){
   if(!Object.hasOwn(initial,entry)||!Array.isArray(protocol)||
      !Array.isArray(cutStates)||cutStates.length!==protocol.length+1||
      !Array.isArray(state.pending)||state.pending.length)
     throw Error("checked and settled reference path required");
   const root=alphabet.referenceRoot({g:initial[entry].g,x:cutStates[0]});
   if(!starts.has(root))starts.set(root,fresh());
   let pc=starts.get(root);
   for(const [i,{command,report}] of protocol.entries()){
     const key=alphabet.referenceLetter(command,report,{x:cutStates[i+1]});
     if(!rows[pc].next.has(key))rows[pc].next.set(key,fresh());
     pc=rows[pc].next.get(key);
   }
   rows[pc].accept=true;
 }
 if(!rows.length)throw Error("empty reference language");
 return {
   start:z=>starts.get(alphabet.nativeRoot(z))??null,
   advance:(pc,op,o,z)=>pc===null?null:rows[pc].next.get(alphabet.nativeLetter(op,o,z))??null,
   canReturn:(pc,z)=>pc!==null&&rows[pc].accept&&Array.isArray(z.pending)&&z.pending.length===0,
   nodes:rows.length
 };
}
export {decodeComparison,deriveReferenceCursor};
