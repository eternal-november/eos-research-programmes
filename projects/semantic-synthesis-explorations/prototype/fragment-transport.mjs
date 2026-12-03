import {deriveInstalledFragment} from "./fragment-law.mjs";
import {installStream} from "./installed-stream.mjs";
import {buildChecked,enumerateCheckedCandidates} from "./verify-installed.mjs";

const scalar=x=>x===null||typeof x==="string"||typeof x==="boolean"||Number.isSafeInteger(x)&&!Object.is(x,-0);
const strings=x=>Array.isArray(x)&&Array.from(x).every(y=>typeof y==="string");
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const fraction=(n,d)=>{const g=gcd(n,d);return {n:String(n/g),d:String(d/g)};};
const unresolved=requires=>({status:"unresolved",requires});

// Transport at a named terminal cut. This is an authored view of the
// observation interface, never a query on the modeled hidden state.
function observationProjection(spec){
 if(!spec||!["cuts","return"].includes(spec.packing)||!Array.isArray(spec.labels))return null;
 const rules=new Map();
 for(const row of spec.labels){
   if(!Array.isArray(row)||row.length!==2||typeof row[0]!=="string"||
      (row[1]!==null&&typeof row[1]!=="string")||rules.has(row[0]))return null;
   rules.set(...row);
 }
 return vectors=>{
   const mapped=[];
   for(const input of vectors){
     if(!strings(input))return null;
     const output=[];
     for(const report of input){
       if(!rules.has(report))return null;
       if(rules.get(report)!==null)output.push(rules.get(report));
     }
     mapped.push(output);
   }
   return spec.packing==="cuts"?mapped:mapped.flat();
 };
}

function projectLaw(rows,view,returnFields,semantics){
 const weights=new Map();
 let denominator=null;
 for(const row of rows){
   if(row.kind!=="terminal-cut"||!Array.isArray(row.state.pending)||row.state.pending.length)
     return unresolved("settled fragment boundary");
   const returned=row.state.x;
   if(returnFields.some(field=>!returned||!Object.hasOwn(returned,field)||!scalar(returned[field])))
     return unresolved("declared scalar return view");
   let delivered;
   try{delivered=view(row.protocol.map(step=>JSON.parse(step.report)));}catch{return unresolved("qualified delivered report vector");}
   if(delivered===null)return unresolved("total declared report view");
   const key=JSON.stringify([delivered,returnFields.map(field=>returned[field])]);
   if(semantics==="weighted"){
     if(denominator===null)denominator=row.mass.d;
     if(row.mass.d!==denominator)return {status:"invalid-fragment-evidence"};
   }
   weights.set(key,(weights.get(key)??0n)+(semantics==="weighted"?row.mass.n:1n));
 }
 return {status:"projected",weights,denominator};
}

function checkComparedFragments(native,reference,scope){
 if(native.semantics!==reference.semantics||
    native.interpretation!=="exact"||reference.interpretation!=="exact")
   return unresolved("same exact finite interpretation on both sides");
 const near=native.initial(), far=reference.initial(), semantics=native.semantics;
 if(!scope||!strings(scope.returnFields)||new Set(scope.returnFields).size!==scope.returnFields.length||
    !Array.isArray(scope.entryPairs)||scope.entryPairs.length!==near.length||
    scope.nativeView?.packing!==scope.referenceView?.packing)return unresolved("entry correspondence and terminal view");
 const p=observationProjection(scope.nativeView),q=observationProjection(scope.referenceView);
 if(!p||!q)return unresolved("declared report views");
 const seen=new Set(), seenFar=new Set(), checks=[];
 for(const pair of scope.entryPairs){
   if(!Array.isArray(pair)||pair.length!==2||!pair.every(Number.isSafeInteger))return unresolved("indexed entry pairs");
   const [i,j]=pair;
   if(!Object.hasOwn(near,i)||!Object.hasOwn(far,j)||seen.has(i)||near[i].g!==far[j].g)
     return unresolved("complete, scenario-aligned entry pairs");
   if(semantics==="weighted"&&seenFar.has(j))return unresolved("one-to-one weighted entry correspondence");
   seen.add(i);seenFar.add(j);
   const L=projectLaw(native.exits(i),p,scope.returnFields,semantics);
   if(L.status!=="projected")return L;
   const R=projectLaw(reference.exits(j),q,scope.returnFields,semantics);
   if(R.status!=="projected")return R;
   if(semantics==="support"){
     const absent=[...L.weights.keys()].find(key=>!R.weights.has(key));
     if(absent!==undefined)
       return {status:"incompatible",reason:"native projected exit missing",entry:i,view:JSON.parse(absent)};
     checks.push({entry:i,reference:j});
   }else{
     // Equality of the declared view induces equivalence classes. The
     // most jointly matchable mass is the sum of their marginal minima.
     let matched=0n,eventNative=0n,eventReference=0n;
     const event=[],d=L.denominator*R.denominator;
     for(const [key,w] of L.weights){
       const a=w*R.denominator,b=(R.weights.get(key)??0n)*L.denominator;
       matched+=a<b?a:b;
       if(a>b){event.push(JSON.parse(key));eventNative+=a;eventReference+=b;}
     }
     checks.push({entry:i,reference:j,defect:fraction(d-matched,d),...(event.length?{
       witness:{event,nativeMass:fraction(eventNative,d),referenceMass:fraction(eventReference,d)}
     }:{})});
   }
 }
 if(semantics==="weighted"){
   // Reject silently different initial populations even when all
   // conditional exit laws agree. Group numbers are proof indices only.
   if(seenFar.size!==far.length)return unresolved("complete weighted reference entry correspondence");
   const byGroup=xs=>{
     const mass=new Map();
     for(const z of xs)mass.set(z.g,(mass.get(z.g)??0n)+z.w);
     return mass;
   };
   const U=byGroup(near),V=byGroup(far);
   if(scope.entryPairs.some(([i,j])=>near[i].w*V.get(far[j].g)!==far[j].w*U.get(near[i].g)))
     return {status:"incompatible",reason:"entry law differs"};
   // Composition through the existing runner is exact-only: a positive
   // defect does not establish behavior of the caller on an unmatched exit.
   if(checks.some(({defect})=>defect.n!=="0"))
     return {status:"incompatible",reason:"weighted exit law differs",checks};
 }
 return {status:"compared",semantics,checks};
}

// Verify original sources before trusting either exit law. Selection is
// over whole native fragments, never over the proof-only entry index.
function chooseFragmentTransport(reference,nativeInput,images,scope){
 let boundScope;
 try{boundScope=structuredClone(scope);}catch{return unresolved("serializable transport scope");}
 if(!Array.isArray(images)||!images.length)return unresolved("declared native fragments");
 const upper=deriveInstalledFragment(reference.input,reference.artifact);
 if(upper.status!=="derived")return {...upper,side:"reference"};
 const rejected=[];
 for(const [index,artifact] of images.entries()){
   const native=deriveInstalledFragment(nativeInput,artifact);
   if(native.status!=="derived"){rejected.push({index,reason:native.verification??native.status});continue;}
   const proof=checkComparedFragments(native,upper,boundScope);
   if(proof.status!=="compared"){rejected.push({index,...proof});continue;}
   const saved={image:native.program(),receipt:native.receipt(),claimed:native.claimed()};
   // Recheck the selected image at the host endpoint; collect only its
   // actual observations and return their declared view. Never read
   // terminal proof fields or an invisible model-entry index at runtime.
   const stream=installStream(nativeInput,saved);
   if(stream.status!=="ready"){rejected.push({index,reason:stream.status});continue;}
   const view=observationProjection(boundScope.nativeView), vectors=[];
   let current=stream.current(), result=null;
   function present(){
     if(current.status!=="done")return current;
     if(!result){
       const observation=view(vectors);
       result=observation===null?{status:"outside-contract"}:{status:"returned",observation,steps:current.steps};
     }
     return structuredClone(result);
   }
   return {status:"ready",selection:index,checks:proof.checks,
     current:present,
     receive(delivered){
       if(current.status!=="command")return present();
       current=stream.receive(delivered);
       if(current.status==="command"||current.status==="done")vectors.push(structuredClone(delivered));
       return present();
     }};
 }
 return {status:"no-certified-fragment",rejected};
}
// The source and the target determine candidate executables. Do not ask an
// adapter or a caller to hard-code a bank of compatible native behaviors.
function synthesizeFragmentTransport(referenceInput,nativeInput,scope){
 const reference=buildChecked(referenceInput);
 if(reference.status!=="emitted")return {...reference,side:"reference"};
 const native=enumerateCheckedCandidates(nativeInput);
 if(native.status!=="enumerated")return {...native,side:"native"};
 if(!native.images.length)return {status:"no-certified-fragment",blocked:native.blocked};
 const result=chooseFragmentTransport({input:referenceInput,artifact:reference},nativeInput,native.images,scope);
 return {...result,enumerated:native.images.length};
}
export {chooseFragmentTransport,synthesizeFragmentTransport};
