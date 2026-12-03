import {one,zero,neg,show} from "./rational.mjs";
import {parseLinearRat,linearBudget,project,together,complement,certificateOfEmpty,checkEmptyCertificate} from "./linear-projection.mjs";

const rec=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const keys=(x,expected)=>rec(x)&&Object.keys(x).length===expected.length&&expected.every(k=>Object.hasOwn(x,k));
const width=x=>Number.isSafeInteger(x)&&x>0&&x<=8;
const ensure=(truth,message)=>{if(!truth)throw Error(message);};
const vars=(name,t,n)=>Array.from({length:n},(_,i)=>name+t+"_"+i);
const decodeVector=(xs,n)=>{
 ensure(Array.isArray(xs)&&xs.length===n,"wrong rational vector length");
 return Array.from(xs,x=>{
   const q=parseLinearRat(x);ensure(q,"expected exact signed rational string");return q;
 });
};
const sparse=(names,q)=>new Map(names.flatMap((k,i)=>q[i].n===0n?[]:[[k,q[i]]]));
function decodeRelation(value,names,tick){
 ensure(Array.isArray(value)&&value.length<=4096,"expected finite disjunction of affine systems");
 return Array.from(value,clause=>{
   ensure(Array.isArray(clause)&&clause.length<=4096,"invalid affine conjunction");
   tick(1+clause.length*Math.max(1,names.length));
   return Array.from(clause,r=>{
     ensure(keys(r,["coef","bound","strict"])&&typeof r.strict==="boolean","invalid affine row");
     const b=parseLinearRat(r.bound);ensure(b,"invalid rational bound");
     return {a:sparse(names,decodeVector(r.coef,names.length)),b,strict:r.strict};
   });
 });
}
function readRationalJob(job,tick){
 ensure(keys(job,["kind","world","target","specification"])&&job.kind==="rational-feedback",
   "expected exact rational feedback problem");
 const W=job.world,T=job.target,S=job.specification;
 ensure(keys(W,["state","initial","steps"])&&keys(T,["report","argument","addresses","allowed"])&&
   keys(S,["safe","goal"])&&width(W.state)&&width(T.report)&&width(T.argument),"invalid typed dynamics or interface");
 const N=W.steps?.length;
 ensure(Array.isArray(W.steps)&&Number.isSafeInteger(N)&&N>0&&N<=12&&
   [T.addresses,T.allowed,S.safe].every(a=>Array.isArray(a)&&a.length===N),"invalid finite phase contract");
 ensure(Array.from(T.addresses).every(s=>typeof s==="string"&&s.length>0&&s.length<=128),"invalid physical address");
 const x=Array.from({length:N+1},(_,t)=>vars("x",t,W.state));
 const y=Array.from({length:N+1},(_,t)=>vars("y",t,T.report));
 const u=Array.from({length:N},(_,t)=>vars("u",t,T.argument));
 const history=[y[0]];
 for(let t=0;t<N;t++)history.push([...history[t],...u[t],...y[t+1]]);
 const init=decodeRelation(W.initial,[...x[0],...y[0]],tick), cuts=[];
 const accept=decodeRelation(S.goal,x[N],tick);
 for(let t=0;t<N;t++){
   const outcome=[...x[t+1],...y[t+1]], frame=[...x[t],...u[t],...outcome];
   const relation=decodeRelation(W.steps[t],frame,tick);
   cuts.push({history:history[t],argument:u[t],current:x[t],outcome,nextState:x[t+1],
     nextReport:y[t+1],address:T.addresses[t],relation,
     allowed:decodeRelation(T.allowed[t],[...history[t],...u[t]],tick),
     safe:decodeRelation(S.safe[t],frame,tick)});
 }
 return {init,accept,cuts,state:x,report:y,history,argument:u};
}
function decodeImage(image,model,tick){
 ensure(keys(image,["kind","phases"])&&image.kind==="guarded-rational-affine/v1"&&
   Array.isArray(image.phases)&&image.phases.length===model.cuts.length,"invalid controller phase map");
 return Array.from(image.phases,(phase,t)=>{
   const cut=model.cuts[t];
   ensure(keys(phase,["address","pieces"])&&phase.address===cut.address&&Array.isArray(phase.pieces)&&
     phase.pieces.length<=4096,"address or size does not match the native target");
   return Array.from(phase.pieces,p=>{
     ensure(keys(p,["guard","argument"])&&Array.isArray(p.argument)&&p.argument.length===cut.argument.length,
       "expected a guard and all declared command arguments");
     return {guard:decodeRelation([p.guard],cut.history,tick),
       argument:Array.from(p.argument,a=>{
         const row=decodeVector(a,cut.history.length+1);
         return {a:sparse(cut.history,row),b:row.at(-1)};
       })};
   });
 });
}
function obligationSets(model,program,tick){
 ensure(project(model.init,[...model.state[0],...model.report[0]],tick).length>0,
   "empty environment entry is not a controller problem");
 const goals=[];
 let prefix=model.init;
 for(const [t,cut] of model.cuts.entries()){
   let remaining=prefix,actions=[];
   for(const p of program[t]){
     const live=together(remaining,p.guard,tick);
     const equality=p.argument.flatMap(({a,b},j)=>{
       const d=new Map([...a].map(([k,q])=>[k,neg(q)]));d.set(cut.argument[j],one);
       return [{a:d,b,strict:false},{a:new Map([...d].map(([k,v])=>[k,neg(v)])),b:neg(b),strict:false}];
     });
     actions.push(...together(live,[equality],tick));
     remaining=together(remaining,complement(p.guard,tick),tick);
   }
   goals.push({at:t,claim:"actual-report-coverage",dnf:remaining});
   goals.push({at:t,claim:"permitted-command-argument",dnf:together(actions,complement(cut.allowed,tick),tick)});
   // Exact projection is used only to determine native enabledness; the
   // verifier does not use the synthesis winning sets or chosen cells.
   const enabled=project(cut.relation,cut.outcome,tick);
   goals.push({at:t,claim:"native-command-enablement",dnf:together(actions,complement(enabled,tick),tick)});
   const reached=together(actions,cut.relation,tick);
   goals.push({at:t,claim:"actual-transition-safety",dnf:together(reached,complement(cut.safe,tick),tick)});
   prefix=reached; // all original latent histories survive through the independent audit
 }
 goals.push({at:model.cuts.length,claim:"terminal-requirement",dnf:together(prefix,complement(model.accept,tick),tick)});
 return goals;
}
function deriveRationalCertificate(job,image){
 try{
   const tick=linearBudget(),model=readRationalJob(job,tick),program=decodeImage(image,model,tick);
   const groups=[];
   for(const goal of obligationSets(model,program,tick)){
     const certificates=[];
     for(const rows of goal.dnf){
       const result=certificateOfEmpty(rows,tick);
       if(!result)return {status:"unverified-rational-image",phase:goal.at,requirement:goal.claim};
       ensure(checkEmptyCertificate(rows,result),"invalid linear contradiction derived");
       certificates.push(result);
     }
     groups.push(certificates);
   }
   return {status:"rational-certificate",groups};
 }catch(e){return {status:"unresolved-rational-verification",reason:e.message};}
}
function checkRationalCertificate(job,image,certificate){
 try{
   const tick=linearBudget(),model=readRationalJob(job,tick),program=decodeImage(image,model,tick);
   const groups=obligationSets(model,program,tick);
   ensure(keys(certificate,["status","groups"])&&certificate.status==="rational-certificate"&&
      Array.isArray(certificate.groups)&&certificate.groups.length===groups.length,"missing acceptance clauses");
   for(const [i,{at,claim,dnf}] of groups.entries()){
     const witnesses=certificate.groups[i];
     if(!Array.isArray(witnesses)||witnesses.length!==dnf.length||
        !dnf.every((rows,j)=>checkEmptyCertificate(rows,witnesses[j])))
       return {status:"rejected-rational-certificate",phase:at,requirement:claim};
   }
   return {status:"verified-rational-image",obligations:groups.length};
 }catch(e){return {status:"unresolved-rational-verification",reason:e.message};}
}
export {readRationalJob,decodeImage,deriveRationalCertificate,checkRationalCertificate};
