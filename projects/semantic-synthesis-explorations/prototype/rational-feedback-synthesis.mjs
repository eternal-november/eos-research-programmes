import {zero,one,neg,add,sub,mul,div,show,rational} from "./rational.mjs";
import {linearBudget,project,together,complement} from "./linear-projection.mjs";
import {readRationalJob,deriveRationalCertificate,checkRationalCertificate} from "./rational-feedback-verifier.mjs";

function plus(out,k,v){
 const q=add(out.get(k)??zero,v);
 if(q.n===0n)out.delete(k);else out.set(k,q);
}
function scale({a,b},q){
 const out=new Map();
 for(const [k,p] of a)plus(out,k,mul(p,q));
 return {a:out,b:mul(b,q)};
}
function sum(l,r){
 const a=new Map(l.a);for(const [k,p] of r.a)plus(a,k,p);
 return {a,b:add(l.b,r.b)};
}
function substitute(rows,where,term){
 return rows.map(r=>{
   const q=r.a.get(where);
   if(!q)return r;
   const a=new Map(r.a);a.delete(where);
   for(const [k,p] of term.a)plus(a,k,mul(q,p));
   return {a,b:sub(r.b,mul(q,term.b)),strict:r.strict};
 });
}
// Candidates need not identify the extreme bounds syntactically.
// Their guards are the original projected rows after substitution.
function scalarCandidates(rows,name,tick){
 const lower=[],upper=[];
 for(const row of rows){
   const c=row.a.get(name);
   if(!c)continue;
   const a=new Map(row.a);a.delete(name);
   const term=scale({a,b:neg(row.b)},div(neg(one),c));
   (c.n<0n?lower:upper).push(term);
 }
 tick(1+lower.length+upper.length+lower.length*upper.length);
 if(lower.length&&upper.length)
   return lower.flatMap(l=>upper.map(h=>scale(sum(l,h),rational(1n,2n))));
 if(lower.length)return lower.map(l=>({...l,b:add(l.b,one)}));
 if(upper.length)return upper.map(h=>({...h,b:sub(h.b,one)}));
 return [{a:new Map(),b:zero}];
}
function selectVector(dnf,cut,tick){
 const output=[], seen=new Set(), {history,argument}=cut;
 const guards=rows=>rows.map(r=>({coef:history.map(k=>show(r.a.get(k)??zero)),bound:show(r.b),strict:r.strict}));
 const terms=chosen=>chosen.map(v=>[...history.map(k=>show(v.a.get(k)??zero)),show(v.b)]);
 for(const clause of dnf){
   const projected=argument.map((_,i)=>project([clause],argument.slice(i+1),tick)[0]);
   if(projected.some(p=>p===undefined))continue;
   function choose(i,domain,chosen){
     if(i===argument.length){
       if(output.length>=4096)throw Error("guarded controller budget exhausted");
       const cell={guard:guards(domain),argument:terms(chosen)};
       const key=JSON.stringify(cell);
       if(!seen.has(key)){seen.add(key);output.push(cell);}
       return;
     }
     const pres=chosen.reduce((rows,term,j)=>substitute(rows,argument[j],term),projected[i]);
     for(const term of scalarCandidates(pres,argument[i],tick)){
       const cell=together([domain],[substitute(pres,argument[i],term)],tick);
       if(cell.length&&project(cell,history,tick).length)choose(i+1,cell[0],[...chosen,term]);
     }
   }
   choose(0,[],[]);
 }
 return {address:cut.address,pieces:output};
}
function synthesizeRationalFeedback(job){
 try{
   const tick=linearBudget(),model=readRationalJob(job,tick),N=model.cuts.length;
   const hist=[model.init];
   for(const [t,cut] of model.cuts.entries()){
     const joined=together(hist[t],cut.relation,tick);
     hist.push(project(joined,cut.current,tick));
   }
   const initialObserved=project(hist[0],model.state[0],tick);
   if(!project(initialObserved,model.report[0],tick).length)
     return {status:"empty-rational-entry"};
   const possible=hist.map((h,t)=>project(h,model.state[t],tick));
   let won=together(possible[N],complement(project(
     together(hist[N],complement(model.accept,tick),tick),model.state[N],tick),tick),tick);
   const relations=[];
   for(let t=N-1;t>=0;t--){
     const cut=model.cuts[t],legal=project(cut.relation,cut.outcome,tick);
     const disabled=project(together(hist[t],complement(legal,tick),tick),cut.current,tick);
     const invalid=together(together(hist[t],cut.relation,tick),
       complement(together(cut.safe,won,tick),tick),tick);
     const losingOutcome=project(invalid,[...cut.current,...cut.outcome],tick);
     let good=together(cut.allowed,possible[t],tick);
     good=together(good,complement(disabled,tick),tick);
     good=together(good,complement(losingOutcome,tick),tick);
     relations[t]=good;won=project(good,cut.argument,tick);
   }
   const miss=together(initialObserved,complement(won,tick),tick);
   if(project(miss,model.report[0],tick).length)
     return {status:"no-policy-in-exact-rational-profile"};
   const image={kind:"guarded-rational-affine/v1",phases:model.cuts.map((cut,t)=>selectVector(relations[t],cut,tick))};
   const certificate=deriveRationalCertificate(job,image);
   if(certificate.status!=="rational-certificate")return certificate;
   const verified=checkRationalCertificate(job,image,certificate);
   if(verified.status!=="verified-rational-image")return verified;
   return {status:"emitted-rational-controller",image,certificate};
 }catch(e){return {status:"unresolved-rational-synthesis",reason:e.message};}
}
export {synthesizeRationalFeedback};
