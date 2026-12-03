import {integer,op,both,either,not,eq,le,some,integerString,numberString} from "./counter-smt.mjs";

const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,ks)=>record(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const need=(p,m)=>{if(!p)throw Error(m);};
const names=(x,cap)=>Array.isArray(x)&&x.length>0&&x.length<=cap&&
  Array.from(x).every(y=>typeof y==="string"&&y.length>0&&y.length<=128)&&new Set(x).size===x.length;
const coordinates=(prefix,d)=>Array.from({length:d+1},(_,i)=>prefix+"_"+i);
function decodeCondition(data,n){
 need(Array.isArray(data)&&data.length<=2048,"expected a finite Presburger disjunction");
 const clauses=Array.from(data,c=>{
   need(Array.isArray(c)&&c.length<=2048,"invalid Presburger conjunction");
   return Array.from(c,row=>{
     const congruence=record(row)&&Object.hasOwn(row,"modulus");
     need(exact(row,["coef","op","bound",...(congruence?["modulus"]:[])])&&
       Array.isArray(row.coef)&&row.coef.length===n&&Array.from(row.coef).every(integerString)&&
       integerString(row.bound),"invalid affine integer comparison");
     need(congruence?(row.op==="congruent"&&numberString(row.modulus)&&BigInt(row.modulus)>0n):
       ["=","<","<=",">",">=","!="].includes(row.op),"unsupported Presburger row form");
     return {a:row.coef.map(BigInt),cmp:row.op,b:BigInt(row.bound),m:congruence?BigInt(row.modulus):null};
   });
 });
 return variables=>either(...clauses.map(clause=>both(...clause.map(({a,cmp,b,m})=>{
   const terms=a.flatMap((p,i)=>p===0n?[]:p===1n?[variables[i]]:[op("*",integer(p),variables[i])]);
   const x=terms.length>1?op("+",...terms):terms[0]??"0";
   if(m!==null)return eq(op("mod",op("-",x,integer(b)),integer(m)),"0");
   return cmp==="!="?not(eq(x,integer(b))):op(cmp,x,integer(b));
 }))));
}
function readCounterGame(job){
 need(exact(job,["kind","world","target","specification"])&&job.kind==="presburger-counter-safety",
   "expected authored counter safety problem");
 const W=job.world,T=job.target,S=job.specification;
 need(exact(W,["dimension","modes","initial","rules"])&&exact(T,["initialReports","reports","ports"])&&
   exact(S,["bad"])&&Number.isSafeInteger(W.dimension)&&W.dimension>0&&W.dimension<=8&&
   names(W.modes,16)&&names(T.initialReports,32)&&names(T.reports,32)&&record(T.ports),"invalid counter interface");
 const d=W.dimension,M=W.modes.length,ports=new Map(Object.entries(T.ports)),
   commands=[...ports.keys()],reports=[...T.reports],initialReports=[...T.initialReports];
 need(names(commands,32)&&names([...ports.values()],32),"distinct native addresses required");
 const modes=new Map(W.modes.map((m,i)=>[m,String(i)]));
 function atMode(list,initial){
   need(Array.isArray(list)&&list.length<=512,"invalid tagged state relation");
   return Array.from(list,r=>{
     need(exact(r,["mode","where",...(initial?["report"]:[])])&&modes.has(r.mode)&&
       (!initial||initialReports.includes(r.report)),"unqualified tagged state condition");
     return {tag:modes.get(r.mode),body:decodeCondition(r.where,d),...(initial?{report:r.report}:{})};
   });
 }
 const ingress=atMode(W.initial,true),unsafe=atMode(S.bad,false);
 need(Array.isArray(W.rules)&&W.rules.length<=512,"invalid tagged transitions");
 const rules=Array.from(W.rules,r=>{
   need(exact(r,["command","report","from","to","where"])&&ports.has(r.command)&&reports.includes(r.report)&&
     modes.has(r.from)&&modes.has(r.to),"unknown transition interface");
   return {command:r.command,report:r.report,from:modes.get(r.from),to:modes.get(r.to),body:decodeCondition(r.where,d*2)};
 });
 const domain=x=>both(le("0",x[0]),op("<",x[0],String(M)),...x.slice(1).map(v=>le("0",v)));
 const precedes=(x,y)=>both(eq(x[0],y[0]),...x.slice(1).map((v,i)=>le(v,y[i+1])));
 const tagged=(list,x)=>both(domain(x),either(...list.map(r=>both(eq(x[0],r.tag),r.body(x.slice(1))))));
 const bad=x=>tagged(unsafe,x);
 const initial=(r,x)=>tagged(ingress.filter(t=>t.report===r),x);
 function edge(a,r,x,y){
   return both(domain(x),domain(y),either(...rules.filter(t=>t.command===a&&t.report===r)
     .map(t=>both(eq(x[0],t.from),eq(y[0],t.to),t.body([...x.slice(1),...y.slice(1)])))));
 }
 const enabled=(a,x)=>{
   const z=coordinates("e",d);
   return some(z,either(...reports.map(r=>edge(a,r,x,z))));
 };
 function point(p){
   need(Array.isArray(p)&&p.length===d+1&&Array.from(p).every(numberString)&&BigInt(p[0])<BigInt(M),
    "invalid natural proof point");
   return p.map(BigInt);
 }
 return {d,commands,reports,initialReports,ports,domain,precedes,bad,initial,edge,enabled,point,
   coordinates:prefix=>coordinates(prefix,d)};
}
function checkCounterPremises(m,query){
 const x=m.coordinates("x"),y=m.coordinates("y"),u=m.coordinates("u"),v=m.coordinates("v");
 const fails=(xs,p)=>query(some(xs,p))!==null;
 if(!m.initialReports.some(r=>fails(x,m.initial(r,x))))return {status:"empty-counter-entry"};
 if(fails([...x,...y],both(m.bad(x),m.domain(y),m.precedes(x,y),not(m.bad(y)))))
   return {status:"counter-order-premise-failed",condition:"upward bad states"};
 for(const command of m.commands){
   if(fails([...x,...y],both(m.domain(x),m.enabled(command,y),m.precedes(x,y),not(m.enabled(command,x)))))
     return {status:"counter-order-premise-failed",condition:"downward enabledness",command};
   for(const report of m.reports)
     if(fails([...x,...y,...u],both(m.edge(command,report,x,u),m.enabled(command,y),m.precedes(x,y),
       not(some(v,both(m.edge(command,report,y,v),m.precedes(u,v)))))))
       return {status:"counter-order-premise-failed",condition:"report-preserving simulation",command,report};
 }
 return {status:"checked-counter-premises"};
}

export {readCounterGame,checkCounterPremises};
