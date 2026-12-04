import {createHash} from "node:crypto";
import {elaborateSampledFlow} from "./sampled-flow.mjs";
import {elaborateStochasticAuthority} from "./stochastic-authority.mjs";
import {enumerateCheckedCandidates,checkProposedImage,checkInstalled} from "./verify-installed.mjs";
import {OpenKernelCase} from "./world.mjs";
import {zero,one,cmp,add,mul,div,parseRat,rational,show} from "./rational.mjs";

const kind="held-affine-lotteries",format="held-affine-lotteries/image/v1",cell="__sampledCell";
const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,ks)=>record(x)&&Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const json=JSON.stringify,clone=structuredClone;
const digest=x=>createHash("sha256").update(json(x)).digest("hex");
const need=(b,reason)=>{if(!b)throw Error(reason);};
const unresolved=(reason,more={})=>({status:"mixed-obligation-unresolved",reason,...more});
const tagged=(discrete,sample)=>json([discrete,sample]);

// The only cross-domain reduction is an authored joint step. The native
// stochastic interpreter selects a whole lottery; each positive-mass row
// selects its own flow/hold and observation before either proof is derived.
function prepare(input){
 const raw=clone(input);
 need(exact(raw,["kind","world","specification","target","initial"])&&raw.kind===kind,"expected held affine lottery job");
 const {world:w,specification:s,target:t}=raw;
 need(exact(w,["authority","plant","menus","branchModes","flow"])&&
   w.authority==="lottery-after-command-then-adversarial-hold","declare the command/lottery/draw/hold order");
 const authored=["procedure","accept","service","floors","flowSafety","flowGoal"];
 need(exact(s,[...authored,...(Object.hasOwn(s??{},"invariant")?["invariant"]:[])])&&
   Array.isArray(s.floors)&&s.floors.length>0&&s.floors.length<=64,"invalid mixed source and scenario floors");
 const floors=s.floors.map(parseRat);
 need(floors.every(p=>p&&cmp(p,zero)>=0n&&cmp(p,one)<=0n),"probability floors must be rational strings in [0,1]");
 need(exact(t,["ports","delivered","flowInterface"])&&Array.isArray(t.ports)&&record(t.delivered)&&
   record(w.plant?.cells)&&!Object.hasOwn(w.plant.cells,cell),"expected an atomic held command target and a separate continuous carrier");
 const fields=Object.keys(w.plant.cells).sort();
 const mass=floors.map(()=>0n),strip=x=>Object.fromEntries(fields.map(k=>[k,x[k]]));
 need(Array.isArray(raw.initial)&&raw.initial.length>0,"missing joint weighted initial atoms");
 const initial=raw.initial.map(a=>{
   need(exact(a,["x","cell","g","w"])&&typeof a.cell==="string"&&nat(a.g)&&a.g<floors.length&&
     typeof a.w==="string"&&a.w.length<=128&&/^[1-9][0-9]*$/.test(a.w)&&exact(a.x,fields)&&
     fields.every(k=>w.plant.sorts?.[w.plant.cells[k]]?.includes(a.x[k])),"invalid joint initial atom");
   const weight=BigInt(a.w);mass[a.g]+=weight;
   return {x:{...strip(a.x),[cell]:a.cell},g:a.g,w:weight};
 });
 need(mass.every(x=>x>0n),"each probability floor requires a nonempty initial scenario");
 const {flowSafety,flowGoal,service,floors:_floor,...base}=s;
 const {flowInterface,...nativeTarget}=t;
 const native=elaborateStochasticAuthority({semantics:"weighted",interpretation:"exact",
   worldDescription:{kind:"stochastic-authority",authority:"full-state-after-command",plant:w.plant,menus:w.menus},
   target:nativeTarget,specification:{...base,score:["indicator",service],floors:mass.map(()=>"0")},
   initial:initial.map(a=>({...a,x:strip(a.x)}))});
 if(native.status!=="checked")return unresolved("finite authored lottery interpretation",{native});
 need(exact(t.delivered,Object.keys(w.menus))&&new Set(t.ports.map(p=>p.address)).size===t.ports.length&&
   new Set(t.ports.map(p=>p.op)).size===t.ports.length&&
   t.ports.every(p=>exact(p,["kind","op","address"])&&typeof p.address==="string"&&p.address.length>0)&&
   Object.values(t.delivered).every(rs=>Array.isArray(rs)&&rs.every(r=>exact(r,["raw","report","delay"])&&r.delay===0)),
   "only a single atomic end-of-hold report, with explicit immediate delivery, is supported");
 need(w.flow?.kind==="sampled-affine-flow","declare sampled affine dynamics");
 const flow=elaborateSampledFlow(w.flow,{flowSafety,flowGoal},{flowInterface},
   initial.map(z=>({x:{cell:z.x[cell]}})));
 if(flow.status!=="checked")return unresolved("continuous authored hold interpretation",{native:flow});
 const modes=Object.keys(w.flow.modes),commands=Object.keys(w.menus);
 const primitives=[...new Set(Object.values(w.menus).flat())];
 need(exact(w.branchModes,primitives)&&primitives.every(p=>record(w.branchModes[p])&&
   Object.values(w.branchModes[p]).every(m=>modes.includes(m))),"declare joint branch-to-mode bindings for the authored menus");
 const windows=new Map(modes.map(m=>[m,t.flowInterface.holds[m].map(parseRat)]));
 const sampleOf=r=>JSON.parse(r.slice("sample:".length));
 const samples=flow.target.delivered[modes[0]].map(x=>sampleOf(x.raw));
 const delivered=Object.fromEntries(commands.map(op=>[op,[...new Set(
   [...native.byReport.get(op).values()].flatMap(d=>samples.map(q=>tagged(d.report,q)))
 )].map(rawLabel=>({raw:rawLabel,report:rawLabel,delay:0}))]));
 const source=digest(raw),cache=new Map();
 const maxEdges=200000;let edges=0;
 const opening=(op,x,sort,detail={})=>{
   const e=new OpenKernelCase("held-affine-lotteries",op,{cell:x[cell]});
   e.requires={sort,command:op,cell:x[cell],...detail};throw e;
 };
 function lotteries(op,x){
   const key=json([op,x]);if(cache.has(key))return cache.get(key);
   const all=native.lotteries(op,strip(x)).map(({name,rows})=>({name,rows:rows.map(({label,x:after,p})=>{
     const mode=Object.hasOwn(w.branchModes[name],label)?w.branchModes[name][label]:null;
     if(mode===null)opening(op,x,"joint lottery row to continuous mode",{lottery:name,raw:label});
     const d=native.byReport.get(op).get(label);
     if(!d)opening(op,x,"delivery for joint lottery row",{lottery:name,raw:label});
     // This checks every path during the actual branch's hold. It is
     // deliberately computed before projecting to a finite end cell.
     const end=flow.world.ops[mode]({x:{cell:x[cell]}});
     if((edges+=end.length)>maxEdges)opening(op,x,"mixed analysis edge budget");
     return {p,mode,end:end.map(([quantized,z])=>({
       tag:tagged(d.report,sampleOf(quantized)),x:{...strip(after),[cell]:z.x.cell}
     }))};
   })}));
   cache.set(key,all);return all;
 }
 const world={stateFields:{...native.lower.world.stateFields,[cell]:"text"},
   ops:Object.fromEntries(commands.map(op=>[op,z=>{
     const all=lotteries(op,z.x);
     return all.length?all.flatMap(l=>l.rows.flatMap(b=>b.end.map(y=>[y.tag,{...z,x:y.x}]))):null;
   }]))};
 const lower={semantics:"support",interpretation:"outer",initial,
   specification:{...base,score:0,floors:mass.map(()=>"0")},
   target:{ports:t.ports,delivered},world,
   premises:Object.fromEntries(["initial","mission",...commands.flatMap(op=>["world:"+op,"target:"+op])].map(k=>[k,"mixed:"+source+":"+k]))};
 return {status:"prepared",source,lower,floors,mass,lotteries,windows,
   score:x=>flow.goal({cell:x[cell]})&&native.doctrine.score(strip(x))===1n?one:zero,
   actions:new Map(t.ports.map(p=>[p.address,p.op]))};
}

// Separate consumer: follows the already-checked executable tree and uses
// rational weighted branching, not the solver's frontier Pareto scores.
function value(m,image,tree){
 const memo=new WeakMap();let work=0;
 function visit(c,x){
   const row=image.rows[c.pc];
   if(c.done){need(row.done===true,"value continuation does not match executable terminal");return m.score(x);}
   let at=memo.get(c);if(!at){at=new Map();memo.set(c,at);}
   const key=json(x);if(at.has(key))return at.get(key);
   need(++work<=100000,"mixed value computation budget exhausted");
   const op=m.actions.get(row.port),ls=m.lotteries(op,x);
   need(ls.length,"empty admitted native lottery menu");
   const min=(a,b)=>a===null||cmp(b,a)<0n?b:a;
   let lower=null;
   for(const l of ls){
     let total=zero;
     for(const b of l.rows){
       let worst=null;
       for(const {tag,x:y} of b.end){
         const k=json([tag]),next=c.next[k];
         need(next&&row.exits[k]===next.pc,"joint outcome has no matching executable decision");
         worst=min(worst,visit(next,y));
       }
       need(worst!==null,"missing branch-specific continuous continuation");
       total=add(total,mul(b.p,worst));
     }
     lower=min(lower,total);
   }
   at.set(key,lower);return lower;
 }
 const values=m.mass.map(()=>zero);
 for(const {x,g,w} of m.lower.initial)values[g]=add(values[g],mul(rational(w,1n),visit(tree,x)));
 return values.map((v,i)=>div(v,rational(m.mass[i],1n)));
}

function validate(m,image){
 // The support checker independently consumes the original source through
 // the derived interpretation, not a candidate search receipt or graph.
 const bound=checkProposedImage(m.lower,image);
 if(bound.status!=="emitted")return {status:"mixed-image-uncertified",obligation:"sure-inter-cut-safety",check:bound};
 if(json(bound.image)!==json(image))return {status:"invalid-mixed-image",reason:"noncanonical or different accepted image"};
 const support=checkInstalled(m.lower,bound,{captureDelivery:true,diagnose:true});
 if(support.status!=="verified-relative-to-premises")return {status:"mixed-image-uncertified",obligation:"original-support-and-target",check:support};
 const v=value(m,image,support.delivery),unmet=v.flatMap((x,i)=>cmp(x,m.floors[i])<0n?[i]:[]);
 if(unmet.length)return {status:"mixed-lower-floor-not-established",lower:v.map(show),unmet};
 return {status:"verified-held-stochastic-image",lower:v.map(show),delivery:support.delivery};
}
function make(m,image,lower){
 return {format,source:m.source,image,imageDigest:digest(image),lower};
}
function check(m,artifact){
 if(!exact(artifact,["format","source","image","imageDigest","lower"])||artifact.format!==format||
    typeof artifact.source!=="string"||typeof artifact.imageDigest!=="string"||!Array.isArray(artifact.lower))
   return {status:"invalid-mixed-artifact"};
 if(m.source!==artifact.source)return {status:"stale-mixed-source"};
 if(artifact.imageDigest!==digest(artifact.image))return {status:"stale-mixed-image"};
 const p=validate(m,artifact.image);
 if(p.status!=="verified-held-stochastic-image")return p;
 return json(p.lower)===json(artifact.lower)?p:{status:"incorrect-mixed-bound",actual:p.lower};
}
const protect=f=>{try{return f();}catch(e){return unresolved(e.message,e.requires?{requires:e.requires}:{});}};
function synthesizeHeldStochastic(raw){return protect(()=>{
 const m=prepare(raw);if(m.status!=="prepared")return m;
 const all=enumerateCheckedCandidates(m.lower);
 if(all.status!=="enumerated")return unresolved("support search was not completed",{check:all});
 let last=null;
 for(const {image} of all.images){
   const p=validate(m,image);
   if(p.status!=="verified-held-stochastic-image"){last=p;continue;}
   const artifact=make(m,image,p.lower);
   // Re-elaborate both layers for the exact object emitted, free of the
   // candidate search's cached transition graph or any second controller.
   const accepted=checkHeldStochastic(raw,artifact);
   if(accepted.status!=="verified-held-stochastic-image")return accepted;
   return {status:"held-stochastic-synthesized",artifact,candidates:all.images.length};
 }
 return {status:"no-certified-held-stochastic-image",candidates:all.images.length,blocked:all.blocked,last,
   scope:"finite candidate enumerator and conservative continuous covers; not native unrealizability"};
});}
function acceptHeldStochastic(raw,image){return protect(()=>{
 const m=prepare(raw);if(m.status!=="prepared")return m;
 const p=validate(m,clone(image));
 return p.status==="verified-held-stochastic-image"?
   {status:"held-stochastic-accepted",artifact:make(m,clone(image),p.lower)}:p;
});}
function checkHeldStochastic(raw,artifact){return protect(()=>{
 const m=prepare(raw);if(m.status!=="prepared")return m;
 const {delivery:_d,...receipt}=check(m,clone(artifact));return receipt;
});}
function installHeldStochastic(raw,artifact){return protect(()=>{
 const m=prepare(raw);if(m.status!=="prepared")return m;
 const a=clone(artifact),p=check(m,a);if(p.status!=="verified-held-stochastic-image")return p;
 let cut=p.delivery,states=m.lower.initial.map(z=>z.x),steps=0,failure=null;
 const stop=reason=>{failure={status:"outside-held-stochastic-contract",reason,steps};return current();};
 function current(){
   if(failure)return {...failure};
   return cut.done?{status:"done",steps}:{status:"command",address:a.image.rows[cut.pc].port,step:steps};
 }
 function receive(data){
   if(failure||cut.done)return current();
   if(!exact(data,["report","sample","elapsed"])||!(data.report===null||typeof data.report==="string")||
      !Array.isArray(data.sample)||!Array.from(data.sample).every(nat))
     return stop("expected the actual joint end report and elapsed hold");
   const duration=parseRat(data.elapsed);if(!duration)return stop("invalid native hold duration");
   const tag=tagged(data.report,data.sample),k=json([tag]),next=cut.next[k],row=a.image.rows[cut.pc];
   if(!next||row.exits[k]!==next.pc)return stop("report has no checked executable branch");
   const op=m.actions.get(row.port),retained=new Map();
   for(const x of states)for(const l of m.lotteries(op,x))for(const b of l.rows){
     const [lo,hi]=m.windows.get(b.mode);
     if(cmp(lo,duration)>0n||cmp(duration,hi)>0n)continue;
     for(const end of b.end)if(end.tag===tag)retained.set(json(end.x),end.x);
   }
   if(!retained.size)return stop("no joint native branch supports this report and hold window");
   // Timing is a reject-only premise check. The policy branches only on k.
   states=[...retained.values()];cut=next;steps++;return current();
 }
 return {status:"ready",lower:p.lower,current,receive};
});}
export {synthesizeHeldStochastic,acceptHeldStochastic,checkHeldStochastic,installHeldStochastic};
