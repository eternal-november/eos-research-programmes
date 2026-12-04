import {solveKnowledge} from '../interruptible-hybrid/knowledge-game.mjs';
import {cap,localSource,product,meter,stable,digest,need,PROGRAM} from './product.mjs';
import {checkMaintenanceImage,directRun} from './direct.mjs';

const FORMAT='checked-bounded-maintenance/v1';
function closure(M,st,tick){
 const next=new Map(),seen=new Set();let good=false;
 while(st.length){
   tick();const r=st.pop();
   if(r.bad)return {bad:true};
   if(r.complete){good=true;continue;}
   const s=r.next,k=stable(s);
   if(seen.has(k))continue;seen.add(k);
   if(s.wake==='client'){
      const v=s.view??'start';
      if(!next.has(v))next.set(v,[]);next.get(v).push(s);
   }else st.push(...M.step(s));
 }
 return {next,good,bad:false};
}
export function compileMaintenance(source,options){
 return cap(()=>{
    const M=product(localSource(source)),tick=meter(options);
    const root=closure(M,M.initial.map(next=>({next})),tick);
    if(root.bad)return {status:'no-sure-maintenance-policy-in-exact-profile',reason:'unavoidable original failure before the operator grant'};
    need(root.next.size===1&&root.next.has('start'),'no assured actual initial operator grant');
    const r=solveKnowledge(root.next.get('start'),M.choices,(s,a)=>closure(M,M.step(s,a).slice(),tick),tick);
    if(!r.won)return {status:'no-sure-maintenance-policy-in-exact-profile',beliefs:r.count,productModes:M.seenModes()};
    const program={format:PROGRAM,role:'client',initial:0,rows:r.rows};
    // The check and original host do not consume the product game.
    const check=checkMaintenanceImage(source,program,options);
    if(check.status!=='native-maintenance-verified')return check;
    return {status:'maintenance-compiled',beliefs:r.count,productModes:M.seenModes(),prefixes:check.prefixes,
      artifact:{format:FORMAT,source:digest(source),image:digest(program),program}};
 });
}
export function checkMaintenance(source,artifact,options){
 return cap(()=>{
   need(artifact?.format===FORMAT&&artifact.source===digest(source)&&artifact.image===digest(artifact.program),'stale maintenance scope');
   return checkMaintenanceImage(source,artifact.program,options);
 },'maintenance-evidence-rejected');
}
export function runMaintenance(source,artifact,options){
 const checked=checkMaintenance(source,artifact,options);
 return checked.status==='native-maintenance-verified'?directRun(source,artifact.program,options):
   {status:'refused-before-dispatch',checked};
}
