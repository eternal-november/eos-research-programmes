// Optional mandatory kernel gate. Sources and image are copied first.
// Tapes come from the existing ORIGINAL evaluator, not a compiler
// candidate or a report log. All quantities are exact integers as text.
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {checkTemporal,runTemporal} from '../temporal-obligations/original.mjs';
import {checkArrangement,runArrangement} from '../authorized-reconfiguration/original.mjs';

const kernel=fileURLToPath(new URL('./TemporalTape.lean',import.meta.url));
const manifest='qualified-temporal-tapes/v1';
const policies={
   race:{check:checkTemporal,run:runTemporal,ok:'original-temporal-verified'},
   arrangement:{check:checkArrangement,run:runArrangement,ok:'original-arrangement-verified'}
};
const own=(a,k)=>Object.hasOwn(a,k);
const scopeOf=string=>createHash('sha256').update(string,'utf8').digest('hex');
const need=(b,s)=>{if(!b)throw new TypeError(s);};
const W=x=>{
   need(Array.isArray(x)&&x.length===2&&typeof x[0]==='bigint'&&typeof x[1]==='bigint'&&x[1]>0n,
      'unqualified exact native rational');
   return {n:String(x[0]),d:String(x[1])};
};
function fields(x){
   need(x!==null&&typeof x==='object'&&!Array.isArray(x)&&typeof x.kind==='string','unqualified native occurrence or selector');
   const pairs=Object.entries(x);
   need(pairs.every(([_,v])=>typeof v==='string'),'unexpected native event coordinate');
   return pairs;
}
function prepare(kind,job,artifact,{budget,maxBytes=8*1024*1024,maxEpisodes=4096}={}){
 try{
   need(own(policies,kind),'unsupported terminal tape producer');
   need(Number.isSafeInteger(maxBytes)&&maxBytes>0&&Number.isSafeInteger(maxEpisodes)&&maxEpisodes>0,'invalid kernel resource limits');
   const source=structuredClone(job),image=structuredClone(artifact),p=policies[kind];
   const {qualifiedTemporalTapes:Q,...original}=p.check(source,image,{budget,includeTemporalTapes:true});
   if(original.status!==p.ok)return {status:'native-temporal-premises-rejected',original};
   if(!Q?.clauses?.length||!Q?.tapes?.length)
      return {status:'kernel-temporal-unavailable',reason:'no qualified original complete temporal tapes'};
   need(Q.tapes.length===original.terminals&&Q.tapes.length<=maxEpisodes&&Number.isSafeInteger(Q.width)&&Q.width>=0,'incomplete or oversized original tape capture');
   // Distinct ordered time-equal rows stay distinct. Source parser owns
   // admitted keys, selector sorts and the arithmetic coordinate meanings.
   const clauses=Q.clauses.map(r=>({id:r.id,trigger:fields(r.trigger),response:fields(r.response),
      min:W(r.min),max:W(r.max),safe:r.safe.map(h=>({a:h.a.map(W),b:W(h.b)}))}));
   const all=Q.tapes.map(tape=>({width:Q.width,clauses,complete:true,tape:tape.map(p=>({
      start:W(p.from),t:W(p.t),x:p.x.map(W),l:p.l.map(W),r:p.r.map(W),atom:p.atom===null?null:fields(p.atom)
   }))}));
   // Merge ONLY byte-identical entire temporal episodes. The original
   // terminal count remains distinct from the number of kernel evaluations.
   const episodes=[...new Map(all.map(e=>[JSON.stringify(e),e])).values()];
   const scope=scopeOf(JSON.stringify([kind,source,image,all.length,episodes]));
   const wire=JSON.stringify({format:manifest,scope,episodes});
   need(Buffer.byteLength(wire)<=maxBytes,'temporal kernel wire budget exhausted');
   return {status:'prepared-original-kernel-tapes',wire,scope,episodes:episodes.length,originalTapes:all.length,original,source,image};
 }catch(e){return {status:'kernel-temporal-unavailable',reason:e.message};}
}
// Can hand these exact input bytes to a deployment with Lean installed.
// Supplying a receipt back is NOT an alternate dispatch capability.
export function prepareOriginalTemporalWire(kind,job,artifact,options){
 const a=prepare(kind,job,artifact,options);
 if(a.status!=='prepared-original-kernel-tapes')return a;
 const {source,image,...portable}=a;return portable;
}
function validate(a,{lean='lean',timeout=90_000}={}){
 if(a.status!=='prepared-original-kernel-tapes')return a;
 try{
    need(typeof lean==='string'&&lean.length>0&&Number.isSafeInteger(timeout)&&timeout>0,'invalid trusted Lean launcher');
    const run=spawnSync(lean,['--run',kernel],{input:a.wire,encoding:'utf8',timeout,maxBuffer:1024*1024});
    if(run.error||run.signal||run.status===null)
       return {status:'kernel-temporal-unavailable',reason:run.error?.message??run.signal??'no Lean result'};
    if(run.status===1&&!run.stdout.trim()&&run.stderr.startsWith('rejected '))
       return {status:'kernel-temporal-rejected',reason:run.stderr.trim().slice('rejected '.length)};
    const expected='verified temporal '+a.scope+' '+a.episodes;
    if(run.status!==0||run.stdout.trim()!==expected||run.stderr.trim())
       return {status:'kernel-temporal-unavailable',reason:'Lean did not return the matched source-scoped verdict'};
    return {status:'kernel-temporal-verified',scope:a.scope,episodes:a.episodes,originalTapes:a.originalTapes,original:a.original};
 }catch(e){return {status:'kernel-temporal-unavailable',reason:e.message};}
}
export function checkWithTemporalKernel(kind,job,artifact,options){
 return validate(prepare(kind,job,artifact,options),options);
}
export function runWithTemporalKernel(kind,job,artifact,{lean,timeout,budget,maxBytes,maxEpisodes,schedule,choices}={}){
 const cfg={lean,timeout,budget,maxBytes,maxEpisodes}, a=prepare(kind,job,artifact,cfg),result=validate(a,cfg);
 if(result.status!=='kernel-temporal-verified')return {status:'refused-before-temporal-kernel-dispatch',checked:result};
 return policies[kind].run(a.source,a.image,{budget,schedule,choices});
}
