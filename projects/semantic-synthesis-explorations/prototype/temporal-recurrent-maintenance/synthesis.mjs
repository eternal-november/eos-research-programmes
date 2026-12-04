import {parse} from '../interruptible-hybrid/source.mjs';
import {meter} from '../recurring-maintenance-synthesis/source.mjs';
import {ARTIFACT as RATE} from '../stochastic-recurring-maintenance/law.mjs';
import {certifyNative,checkRate,installRate} from '../stochastic-recurring-maintenance/checker.mjs';
import {searchRate} from '../stochastic-recurring-maintenance/synthesis.mjs';
import {ARTIFACT,digest,exact,need,outcome,readJob,stable} from './source.mjs';
import {decorate} from './relative.mjs';
import {checkTemporalOriginal} from './absolute.mjs';

export {checkTemporalOriginal};
const verified='original-joint-temporal-rate-verified';
function assemble(J,program,rate){
 return {format:ARTIFACT,source:J.source,rate:{format:RATE,source:digest(J.base),
   image:digest(program),program,witness:rate.witness}};
}
export function inspectOriginal(job,program,opts){
 return outcome(()=>{
   const J=readJob(job);
   return {status:'original-temporal-rate-separate-verdicts',
     rate:certifyNative(J.base,program,opts),temporal:checkTemporalOriginal(job,program,opts)};
 });
}
export function check(job,artifact,opts){
 return outcome(()=>{
   const {source,base}=readJob(job);
   need(exact(artifact,['format','source','rate'])&&artifact.format===ARTIFACT&&artifact.source===source&&artifact.rate?.program,
      'stale or invalid original specification, world, chance, or controller evidence');
   const rate=checkRate(base,artifact.rate,opts);
   const temporal=checkTemporalOriginal(job,artifact.rate.program,opts);
   if(rate.status==='stochastic-recurrent-unresolved'||temporal.status==='stochastic-recurrent-unresolved')
     return {status:'joint-temporal-rate-verification-unresolved',rate,temporal};
   return {status:rate.status==='original-rate-verified'&&temporal.status==='original-temporal-prefix-closure'?
      verified:'original-joint-temporal-rate-rejected',rate,temporal};
 },'original-joint-temporal-rate-rejected');
}
export function compile(job,opts){
 return outcome(()=>{
   const J=readJob(job),{w,stats,residual}=searchRate(decorate(J),meter(opts));
   if(w===null)return {status:residual?'stochastic-recurrent-unresolved':'no-joint-policy-in-declared-memory-grammar',
      ...(residual?{reason:residual}:{}),maxMemory:J.L.maxMemory,...stats};
   const original=inspectOriginal(job,w.p,opts);
   if(original.rate?.status!=='original-rate-verified'||original.temporal?.status!=='original-temporal-prefix-closure')
      return {status:'joint-original-gate-refused',original,...stats};
   const artifact=assemble(J,w.p,original.rate),result=check(job,artifact,opts);
   if(result.status!==verified)return {status:'joint-original-gate-refused',original:result,...stats};
   // The temporal product can split basins, but its projection cannot
   // change a long-run rate on any run of the same accepted program.
   const signatures=values=>[...new Set(values.map(stable))].sort();
   const matches=stable(signatures(w.rates))===stable(signatures(result.rate.classes.map(c=>c.rates.map(x=>parse(x)))));
   need(matches,'joint callback and primitive native physical rate certificates disagree');
   return {status:'stochastic-temporal-rate-compiled',artifact,callbackCuts:w.callbackStates,
      temporalCuts:result.temporal.cuts,classes:result.rate.classes,...stats};
 });
}
export function install(job,artifact,opts){
 return outcome(()=>{
   const j=structuredClone(job),a=structuredClone(artifact);
   const verdict=check(j,a,opts);
   if(verdict.status!==verified)return {status:'refused-before-dispatch',verdict};
   const installed=installRate(readJob(j).base,a.rate,opts);
   return installed.status==='stochastic-rate-installed'?{...installed,status:'stochastic-temporal-rate-installed',verdict}:installed;
 },'refused-before-dispatch');
}
