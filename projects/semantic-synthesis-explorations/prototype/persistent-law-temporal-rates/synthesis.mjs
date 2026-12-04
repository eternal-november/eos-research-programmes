import {parse} from '../interruptible-hybrid/source.mjs';
import {meter} from '../recurring-maintenance-synthesis/source.mjs';
import {ARTIFACT as RATE} from '../stochastic-recurring-maintenance/law.mjs';
import {searchRate} from '../stochastic-recurring-maintenance/synthesis.mjs';
import {ARTIFACT as TEMPORAL} from '../temporal-recurrent-maintenance/source.mjs';
import {check as verifyTemporal,inspectOriginal,install as installTemporal} from '../temporal-recurrent-maintenance/synthesis.mjs';
import {admitted,attempt,ARTIFACT,digest,exact,need,read,same,stable,union} from './source.mjs';

const good='original-joint-temporal-rate-verified';
const resultOK=(x)=>x?.rate?.status==='original-rate-verified'&&x?.temporal?.status==='original-temporal-prefix-closure';
function materialize(m,id,program,witness){
 const {J}=m.scopes.get(id);
 return {format:TEMPORAL,source:J.source,rate:{format:RATE,source:digest(J.base),image:digest(program),program,witness}};
}
function prove(m,scope,program,opts){
 const judgments=Object.fromEntries(scope.map(id=>[id,inspectOriginal(m.scopes.get(id).complete,program,opts)]));
 if(scope.some(id=>!resultOK(judgments[id])))return {status:'original-family-candidate-rejected-or-unresolved',judgments};
 return {status:'original-family-candidate-certified',witnesses:Object.fromEntries(scope.map(id=>[id,judgments[id].rate.witness])),judgments};
}
export function inspectFamily(job,program,{evidence=null,...opts}={}){
 return attempt(()=>{
    const m=read(job),scope=admitted(m,evidence,{original:true});
    return {scope,...prove(m,scope,program,opts)};
 });
}
function checked(m,a,opts){
 need(exact(a,['format','source','evidence','program','witnesses'])&&a.format===ARTIFACT&&a.source===m.source,
   'stale family, target, evidence deployment context, or controller artifact');
 const scope=admitted(m,a.evidence,{original:true});
 need(exact(a.witnesses,scope),'original-rate witnesses do not cover exactly the accepted law family');
 const byLaw=Object.fromEntries(scope.map(id=>[id,verifyTemporal(m.scopes.get(id).complete,
   materialize(m,id,a.program,a.witnesses[id]),opts)]));
 const ok=scope.every(id=>byLaw[id].status===good);
 return {status:ok?'original-persistent-law-verified':scope.some(id=>byLaw[id].status.includes('unresolved'))?
   'original-persistent-law-unresolved':'original-persistent-law-rejected',scope,byLaw};
}
export function check(job,a,opts){
 return attempt(()=>checked(read(job),a,opts),'original-persistent-law-rejected');
}
export function compile(job,{evidence=null,...opts}={}){
 return attempt(()=>{
   const m=read(job),scope=admitted(m,evidence),{w,stats,residual}=searchRate(union(m,scope),meter(opts));
   if(!w)return {status:residual?'persistent-law-analysis-unresolved':'no-common-policy-in-declared-memory-grammar',
     scope,...(residual?{reason:residual}:{}),...stats};
   const original=prove(m,admitted(m,evidence,{original:true}),w.p,opts);
   if(original.status!=='original-family-candidate-certified')
      return {status:'persistent-original-gate-refused',original,...stats};
   const artifact={format:ARTIFACT,source:m.source,evidence,program:w.p,witnesses:original.witnesses};
   const verified=checked(m,artifact,opts);
   if(verified.status!=='original-persistent-law-verified')return {status:'persistent-original-gate-refused',verified,...stats};
   const signature=vs=>[...new Set(vs.map(stable))].sort();
   const native=scope.flatMap(id=>verified.byLaw[id].rate.classes.map(c=>c.rates.map(x=>parse(x))));
   need(same(signature(native),signature(w.rates)),'indexed callback and original per-law rate sets disagree');
   return {status:'persistent-temporal-rate-compiled',artifact,scope,...stats,
     ratesByLaw:Object.fromEntries(scope.map(id=>[id,verified.byLaw[id].rate.classes.map(c=>c.rates)]))};
 });
}
export function install(job,artifact,opts){
 return attempt(()=>{
   const m=read(structuredClone(job)),a=structuredClone(artifact),verified=checked(m,a,opts);
   if(verified.status!=='original-persistent-law-verified')return {status:'refused-before-deployment',verified};
   const drivers=new Map();
   for(const id of verified.scope){
      const d=installTemporal(m.scopes.get(id).complete,materialize(m,id,a.program,a.witnesses[id]),opts);
      if(d.status!=='stochastic-temporal-rate-installed')return {status:'refused-before-deployment',native:d};
      drivers.set(id,d);
   }
   // This is a reference-host launch, not a controller observation.
   // Its selection happens once; next() cannot change the native law.
   return {status:'persistent-temporal-rate-installed',scope:verified.scope.slice(),verified,
      start(world,entry){
         const d=drivers.get(world);
         return d?{status:'admitted-fixed-native-run',driver:d.start(entry)}:{status:'outside-accepted-law-scope'};
      }};
 },'refused-before-deployment');
}
