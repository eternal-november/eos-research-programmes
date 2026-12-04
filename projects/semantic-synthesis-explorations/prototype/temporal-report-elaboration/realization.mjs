// Only a replayed forced completion reaches either existing solver.
// Its original verifier consumes unchanged native laws and the same
// emitted image against the checked reconstruction of the partial source.
import {compileTemporal} from '../temporal-obligations/synthesis.mjs';
import {checkTemporal,runTemporal,checkTemporalOriginal} from '../temporal-obligations/original.mjs';
import {compile as compileCycle,check as checkCycle,install as installCycle,inspectOriginal}
  from '../temporal-recurrent-maintenance/synthesis.mjs';
import {TIMED,digest,exact,need,result} from './atlas.mjs';
import {propose,replay} from './binding.mjs';

const FORMAT='checked-native-report-elaboration-image/v1';
const profile=job=>job.format===TIMED?{
  compile:compileTemporal,check:checkTemporal,run:runTemporal,verify:checkTemporalOriginal,
  accepted:'original-temporal-verified',built:'temporal-compiled'
}:{
  compile:compileCycle,check:checkCycle,run:installCycle,verify:inspectOriginal,
  accepted:'original-joint-temporal-rate-verified',built:'stochastic-temporal-rate-compiled'
};
export function compile(job,{certificate,...options}={}){
 return result(()=>{
   const proposal=certificate===undefined?propose(job):{certificate};
   if(!proposal.certificate)return proposal;
   const completed=replay(job,proposal.certificate);
   if(completed.status!=='forced-report-references')return completed;
   const j=completed.completed,backend=profile(j),native=backend.compile(j,options);
   if(native.status!==backend.built)return {status:'replayed-refs-but-native-build-not-certified',native,domains:completed.domains};
   const artifact={format:FORMAT,source:digest(job),certificate:proposal.certificate,native:native.artifact};
   const checked=check(job,artifact,options);
   if(checked.status!=='original-partial-temporal-verified')return {status:'partial-original-gate-refused',checked};
   return {status:'partial-temporal-compiled',artifact,assignments:completed.assignments};
 });
}
function within(job,artifact,options){
 need(exact(artifact,['format','source','certificate','native'])&&artifact.format===FORMAT&&artifact.source===digest(job),
    'stale original partial job or malformed elaborated artifact');
 const completion=replay(job,artifact.certificate);
 if(completion.status!=='forced-report-references')return {status:'partial-report-replay-refused',completion};
 const j=completion.completed,backend=profile(j),checked=backend.check(j,artifact.native,options);
 return checked.status===backend.accepted?{status:'original-partial-temporal-verified',checked,j,backend}:
    {status:'partial-native-image-rejected',checked};
}
export function check(job,artifact,options){
 return result(()=>{
    const {j,backend,...report}=within(job,artifact,options);return report;
 },'partial-report-replay-refused');
}
export function verifyImage(job,certificate,image,options){
 return result(()=>{
   const e=replay(job,certificate);
   return e.status==='forced-report-references'?profile(e.completed).verify(e.completed,image,options):e;
 },'partial-native-image-rejected');
}
export function run(job,artifact,options){
 return result(()=>{
    const a=structuredClone(artifact),g=within(structuredClone(job),a,options);
    return g.status==='original-partial-temporal-verified'?g.backend.run(g.j,a.native,options):
       {status:'refused-before-dispatch',checked:g};
 },'refused-before-dispatch');
}
