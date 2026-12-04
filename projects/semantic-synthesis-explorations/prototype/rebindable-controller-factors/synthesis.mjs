import {deriveQuantitativeBoundary,SOURCE,originalJob} from '../quantitative-timed-interfaces/boundary.mjs';
import {compileQuantitativeClient,checkQuantitativeAssembly,runQuantitativeAssembly,recheckQuantitativeOriginal} from '../quantitative-timed-interfaces/client.mjs';
import {checkProviderRebind} from './factor.mjs';
import {exact,need,same,digest} from '../timed-open-capabilities/race.mjs';

export const CONTEXT='rebindable-timed-context/v1';
const ARTIFACT='rebound-provider-quantitative-client/v1';
const opt=c=>['transient','modeMap'].filter(k=>Object.hasOwn(c,k));
export function quantitativeSource(context,provider){
 need(context&&exact(context,['format','native','target','chance','retained',...opt(context)])&&context.format===CONTEXT,
   'new original plant, driver, quantitative scope and entry law required');
 return {format:SOURCE,native:context.native,chance:context.chance,lower:provider.program,retained:context.retained,
   ...Object.fromEntries(opt(context).map(k=>[k,context[k]]))};
}
function held(status,reason){return {status,reason};}
function check(graph,context,binding,options){
 return checkProviderRebind(graph,context.native,context.target,binding,options);
}
export function compileReboundClient(graph,context,binding,request,options){
 try{
   const p=check(graph,context,binding,options);if(p.status!=='checked-provider-rebind')return p;
   const q=quantitativeSource(context,binding), b=deriveQuantitativeBoundary(q,options);
   if(b.status!=='derived-quantitative-boundary')return b;
   const c=compileQuantitativeClient(b.artifact.boundary,request,options);
   if(c.status!=='quantitative-client-compiled')return {...c,provider:p};
   const destination={format:ARTIFACT,context:digest(context),binding:digest(binding),boundary:b.artifact,client:c.artifact};
   const g=checkReboundAssembly(graph,context,binding,destination,options);
   return g.status==='checked-rebound-assembly'?{status:'rebound-client-compiled',artifact:destination,checked:g}:g;
 }catch(e){return held('rebound-client-unresolved',e.message);}
}
export function checkReboundAssembly(graph,context,binding,artifact,options){
 try{
   const p=check(graph,context,binding,options);if(p.status!=='checked-provider-rebind')return p;
   need(exact(artifact,['format','context','binding','boundary','client'])&&artifact.format===ARTIFACT&&
       artifact.context===digest(context)&&artifact.binding===digest(binding),'stale quantitative upper scope');
   const q=quantitativeSource(context,binding), c=checkQuantitativeAssembly(q,artifact.boundary,artifact.client,options);
   if(c.status!=='checked-quantitative-assembly')return c;
   need(same(c.native.artifact.program,artifact.client.program),'original upper executable differs');
   return {status:'checked-rebound-assembly',causal:p.causal,provider:p,
      quantitative:{status:c.status,value:c.value},native:c.native};
 }catch(e){return held('rebound-client-evidence-rejected',e.message);}
}
export function recheckFixedUpper(context,binding,client,options){
 try{return recheckQuantitativeOriginal(quantitativeSource(context,binding),client,options);}
 catch(e){return held('rebound-client-unresolved',e.message);}
}
export function directOriginalJob(context,binding,request){return originalJob(quantitativeSource(context,binding),request);}
export function runReboundAssembly(graph,context,binding,artifact,options){
 const c=checkReboundAssembly(graph,context,binding,artifact,options);
 if(c.status!=='checked-rebound-assembly')return {status:'refused-before-dispatch',checked:c};
 return runQuantitativeAssembly(quantitativeSource(context,binding),artifact.boundary,artifact.client,options);
}
