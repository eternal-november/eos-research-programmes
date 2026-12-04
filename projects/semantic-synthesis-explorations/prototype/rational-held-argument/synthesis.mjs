import {cmp,parse,show} from '../interruptible-hybrid/source.mjs';
import {need,exact,same} from '../timed-open-capabilities/race.mjs';
import {cap,meter} from '../stochastic-interruptible-interaction/law.mjs';
import {compileStochasticRace,certifyStochasticRace,runStochasticRace} from '../stochastic-interruptible-interaction/synthesis.mjs';
import {cells} from './quadratic.mjs';
import {read,deriveSigns,signedValue,nativeJob,issueOf,directFixedValue,programChoice,IMAGE,digest} from './native.mjs';

function partition(s,options){
 const tick=meter(options),forms=deriveSigns(s),parts=cells(forms.polynomials,s.lo,s.hi,tick);
 const entries=parts.map(c=>{tick();const value=signedValue(s,forms,c.test);return {...c,value};});
 const stats={openCells:entries.filter(c=>c.kind==='open-cell').length,
    rationalFaces:entries.filter(c=>c.kind==='rational-face').length,irrationalFaces:entries.filter(c=>c.kind==='irrational-face').length,
    signConditions:forms.polynomials.length};
 return {entries,stats};
}
function choose(xs){
 // Stable prefer an open cell to a tied isolated point. Both are
 // mathematically admitted; only rational representatives issue.
 let best=null;
 for(const c of xs){
   if(c.value===null)continue;
   if(!best||cmp(c.value,best.value)>0||cmp(c.value,best.value)===0&&c.kind==='open-cell'&&best.kind!=='open-cell')
     best=c;
 }
 return best;
}
export function deriveArgumentCells(input,options){
 return cap(()=>{
   const s=read(input), t=partition(s,options);
   return {status:'exact-held-argument-cells',stats:t.stats,cells:t.entries.map(c=>({kind:c.kind,bounds:c.bounds,
      ...(c.test.type==='rational'?{sample:show(c.test.value)}:{}),value:c.value===null?null:show(c.value)}))};
 },'rational-held-unresolved');
}
function original(s,u,program,options){
 const n=certifyStochasticRace(nativeJob(s,u),program,options);
 if(n.status!=='native-timed-verified')return n;
 const actual=directFixedValue(s,u,programChoice(s,program));
 need(actual!==null&&show(actual)===n.value,'independent fixed-argument support replay disagrees with native weighted race');
 return n;
}
export function recheckExactArgument(input,issued,program,options){
 return cap(()=>{
    const s=read(input);
    need(exact(issued,['address','argument'])&&typeof issued.argument==='string','explicit issued driver argument required');
    const u=parse(issued.argument);
    need(same(issued,issueOf(s,u)),'issued encoding or driver address differs from the authorized exact argument');
    // Verify that the first executable is the actual argument command,
    // even when a lower native proof is negative or never reaches a cue.
    programChoice(s,program);
    return original(s,u,program,options);
 },'invalid-rational-held-argument');
}
export function checkRationalHeld(input,artifact,options){
 return cap(()=>{
   need(exact(artifact,['format','source','issue','program','value'])&&artifact.format===IMAGE&&
      artifact.source===digest(input),'stale typed source or emitted held argument scope');
   const result=recheckExactArgument(input,artifact.issue,artifact.program,options);
   if(result.status!=='native-timed-verified')return result;
   need(result.value===artifact.value,'incorrect probability on emitted driver argument and executable');
   return {status:'original-rational-held-verified',issue:artifact.issue,value:result.value,native:result.artifact};
 },'invalid-rational-held-artifact');
}
export function compileRationalHeld(input,options){
 return cap(()=>{
   const snapshot=structuredClone(input),s=read(snapshot),{entries,stats}=partition(s,options);
   const real=choose(entries),q=choose(entries.filter(c=>c.test.type==='rational'));
   const score=c=>c?show(c.value):null;
   if(!q||cmp(q.value,s.floor)<0){
     const realPossible=real!==null&&cmp(real.value,s.floor)>=0;
     return {status:realPossible?'no-exact-rational-argument-at-floor':'no-policy-in-resolved-held-argument-profile',
        exactFor:'one authorized argument before the joint draw; unclocked actual report-specific correction; declared affine held family',
        bestRational:score(q),bestReal:score(real),stats,
        ...(realPossible?{realWitness:{region:real.kind,bounds:real.bounds}}:{})};
   }
   const u=q.test.value,n=compileStochasticRace(nativeJob(s,u),options);
   if(n.status!=='compiled-stochastic-timed')return {status:'rational-held-solver-not-certified',stage:n.status,native:n};
   need(n.value===show(q.value),'quantitative native solver disagrees with exact sign-cell optimum');
   const artifact={format:IMAGE,source:digest(snapshot),issue:issueOf(s,u),program:n.artifact.program,value:n.value};
   const checked=checkRationalHeld(snapshot,artifact,options);
   if(checked.status!=='original-rational-held-verified')return {status:'rational-held-solver-not-certified',native:checked};
   return {status:'rational-held-compiled',artifact,value:n.value,stats,argumentCell:{kind:q.kind,bounds:q.bounds},
       bestReal:score(real),checked};
 },'rational-held-unresolved');
}
export function runRationalHeld(input,artifact,issued,options){
 return cap(()=>{
   const source=structuredClone(input),image=structuredClone(artifact),command=structuredClone(issued);
   if(!same(image?.issue,command))return {status:'refused-before-held-argument-dispatch',reason:'driver invocation differs from checked exact argument'};
   const p=checkRationalHeld(source,image,options);
   if(p.status!=='original-rational-held-verified')return {status:'refused-before-held-argument-dispatch',checked:p};
   // The reference dispatcher instantiates the original driver from the
   // CHECKED issue. The numeric argument acts only in post-command modes.
   const s=read(source),u=parse(command.argument),r=runStochasticRace(nativeJob(s,u),p.native,options);
   if(r.status!=='native-timed-completed')return r;
   const actions=r.trace.filter(e=>e.kind==='dispatch'&&e.issuer==='client'&&e.address===command.address);
   need(actions.length===1,'missing checked original argument command in dispatched execution');
   return {...r,status:'native-rational-held-completed',issue:command,
      trace:r.trace.map(e=>e===actions[0]?{...e,argument:command.argument}:e)};
 },'rational-held-native-unresolved');
}
