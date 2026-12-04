import {rational,show} from '../rational.mjs';
import {buildChecked,checkInstalled} from '../verify-installed.mjs';
import {lowerFeedback} from './lowering.mjs';
import {checkFeedbackOriginal,manifest} from './original.mjs';

// Acceptance on the lowered image alone is not an original-law proof.
export function compileFeedback(job,options={}){
 const l=lowerFeedback(job,options);
 if(l.status!=='derived-feedback-world')return l;
 const built=buildChecked(l.job);
 if(built.status!=='emitted')return {...built,domain:'derived exact bounded guarded feedback'};
 const check=checkInstalled(l.job,built);
 if(check.status!=='verified-relative-to-premises')return {status:'feedback-lowered-image-not-certified',check};
 const native=checkFeedbackOriginal(job,built.image,{budget:options.checkBudget??options.budget});
 if(native.status!=='original-feedback-verified')return {status:'feedback-candidate-not-certified',native};
 const scaled=built.claimed.map(w=>show(rational(BigInt(w),l.factor)));
 if(JSON.stringify(scaled)!==JSON.stringify(native.value))
   return {status:'feedback-candidate-not-certified',reason:'original and lowered scores disagree',native,scaled};
 return {status:'feedback-compiled',value:native.value,terminals:native.terminals,
    runsWith:'original-guarded-feedback-host',
    artifact:{manifest:manifest(job,built.image),program:built.image}};
}
