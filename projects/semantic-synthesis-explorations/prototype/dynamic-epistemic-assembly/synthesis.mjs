import {checkOpenAssembly,installOpenAssembly} from '../open-assembly.mjs';
import {nativeArena,findIncomparability,checkIncomparableWitness,positive,need} from './arena.mjs';
import {track,emit} from './tracking.mjs';
export {checkIncomparableWitness};

const profile='two-actor/native-framed-dynamic-hierarchy/forced-grants/sure';
export const defaults={maxNativeStates:10000,maxNativeEdges:120000,maxWitnessProducts:400000,
 maxWitnessEdges:5000000,maxKnowledgeStates:40000,maxPrescriptions:250000,maxEffects:1800000,maxControllerRows:4096};
export function synthesizeDynamicAssembly(job,options={}){
 let summary;
 try{
   const o={...defaults,...options},spec=structuredClone(job);
   need(Object.keys(defaults).every(k=>positive(o[k])),'positive finite analysis and realization budgets required');
   const g=nativeArena(spec,o), h=findIncomparability(g,o);
   summary={nativeStates:g.states.length,nativeBranches:g.branches,recognizerProducts:h.products,recognizerCombinations:h.combinations};
   if(h.trace){
     const witness=checkIncomparableWitness(spec,h.trace);
     need(witness.status==='checked-native-incomparability','witness did not replay in the original native law');
     return {status:'outside-dynamic-hierarchy',profile,reason:'pointwise native information is incomparable',
       witness:h.trace,summary,realizabilityUndecided:true};
   }
   const k=track(g,o);Object.assign(summary,{knowledgeStates:k.states.length,prescriptions:k.choices,effects:k.effects});
   if(k.begin.some(x=>!k.wins.has(x.to)))
      return {status:'no-policy-in-native-dynamic-hierarchy',profile,summary,
        scope:'exact native finite support, forced response to every grant, sure completion, no assumed fairness and no guessed memory or horizon'};
   const {image,handoffs,localRows}=emit(g,k,o);
   const checked=checkOpenAssembly(spec,image,options);
   need(checked.status==='verified-open-assembly','original native checker did not certify derived controller',{checked});
   const installed=installOpenAssembly(spec,image,options);
   need(installed.status==='ready','native driver could not install derived controller',{obligation:installed.obligation,reason:installed.reason});
   return {status:'dynamic-open-assembly-synthesized',profile,image,checked,installation:installed.observability,
     summary:{...summary,handoffs,localRows,initialKnowledgeRank:Math.max(...k.begin.map(x=>k.wins.get(x.to).rank))}};
 }catch(e){
   return {status:e.outside?'outside-native-dynamic-profile':'dynamic-open-synthesis-unresolved',
     profile,reason:e.message,...(e.detail?{detail:e.detail}:{}),...(summary?{summary}:{})};
 }
}
