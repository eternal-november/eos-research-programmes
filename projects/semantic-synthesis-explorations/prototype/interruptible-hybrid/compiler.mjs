import {Budget,Unsupported,counted,digest,source} from "./source.mjs";
import {initialState,prefixClosure} from "./race-prefix.mjs";
import {solveKnowledge} from "./knowledge-game.mjs";
import {IMAGE_FORMAT,verifyHybrid} from "./native.mjs";


export function compileHybrid(job,{budget=1_000_000,checkBudget=budget}={}) {
  try {
    const j=source(job), clock=counted(budget);
    const k=solveKnowledge(j.initial.map(initialState),j.actions,prefixClosure(j,clock.tick),clock.tick);
    if(!k.won) return {status:"no-policy-in-exact-profile",knowledgeStates:k.count,
      reason:"no strategy on the declared delivered-history interface meets the authored deadline and invariant"};
    const image={format:IMAGE_FORMAT,job:digest(job),initial:0,rows:k.rows};
    const accepted=verifyHybrid(job,image,{budget:checkBudget});
    if(accepted.status!=="verified") return {status:"candidate-not-certified",native:accepted};
    return {status:"compiled",image,knowledgeStates:k.count,verifiedExecutions:accepted.prefixes};
  } catch(error) {
    if(error instanceof Unsupported)return {status:"unsupported",reason:error.message};
    if(error instanceof Budget)return {status:"unresolved",reason:error.message};
    if(error instanceof TypeError)return {status:"invalid-source",reason:error.message};
    throw error;
  }
}
