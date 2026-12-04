import {compileController} from '../core.mjs';
import {OpenKernelCase} from '../world.mjs';
import {counted} from '../interruptible-hybrid/source.mjs';
import {openResidual,progress,finish} from '../temporal-obligations/residual.mjs';
import {readPath,qualify,manifest,scoped} from './source.mjs';
import {roots,held,hostKey} from './path.mjs';
import {asTimed,spanHolds} from './polynomial.mjs';
import {verifyOriginal} from './original.mjs';

function derived(m,options){
 const tick=counted(options.budget??1_000_000).tick;
 const initial=roots(m).map(({g,w,...x})=>({x:{...x,q:openResidual(),bad:false},g,w}));
 function step(op,z){
   let native;
   try{native=held(m,{...z.x,g:z.g,w:z.w},op,false,tick);}
   catch(e){
      if(!e.status?.startsWith('unqualified-'))throw e;
      const blocked=new OpenKernelCase('connected-held-path-events',op,{});
      blocked.requires={sort:'qualified native occurrence tape',operation:op,status:e.status,reason:e.message,...e.requires};
      throw blocked;
   }
   if(native.bad){
     // The fit is refuted, not the grant or transition law. Even this
     // privately marked branch uses only original possible report keys.
     let labels;
     try{labels=m.reports(native.end,op);}catch(e){
        // The proven failure is already enough for sure safety, but without
        // an actual report relation we must not manufacture a transition.
        const blocked=new OpenKernelCase('connected-held-path-events',op,{});
        blocked.requires={sort:'original sampled delivery',operation:op,reason:e.message};throw blocked;
     }
     return labels.map(label=>[hostKey(label),{...z,x:{...z.x,bad:true}}]);
   }
   const next=(q,p)=>{tick();return progress(m.rules,q,p,spanHolds);};
   const common=native.before.reduce(next,z.x.q);
   return native.outcomes.map(({label,piece})=>{
      const q=next(common,piece),{x,t,goal}=native.after;
      return [hostKey(label),{...z,x:{x,t,goal,q,bad:Boolean(q.bad)}}];
   });
 }
 const world={ops:Object.fromEntries([...m.ports].map(([k])=>[k,z=>step(k,z)]))};
 const doctrine={floors:m.specification.floors.map(()=>0n),score:()=>0n,
    done:s=>s.goal===true&&finish(s.q,asTimed(s.t))===null};
 return {world,initial,source:m.specification.procedure,doctrine,target:{ports:m.D.target.ports},
   semantics:'support',interpretation:'exact',cutGuard:{assertion:'sure native whole-span and temporal safety',holds:x=>!x.bad}};
}
export function compile(job,options={}){
 return scoped(()=>{
   const m=qualify(readPath(job),'component',options);
   const candidate=compileController(derived(m,options));
   if(candidate.status!=='emitted')return {status:candidate.status,domain:'qualified finite sequence of exact connected holds',
      ...(candidate.holes?{holes:candidate.holes}:{}),...(candidate.blocked?{blocked:candidate.blocked}:{}),
      ...(candidate.candidates!==undefined?{candidates:candidate.candidates}: {})};
   const image=candidate.program;
   const native=verifyOriginal(job,image,{...options,budget:options.checkBudget??options.budget});
   if(native.status!=='original-connected-event-verified')return {status:'connected-event-candidate-not-certified',native};
   return {status:'connected-event-compiled',artifact:{manifest:manifest(m,image),image},
      originalPaths:native.paths,terminals:native.terminals};
 });
}
