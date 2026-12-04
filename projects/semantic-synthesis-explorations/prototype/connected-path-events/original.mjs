// The direct gate reconstructs the original unsummarized connected law,
// checks original trajectories, enumerates real report branches and scans
// original occurrence tapes. No generated residual or solver graph is used.
import {guardedStream} from '../installed-stream.mjs';
import {counted} from '../interruptible-hybrid/source.mjs';
import {interpretTape} from '../temporal-obligations/occurrences.mjs';
import {readPath,qualify,exact,need,scoped,manifest,digest} from './source.mjs';
import {roots,held,hostKey,pretty} from './path.mjs';
import {spanHolds} from './polynomial.mjs';

const own=(o,k)=>Object.hasOwn(o,k);
const invalid=(reason,more={})=>({status:'original-connected-event-rejected',reason,...more});
function split(img,ports){
 const idx=i=>Number.isSafeInteger(i)&&i>=0&&i<img.rows.length;
 need(exact(img,['start','rows'])&&Array.isArray(img.rows)&&idx(img.start)&&
   Object.keys(img.rows).length===img.rows.length,'malformed emitted held executable');
 const addresses=new Map([...ports].map(([op,a])=>[a,op]));
 for(const r of img.rows)need(exact(r,['done'])&&r.done===true||
    exact(r,['port','exits'])&&addresses.has(r.port)&&r.exits!==null&&typeof r.exits==='object'&&
    !Array.isArray(r.exits)&&Object.values(r.exits).every(idx),'invalid original held image instruction');
 return addresses;
}
function runtime(m,image,opt){
 const addresses=split(image,m.ports),tick=counted(opt.budget??1_000_000).tick;
 let terminals=0,paths=0;
 function visit(states,pc,phase){
   tick();const row=image.rows[pc];
   if(phase===m.menus.length){
     if(row.done!==true)return invalid('not settled after the authored source');
     for(const s of states){
        if(!s.goal)return invalid('original terminal halfspace', {trace:pretty(s.tape)});
        const v=interpretTape(m.rules,s.tape,true,tick,spanHolds);
        if(v.status!=='satisfied')return invalid('original bounded response', {trace:pretty(s.tape),witness:v.witness});
     }
     terminals+=states.length;return {pc,done:true};
   }
   const op=addresses.get(row.port);
   if(!m.menus[phase].includes(op))return invalid('outside authorized source choice or stopped early');
   const outgoing=new Map();
   for(const s of states){
      const q=held(m,s,op,true,tick);++paths;
      if(q.bad)return invalid(q.bad,{operation:op,trace:pretty(s.tape)});
      for(const o of q.outcomes){
         const tag=hostKey(o.label);
         if(!own(row.exits,tag))return invalid('missing actual sampled report',{operation:op,report:o.label});
         if(!outgoing.has(tag))outgoing.set(tag,[]);
         outgoing.get(tag).push({...q.after,tape:s.tape.concat(q.before,o.piece)});
      }
   }
   const next={};
   for(const [tag,ss] of outgoing){
      const q=visit(ss,row.exits[tag],phase+1);
      if(q.status)return q;
      next[tag]=q;
   }
   return {pc,done:false,next};
 }
 const delivery=visit(roots(m).map(s=>({...s,tape:[]})),image.start,0);
 return delivery.status?delivery:{status:'original-connected-event-verified',terminals,paths,delivery};
}
export function verifyOriginal(job,image,options={}){
 return scoped(()=>runtime(qualify(readPath(job),'original',options),image,options),'original-connected-event-invalid');
}
export function install(job,artifact,options={}){
 return scoped(()=>{
   const m=qualify(readPath(job),'original',options),a=structuredClone(artifact);
   need(a?.image&&digest(a.manifest)===digest(manifest(m,a.image)),'stale original path law, target, specification, or image');
   const checked=runtime(m,a.image,options);
   if(checked.status!=='original-connected-event-verified')return {status:'refused-before-dispatch',checked};
   const holds=new Map(m.D.target.ports.map(p=>[p.address,m.D.target.holds[p.op].slice()]));
   return guardedStream(a.image,checked.delivery,null,holds);
 },'refused-before-dispatch');
}
export function reference(job,artifact,{initial=0,reportChoices=[],...options}={}){
 return scoped(()=>{
   const machine=install(job,artifact,options);
   if(machine.status!=='ready')return machine;
   const m=qualify(readPath(job),'original',options),addresses=split(artifact.image,m.ports);
   let state=roots(m)[initial],trace=[],i=0;
   need(state,'unknown reference initial support atom');
   const tick=counted(options.budget??1_000_000).tick;
   while(machine.current().status==='command'){
     const {address}=machine.current(),op=addresses.get(address),q=held(m,state,op,true,tick);
     need(!q.bad,'original law unexpectedly unqualified after gate');
     const o=q.outcomes[reportChoices[i++]??0];need(o,'invalid reference quantization option');
     const result=machine.receive([o.label],m.D.target.holds[op][0]);
     need(['command','done'].includes(result.status),'dispatch refused original sampled receipt');
     trace=trace.concat(pretty([...q.before,o.piece]));state=q.after;
   }
   return {status:'original-connected-event-settled',commands:i,trace};
 },'original-connected-event-run-invalid');
}
// Stronger simple baseline: recurse on complete original histories and
// actual report groups, with no generated temporal fold or solver artifact.
export function directFeasibility(job,options={}){
 return scoped(()=>{
   const m=qualify(readPath(job),'original',options),tick=counted(options.budget??1_000_000).tick;
   const sat=s=>s.goal&&interpretTape(m.rules,s.tape,true,tick,spanHolds).status==='satisfied';
   let proposals=0;const openings=new Map();
   // Three-valued disjunction of commanded choices and conjunction of
   // original report groups. A witnessed bad branch refutes that candidate
   // even if a different branch is open, but a merely open arm is not lost.
   function wins(ss,i){
      tick();if(i===m.menus.length)return ss.every(sat);
      let openChoice=false;
      for(const op of m.menus[i]){
         ++proposals;const byReport=new Map();let openArm=false,bad=false;
         for(const s of ss){
            let q;
            try{q=held(m,s,op,true,tick);}catch(e){
               if(!e.status?.startsWith('unqualified-'))throw e;
               openings.set(e.status,{status:e.status,reason:e.message});
               openArm=true;continue;
            }
            if(q.bad){bad=true;break;}
            for(const a of q.outcomes){
               if(!byReport.has(a.label))byReport.set(a.label,[]);
               byReport.get(a.label).push({...q.after,tape:s.tape.concat(q.before,a.piece)});
            }
         }
         if(bad)continue;
         if(openArm){openChoice=true;continue;} // Unknown support could enlarge an existing report group.
         for(const xs of byReport.values()){
            const w=wins(xs,i+1);
            if(w===false){bad=true;break;}
            if(w===null)openArm=true;
         }
         if(!bad&&!openArm)return true;
         if(!bad&&openArm)openChoice=true;
      }
      return openChoice?null:false;
   }
   const winning=wins(roots(m).map(s=>({...s,tape:[]})),0);
   return winning===null?{status:'direct-original-connected-event-unresolved',openings:[...openings.values()],proposals}:
    {status:'direct-original-connected-event-comparison',winning,proposals};
 });
}
