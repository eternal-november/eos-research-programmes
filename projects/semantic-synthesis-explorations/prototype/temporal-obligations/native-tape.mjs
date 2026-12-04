// Two already-native cut/authority profiles. Synthesis uses the addressed
// race adapter; the independent evaluator reconstructs callback delivery
// from the unmodified original plant primitives and host declaration.
import {source,parse,zero,cmp,show,sub,flow,observation,stable,digest,Unsupported}
  from '../interruptible-hybrid/source.mjs';
import {nativeInitial,issueNative,stepNative} from '../interruptible-hybrid/native.mjs';
import {advance,entries,menu,readBoundary,exact,same,need}
  from '../timed-open-capabilities/race.mjs';
import {PROGRAM,validateProgram} from '../stochastic-interruptible-interaction/law.mjs';

export const FORMAT='timed-response-obligations/v1';
export {PROGRAM,digest,stable};
const object=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const dense=xs=>Array.isArray(xs)&&Object.keys(xs).length===xs.length;
const own=(o,k)=>Object.hasOwn(o,k);
const compact=x=>Object.fromEntries(Object.entries(x).filter(([,v])=>v!==undefined));
const allowed={
  wait:['role'],finish:['role'],arm:['role','op'],cancel:['role','effect'],dispatch:['role','op'],
  guard:['from','to'],fire:['op'],commit:['op'],deliver:['label','role'],
};
function rules(sourceRules,j,width,host){
 need(dense(sourceRules)&&sourceRules.length>0,'supply temporal clauses');
 function selector(m){
   need(object(m)&&typeof m.kind==='string'&&own(allowed,m.kind),'unknown temporal event sort');
   for(const [k,v] of Object.entries(m))if(k!=='kind'){
     need(allowed[m.kind].includes(k)&&typeof v==='string','unsupported temporal event selector');
     if(k==='op')need(own(j.operations,v),'unknown obligation operation');
     if(k==='label')need(own(j.routes,v),'unknown obligation report');
     if(k==='from'||k==='to')need(own(j.modes,v),'unknown obligation mode');
     if(k==='role')need(v==='client'||host&&v==='provider','role absent from the supplied target');
     if(k==='effect')need(['timer-removed','no-live-timer'].includes(v),'unknown cancellation effect');
   }
   return m;
 }
 const result=sourceRules.map(r=>{
   need(exact(r,['id','trigger','response','window','whilePending'])&&typeof r.id==='string'&&r.id.length>0,
      'invalid triggered temporal clause');
   need(dense(r.window)&&r.window.length===2,'expected physical interval [minimum,maximum]');
   const [min,max]=r.window.map(x=>parse(x));
   need(cmp(min,zero)>=0&&cmp(max,min)>=0,'invalid closed response window');
   need(dense(r.whilePending),'expected qualified affine hold assertions');
   const safe=r.whilePending.map(h=>{
      need(exact(h,['a','b'])&&dense(h.a)&&h.a.length===width,'bad native trajectory halfspace');
      return {a:h.a.map(x=>parse(x)),b:parse(h.b)};
   });
   return {id:r.id,trigger:selector(r.trigger),response:selector(r.response),min,max,safe};
 });
 need(new Set(result.map(x=>x.id)).size===result.length,'duplicate temporal clause label');
 return result;
}
const nativeRaw=(j,n,a)=>n.wake?issueNative(j,n.frame,a):stepNative(j,n.frame);
function rawAtom(kind,n,e,role){
 if(kind==='deadline')return null; // Native completion is a cut, not a response event.
 return compact({kind,op:e.op,label:e.label,
   role:kind==='deliver'?role:n.wake??undefined,
   from:kind==='guard'?n.frame.q:undefined,to:kind==='guard'?e.frame.q:undefined,
   effect:e.effect});
}
function piece(j,n,f,atom){
 return {from:n.frame.now,t:f.now,x:n.frame.y,
    l:flow(n.frame.y,j.modes[n.frame.q].v,sub(f.now,n.frame.now)),r:f.y,atom};
}
export function readJob(job){
 need(exact(job,['format','profile','native','lower','clauses'])&&job.format===FORMAT,'invalid temporal specification bundle');
 if(!['single','addressed'].includes(job.profile))throw new Unsupported('no qualified trace interpretation for target profile');
 const addressed=job.profile==='addressed',ctx=addressed?readBoundary(job.native):null,j=ctx?.j??source(job.native);
 if(addressed)validateProgram(ctx,'provider',job.lower);
 else need(job.lower===null,'single-recipient target has no lower executable');
 const R=rules(job.clauses,j,j.initial[0].x.length,addressed);
 const h=ctx?.host,lower=job.lower;
 const choices=addressed?[...new Map([h.client.start,...Object.values(h.client.reports)].flat().map(a=>[stable(a),a])).values()]:j.actions;
 function start(){
   return (addressed?entries(ctx):nativeInitial(j).map(frame=>({frame,wake:'client',report:null,
      view:null,starting:false}))).map(n=>({...n,p:lower?.initial??null}));
 }
 const external=(n)=>n.view??'start';
 const permitted=(n)=>n.wake==='client'?(addressed?menu(ctx,n):j.actions):[];
 function provider(n,next){
   if(next.wake!=='provider'||next.view===null)return n.p;
   const on=lower.rows[n.p].on;
   return own(on,next.view)?on[next.view]:null;
 }
 const record=(n,next,atom,complete)=>({next,complete,piece:piece(j,n,next.frame,atom)});
 function fromRaw(n,e){
   if(e.reason)return {bad:e.reason,kind:e.tag,at:e.cut??show(n.frame.now)};
   let wake=null,view=null,report=null;
   if(addressed&&n.starting)wake='client';
   else if(e.view!==undefined){
      report=e.label;wake=addressed?ctx.owners.get(report):'client';
      view=addressed?observation({...j,clock:ctx.clocks[wake]},report,e.frame.now):e.view;
   }
   const next={frame:e.frame,wake,view,report,starting:false};
   const p=provider(n,next);
   if(wake==='provider'&&p===null)return {bad:'missing original lower report branch',at:show(e.frame.now),kind:e.tag};
   return record(n,{...next,p},rawAtom(e.tag,n,e,wake),e.complete===true);
 }
 function original(n,a=null){
   let act=n.wake==='provider'?lower.rows[n.p].act:a;
   const grant=n.wake==='provider'?(n.report===null?h.provider.start:h.provider.reports[n.report]):permitted(n);
   if(n.wake&&!grant.some(x=>same(x,act))||!n.wake&&act!==null)
      return [{bad:'command outside original callback authority',at:show(n.frame.now)}];
   return nativeRaw(j,n,act).map(e=>fromRaw(n,e));
 }
 function search(n,a=null){
   if(!addressed)return original(n,a);
   const act=n.wake==='provider'?lower.rows[n.p].act:a;
   return advance(ctx,n,act).map(e=>{
      if(e.bad)return {bad:e.bad,at:e.token?.at??show(n.frame.now),kind:e.token?.kind};
      const p=provider(n,e.next);
      if(e.next.wake==='provider'&&p===null)
          return {bad:'missing actual provider branch',at:show(e.next.frame.now),kind:e.token.kind};
      const {kind,address,label,effect}=e.token;
      const op=address===undefined?undefined:Object.keys(ctx.addresses).find(x=>ctx.addresses[x]===address);
      const atom=rawAtom(kind,n,{op,label,effect,frame:e.next.frame},e.next.wake);
      return record(n,{...e.next,p},atom,e.complete);
   });
 }
 return {R,j,start,external,permitted,choices,original,search};
}
