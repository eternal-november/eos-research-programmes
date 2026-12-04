// Independent original-law semantics. Nothing in this module uses the
// search kernel, its calculated crossing times, its graph or a proof receipt.
// The reference host uses this evaluator, not a compiled game's strategy.
import {Budget,Unsupported,add,cmp,counted,digest,div,dot,mul,observation,parse,
  reset,satisfies,show,source,stable,sub,zero} from "./source.mjs";

import {controllerProgram} from "./program.mjs";

export const IMAGE_FORMAT="interruptible-affine-controller-v0";
export const nativeInitial=j=>j.initial.map(({mode,x})=>{
  return {now:zero,q:mode,y:x,entered:zero,expiry:null,pending:null,mail:[],stopped:false};
});
const key=stable, keys=x=>Object.keys(x).sort();
const own=(o,k)=>Object.hasOwn(o,k);
const max=(a,b)=>cmp(a,b)>0?a:b;
const rejected=(reason,tag="invalid")=>({reason,tag});
const at=(n,tag,detail={})=>({frame:n,tag,...detail});
const tag=(s,kind,extra={})=>({time:show(s.now),kind,...extra});

function goal(j,n) {
  return j.goalModes.includes(n.q)&&satisfies(j.goalPredicates,n.y);
}
function report(j,n,label) {
  if(label===null) return [n];
  return j.routes[label].map(d=> d===null?n:{...n,mail:[...n.mail,[label,add(n.now,d)]]});
}
function begin(j,n,op,kind) {
  if(n.pending!==null)return [rejected("actuator slot already irrevocably in flight",kind)];
  return j.latencies[op].map(delay=>at({...n,pending:[op,add(n.now,delay)]},kind,{op}));
}

export function issueNative(j,n,act) {
  if(!satisfies(j.invariant,n.y))return [rejected("invariant at a delivered cut")];
  if(n.stopped)return [rejected("controller called after finish")];
  switch(act[0]) {
    case "wait": return [at(n,"wait")];
    case "cancel": return [at({...n,expiry:null},"cancel",{effect:n.expiry===null?"no-live-timer":"timer-removed"})];
    case "dispatch": return begin(j,n,act[1],"dispatch");
    case "arm": return n.expiry!==null?[rejected("timer slot already armed","arm")]:
      [at({...n,expiry:[act[1],add(n.now,parse(act[2]))]},"arm",{op:act[1],delay:act[2]})];
    case "finish":
      return n.expiry!==null||n.pending!==null||n.mail.length||!goal(j,n)
        ?[rejected("finish before goal or before draining timer, committed effects or reports","finish")]
        :[at({...n,stopped:true},"finish")];
    default: return [rejected("unknown instruction")];
  }
}
function advanceValue(y,v,d) {
  return y.map((u,i)=>add(u,mul(d,v[i])));
}
function flowSafe(j,n,v,d) {
  // Independent extremum calculation for each affine invariant over the
  // *whole* segment. A decreasing linear term is smallest at the right end.
  return j.invariant.every(h=>{
    const value=dot(h.a,n.y), slope=dot(h.a,v);
    return cmp(cmp(slope,zero)<0?add(value,mul(slope,d)):value,h.b)>=0;
  });
}

function crossing(n,v,g) {
  // Solve two interval constraints in absolute time using the affine root.
  // Unlike the compiler, do not first evaluate the guard at the dwell cut.
  const l=max(n.now,add(n.entered,g.dwell));
  const b=sub(g.b,dot(g.a,n.y)), a=dot(g.a,v), s=cmp(a,zero);
  if (!s) return cmp(b,zero)>0?null:l;
  const root=add(n.now,div(b,a));
  if (s>0)return max(l,root);
  return cmp(l,root)>0?null:l;
}
export function stepNative(j,n) {
  const m=j.modes[n.q], all=[];
  m.edges.forEach((e,i)=>{
    const t=crossing(n,m.v,e);
    if(t!==null)all.push([t,"guard",i]);
  });
  if(n.expiry!==null)all.push([n.expiry[1],"fire",0]);
  if(n.pending!==null)all.push([n.pending[1],"commit",0]);
  for(const [i,[,t]] of n.mail.entries())all.push([t,"deliver",i]);
  all.sort((a,b)=>cmp(a[0],b[0]));
  const next=all.length&&cmp(all[0][0],j.deadline)<=0 ? all[0][0] : j.deadline;
  const delta=sub(next,n.now);
  if(cmp(delta,zero)<0)throw Error("native clock moved backwards");
  if(!flowSafe(j,n,m.v,delta))return [{
    ...rejected("continuous invariant violated before next event","flow"),
    cut:show(next)}];
  const f={...n,now:next,y:advanceValue(n.y,m.v,delta)};
  if(!all.length||cmp(all[0][0],next)>0) {
    if(n.stopped&&goal(j,f)&&f.expiry===null&&f.pending===null&&!f.mail.length)
      return [{...at(f,"deadline"),complete:true}];
    return [{...rejected("deadline without successful settled finish","deadline"),cut:show(next)}];
  }
  const simultaneous=all.filter(([t])=>cmp(t,next)===0), chosen=new Set();
  for(const order of j.orders) {
    for(const kind of order) {
      const candidates=simultaneous.filter(e=>e[1]===kind);
      if(candidates.length) {candidates.forEach(e=>chosen.add(e));break;}
    }
  }
  const outcomes=[];
  for(const [,_kind,i] of chosen) {
    switch(_kind) {
      case "guard":{
        const e=m.edges[i];
        const nextState={...f,q:e.to,y:reset(e.r,f.y),entered:f.now};
        for(const q of report(j,nextState,e.report))outcomes.push(at(q,"guard",{from:n.q,to:e.to,edge:i}));
        break;
      }
      case "fire":{
        const [op]=f.expiry;
        for(const r of begin(j,{...f,expiry:null},op,"fire")) {
          if(r.reason)outcomes.push(r);
          else for(const q of report(j,r.frame,j.alarmReport))outcomes.push(at(q,"fire",{op}));
        }
        break;
      }
      case "commit":{
        const [op]=f.pending,o=j.operations[op];
        if(!o.from.includes(f.q)||!satisfies(o.require,f.y)){
          outcomes.push({...rejected("irrevocable command invalid in native commit state","commit"),op,cut:show(f.now)});
          break;
        }
        const nextState={...f,pending:null,q:o.to,y:reset(o.r,f.y),entered:f.now};
        for(const q of report(j,nextState,o.report))outcomes.push(at(q,"commit",{op}));
        break;
      }
      case "deliver":{
        const [label]=f.mail[i], mail=f.mail.slice();mail.splice(i,1);
        outcomes.push(at({...f,mail},"deliver",{label,...(!f.stopped?{view:observation(j,label,f.now)}:{})}));
        break;
      }
    }
  }
  // A reset may break safety even if a zero-time successor would restore it.
  return outcomes.map(e=>e.frame&&!satisfies(j.invariant,e.frame.y)
    ?{...rejected("invariant violated by event reset",e.tag),cut:show(e.frame.now),event:e.op??e.to}:e);
}

function checkedImage(job,j,x) {
  if(x===null || typeof x!=="object"||keys(x).join()!=="format,initial,job,rows"||
    x.format!==IMAGE_FORMAT||x.job!==digest(job)||
    !Array.isArray(x.rows)||Object.keys(x.rows).length!==x.rows.length || !x.rows.length||
    !Number.isSafeInteger(x.initial)||x.initial<0||x.initial>=x.rows.length)
    throw new TypeError("malformed or stale controller image");
  const allow=new Set(j.actions.map(key));
  for(const r of x.rows) {
    if(r===null||typeof r!=="object"||keys(r).join()!=="act,on"||
      !Array.isArray(r.act)||!allow.has(key(r.act))||
      r.on===null||typeof r.on!=="object"||Array.isArray(r.on))
      throw new TypeError("invalid executable instruction");
    if(Object.values(r.on).some(i=>!Number.isSafeInteger(i)||i<0||i>=x.rows.length))
      throw new TypeError("invalid executable branch destination");
  }
}

const unwrap=e=>{
  const {tag:kind,frame,op,delay,label,view,reason,cut,effect,edge,from,to}=e;
  return Object.fromEntries(Object.entries({kind,time:frame?show(frame.now):cut,op,delay,label,view,reason,effect,edge,from,to})
    .filter(([,v])=>v!==undefined));
};
const push=(path,event)=>({path,event});
function unravel(link) {
  const stack=[];
  while(link){stack.push(link.event);link=link.path;}
  return stack.reverse();
}
export function verifyHybrid(job,image,{budget=1_000_000}={}) {
  try {
    const j=source(job), meter=counted(budget);
    checkedImage(job,j,image);
    const obs=image.rows.map(()=>new Set()), seenRows=new Set(), seen=new Set();
    const stack=nativeInitial(j).map((frame,i)=>({frame,pc:image.initial,wake:true,
      path:push(null,tag(frame,"start",{initial:i}))}));
    let completed=0;
    while(stack.length){
      meter.tick();
      const {frame,pc,wake,path}=stack.pop();
      const sig=stable([frame,pc,wake]);if(seen.has(sig))continue;seen.add(sig);
      const instruction=image.rows[pc];
      if(wake)seenRows.add(pc);
      for(const e of wake?issueNative(j,frame,instruction.act):stepNative(j,frame)) {
        const tale=push(path,unwrap(e));
        if(e.reason)return {status:"rejected",reason:e.reason,trace:unravel(tale)};
        if(e.complete){completed++;continue;}
        if(e.view===undefined) stack.push({frame:e.frame,pc,wake:false,path:tale});
        else {
          if(!own(instruction.on,e.view))return {status:"rejected",
            reason:"no emitted branch for actually delivered report",trace:unravel(tale)};
          obs[pc].add(e.view);
          stack.push({frame:e.frame,pc:instruction.on[e.view],wake:true,path:tale});
        }
      }
    }
    if(!completed||seenRows.size!==image.rows.length||obs.some((s,i)=>s.size!==keys(image.rows[i].on).length))
      return {status:"rejected",reason:"controller is not a success-bearing trimmed delivered-history image"};
    return {status:"verified",prefixes:seen.size,terminalStates:completed};
  } catch(e) {
    if(e instanceof Budget)return {status:"unresolved",reason:e.message};
    if(e instanceof Unsupported)return {status:"unsupported",reason:e.message};
    if(e instanceof TypeError)return {status:"invalid-input",reason:e.message};
    throw e;
  }
}

export function runHybrid(job,image,{schedule=[],budget=1_000_000}={}) {
  // Deterministic driver for one selected admitted native execution, using
  // explicit environment choices. Checked again before issuing any command.
  const checked=verifyHybrid(job,image,{budget});
  if(checked.status!=="verified")return {status:"refused-before-dispatch",native:checked};
  if(!Array.isArray(schedule)||schedule.some(i=>!Number.isSafeInteger(i)||i<0))
    return {status:"driver-choice-not-admitted"};
  const j=source(job), meter=counted(budget);let index=0;
  const take=xs=>xs.length===1?xs[0]:xs[schedule[index++]??0];
  let n=take(nativeInitial(j)),wake=true;
  if(!n)return {status:"driver-choice-not-admitted"};
  const program=controllerProgram(image);
  let act=program.start();
  const trace=[tag(n,"start")];
  while(true) {
    try {meter.tick();} catch(e) {
      if(e instanceof Budget)return {status:"unresolved-run",trace};
      throw e;
    }
    const r=take(wake?issueNative(j,n,act):stepNative(j,n));
    if(!r)return {status:"driver-choice-not-admitted",trace};
    trace.push(unwrap(r));
    if(r.reason)return {status:"unexpected-native-refusal",trace};
    if(r.complete)return {status:"completed",trace,final:{mode:r.frame.q,x:r.frame.y.map(show),time:show(r.frame.now)}};
    n=r.frame;wake=r.view!==undefined;
    if(wake)act=program.receive(r.view);
  }
}
