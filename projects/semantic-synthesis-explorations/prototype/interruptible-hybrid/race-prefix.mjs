// Derive a finite support game lazily from the direct first-hit construction.
// This is the search-side interpreter; native.mjs never imports it.
import {add,cmp,dot,flow,mul,observation,parse,reset,satisfies,
  show,stable,sub,div,zero} from "./source.mjs";

export const initialState=({mode,x})=>({t:zero,entered:zero,mode,x,alarm:null,
  commit:null,packets:[],closed:false});
const max=(a,b)=>cmp(a,b)>=0?a:b;
const score=(e,x)=>sub(dot(e.a,x),e.b);
const atGoal=(j,s)=>j.goalModes.includes(s.mode)&&satisfies(j.goalPredicates,s.x);
const sorted=ps=>ps.slice().sort((a,b)=>cmp(a.t,b.t)||(a.label<b.label?-1:a.label>b.label?1:0));

function scheduleReport(j,s,label) {
  if (label===null) return [s];
  return j.routes[label].map(d=>d===null?s:{...s,
    packets:sorted([...s.packets,{t:add(s.t,d),label}])});
}
function launch(j,s,op) {
  if (s.commit!==null) return [];
  return j.latencies[op].map(l=>({...s,commit:{t:add(s.t,l),op}}));
}
function action(j,s,a) {
  switch (a[0]) {
    case "wait":return [s];
    case "finish":return atGoal(j,s)&&s.alarm===null&&s.commit===null&&!s.packets.length?
      [{...s,closed:true}]:[];
    case "cancel":return [{...s,alarm:null}];
    case "dispatch":return launch(j,s,a[1]);
    case "arm":return s.alarm===null?
      [{...s,alarm:{t:add(s.t,parse(a[2])),op:a[1]}}]:[];
    default:throw Error("bad compiled action");
  }
}
function earliestGuard(s,m,e) {
  // Guard is closed: a hit at an endpoint or on entry is an event.
  const dwell=max(zero,sub(e.dwell,sub(s.t,s.entered)));
  const velocity=dot(e.a,m.v);
  const atDwell=add(score(e,s.x),mul(velocity,dwell));
  if (cmp(atDwell,zero)>=0) return add(s.t,dwell);
  if (cmp(velocity,zero)<=0) return null;
  return add(add(s.t,dwell),div(sub(zero,atDwell),velocity));
}
function events(j,s,m) {
  const queue=m.edges.flatMap((e,i)=>{
    const t=earliestGuard(s,m,e);
    return t===null?[]:[{kind:"guard",t,i}];
  });
  if (s.alarm!==null) queue.push({kind:"fire",t:s.alarm.t});
  if (s.commit!==null) queue.push({kind:"commit",t:s.commit.t});
  s.packets.forEach(({t},i)=>queue.push({kind:"deliver",t,i}));
  const t=queue.reduce((least,e)=>cmp(e.t,least)<0?e.t:least,j.deadline);
  const tied=queue.filter(e=>cmp(e.t,t)===0);
  if (!tied.length) return {t,schedule:[]};
  const classes=new Set(tied.map(e=>e.kind));
  const winners=new Set(j.orders.map(os=>os.find(k=>classes.has(k))));
  return {t,schedule:tied.filter(e=>winners.has(e.kind))};
}
function occur(j,s,m,e) {
  switch (e.kind) {
    case "guard": {
      const g=m.edges[e.i];
      return {states:scheduleReport(j,{...s,entered:s.t,mode:g.to,x:reset(g.r,s.x)},g.report)};
    }
    case "fire": {
      const op=s.alarm.op;
      return {states:launch(j,{...s,alarm:null},op).flatMap(q=>scheduleReport(j,q,j.alarmReport))};
    }
    case "commit": {
      const o=j.operations[s.commit.op];
      if (!o.from.includes(s.mode)||!satisfies(o.require,s.x)) return {states:[]};
      return {states:scheduleReport(j,{...s,entered:s.t,mode:o.to,x:reset(o.r,s.x),commit:null},o.report)};
    }
    case "deliver": {
      const label=s.packets[e.i].label;
      return {states:[{...s,packets:s.packets.filter((_,i)=>e.i!==i)}],
        view:s.closed?undefined:observation(j,label,s.t)};
    }
  }
}
export function prefixClosure(j,tick) {
  const memo=new Map();
  return (state,a)=>{
    const key=stable([state,a]);
    if (memo.has(key))return memo.get(key);
    const stack=action(j,state,a);
    const next=new Map(), visited=new Set();
    let bad=!stack.length||!satisfies(j.invariant,state.x),good=false;
    while (stack.length) {
      tick();
      const s=stack.pop(), sig=stable(s);
      if (visited.has(sig)) continue;
      visited.add(sig);
      const m=j.modes[s.mode], {t,schedule}=events(j,s,m);
      const x=flow(s.x,m.v,sub(t,s.t)), cut={...s,t,x};
      if (!satisfies(j.invariant,s.x)||!satisfies(j.invariant,x)) {bad=true;continue;}
      if (!schedule.length) {
        if (s.closed&&atGoal(j,cut)&&cut.alarm===null&&cut.commit===null&&!cut.packets.length) good=true;
        else bad=true;
        continue;
      }
      for (const e of schedule) {
        const r=occur(j,cut,m,e);
        if (!r.states.length) bad=true;
        for (const n of r.states) {
          if (!satisfies(j.invariant,n.x)) {bad=true;continue;}
          if (r.view===undefined) stack.push(n);
          else {
            if(!next.has(r.view))next.set(r.view,new Map());
            next.get(r.view).set(stable(n),n);
          }
        }
      }
    }
    const r={bad,good,next:new Map([...next].map(([k,m])=>[k,[...m.values()]]))};
    memo.set(key,r);
    return r;
  };
}
