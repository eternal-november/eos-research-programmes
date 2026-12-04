import {rat,parse,show,add,mul,sub,cmp,zero} from '../interruptible-hybrid/source.mjs';
import {need,exact,same} from '../timed-open-capabilities/race.mjs';
import {FORMAT,PROGRAM,one,total,digest} from '../stochastic-interruptible-interaction/law.mjs';
import {constant,linear,plus,minus,scale,linProduct,signAt} from './quadratic.mjs';

export const SOURCE='rational-held-argument/v1', IMAGE='native-rational-held-image/v1';
export const argumentOp='driveHeld';
const record=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const has=(x,k)=>Object.hasOwn(x,k);
const names=(s)=>typeof s==='string'&&/^[A-Za-z][A-Za-z0-9._-]{0,45}$/.test(s)&&!['constructor','prototype'].includes(s);
const port=s=>typeof s==='string'&&s.length>0;
const positive=q=>cmp(q,zero)>0;
function dense(x,n){return Array.isArray(x)&&x.length===Object.keys(x).length&&(n===undefined||x.length===n)&&Array.from({length:x.length},(_,i)=>i).every(i=>has(x,i));}
const rational=(x)=>parse(x);
const vec=(w,n)=>{
 need(dense(w,n),'expected dense authored rational vector');
 return w.map(rational);
};
const affine=o=>{
 need(exact(o,['base','gain']),'expected the supplied affine dependence on the exact argument');
 return [rational(o.base),rational(o.gain)];
};
const evalLinear=(c,u)=>add(c[0],mul(c[1],u));
const dot=(a,x)=>a.reduce((v,k,i)=>add(v,mul(k,x[i])),zero);
const obey=(hs,x)=>hs.every(h=>cmp(dot(h.a,x),h.b)>=0);
const fix=s=>s.map(show);
const apply=(c,x)=>c.rows.map((a,i)=>add(dot(a,x),c.bias[i]));
const code=(label)=>JSON.stringify(['report',label,null]);
export const correctionOp=i=>'apply'+String(i);

export function read(source){
 need(exact(source,['format','environment','target','mission'])&&source.format===SOURCE,'expected a single authored exact rational held-argument profile');
 const {environment:e,target:t,mission:m}=source;
 need(exact(e,['entry','branches','corrections'])&&dense(e.entry)&&e.entry.length>0&&e.entry.length<=8&&
    dense(e.branches)&&e.branches.length>0&&e.branches.length<=8&&dense(e.corrections)&&e.corrections.length>0&&e.corrections.length<=8,
    'finite supported joint rows, dimension or correction budget unsupported');
 const n=e.entry.length,x=vec(e.entry,n);
 need(exact(t,['argument','correctionLatency','deadline','menus'])&&
    exact(t.argument,['port','min','max','latency'])&&port(t.argument.port)&&record(t.menus),
    'only unclocked addressed callbacks, exact rational argument domain and one pre-draw actuation are supported');
 const lo=rational(t.argument.min),hi=rational(t.argument.max),latency=rational(t.argument.latency),
   after=rational(t.correctionLatency),deadline=rational(t.deadline);
 need(cmp(lo,hi)<=0&&positive(latency)&&positive(after)&&positive(deadline),'invalid driver interval, commit latency or horizon');
 const branches=e.branches.map(b=>{
    need(exact(b,['weight','begin','velocity','hold','report'])&&dense(b.velocity,n)&&names(b.report)&&b.report!=='settled',
      'invalid original joint held lottery atom');
    const p=rational(b.weight),begin=vec(b.begin,n),v=b.velocity.map(affine),d=affine(b.hold);
    need(cmp(p,zero)>=0&&positive(evalLinear(d,lo))&&positive(evalLinear(d,hi)),
      'weights nonnegative and every authored native hold positive throughout the actuator domain');
    return {p,begin,v,d,report:b.report};
 });
 need(cmp(total(branches.map(b=>b.p)),one)===0,'one original joint law with complete exact mass required');
 const corrections=e.corrections.map((a,i)=>{
    need(exact(a,['port','rows','bias'])&&port(a.port)&&dense(a.rows,n),'invalid authored native correction');
    return {port:a.port,rows:a.rows.map(r=>vec(r,n)),bias:vec(a.bias,n),i};
 });
 need(new Set([t.argument.port,...corrections.map(c=>c.port)]).size===corrections.length+1,'duplicate native command address');
 const rs=[...new Set(branches.map(b=>b.report))].sort();
 need(exact(t.menus,rs),'give one fixed actual menu per delivered report, not per hidden atom or clock');
 for(const [r,is] of Object.entries(t.menus))
    need(dense(is)&&is.length>0&&new Set(is).size===is.length&&is.every(i=>Number.isSafeInteger(i)&&i>=0&&i<corrections.length),
      'invalid or ambiguous report-specific correction authority at '+r);
 need(exact(m,['safe','goal','floor'])&&dense(m.safe)&&dense(m.goal),'expected safe on whole trajectory and terminal probability mission');
 const h=a=>{
    need(exact(a,['a','b']),'invalid native halfspace');
    return {a:vec(a.a,n),b:rational(a.b)};
 };
 const safe=m.safe.map(h),goal=m.goal.map(h),floor=rational(m.floor);
 need(cmp(floor,zero)>=0&&cmp(floor,one)<=0,'probability floor outside [0,1]');
 return {n,x,lo,hi,latency,after,deadline,branches,corrections,menus:t.menus,port:t.argument.port,safe,goal,floor};
}
export function issueOf(s,u){
 need(cmp(u,s.lo)>=0&&cmp(u,s.hi)<=0,'exact native argument outside driver authorization');
 return {address:s.port,argument:show(u)};
}
function dotPoly(a,x){return a.reduce((v,k,i)=>plus(v,scale(k,x[i])),constant(zero));}
const cuts=(hs,x)=>hs.map(h=>minus(dotPoly(h.a,x),constant(h.b)));
export function deriveSigns(s){
 const common=cuts(s.safe,s.x.map(constant));
 const branches=s.branches.flatMap((b,i)=>{
   if(!positive(b.p))return [];
   const d=linear(...b.d);
   const end=b.v.map((v,j)=>plus(constant(b.begin[j]),linProduct(d,linear(...v))));
   const remaining=sub(s.deadline,s.latency);
   const postCut=end.map((_,j)=>plus(constant(b.begin[j]),scale(remaining,linear(...b.v[j]))));
   const before=[...cuts(s.safe,b.begin.map(constant)),...cuts(s.safe,end),
       minus(constant(sub(remaining,s.after)),d)];
   // Keep a separate arrival cut even when no full continuation can
   // finish. If the physical limit ends a hold first, preserve safety to
   // that limit; don't identify "cue then late commit" with "no cue".
   const horizonMarks=[minus(constant(remaining),d),...cuts(s.safe,postCut)];
   const actions=s.menus[b.report].map(j=>{
      const c=s.corrections[j],x=c.rows.map((r,i)=>plus(dotPoly(r,end),constant(c.bias[i])));
      return {i:j,safe:cuts(s.safe,x),goal:cuts(s.goal,x)};
   });
   return [{i,p:b.p,before,horizonMarks,report:b.report,actions}];
 });
 const polynomials=[...common,constant(sub(s.deadline,s.latency)),...branches.flatMap(b=>[...b.before,...b.horizonMarks,...b.actions.flatMap(a=>[...a.safe,...a.goal])])];
 return {polynomials,common,branches};
}
export function signedValue(s,forms,u){
 const pass=ps=>ps.every(p=>signAt(p,u)>=0);
 if(!pass(forms.common)||forms.branches.some(b=>!pass(b.before)))return null;
 const by=new Map();
 for(const b of forms.branches){
   if(!by.has(b.report))by.set(b.report,[]);by.get(b.report).push(b);
 }
 let value=zero;
 for(const [r,bs] of by){
    let best=null;
    for(const i of s.menus[r]){
       const pairs=bs.map(b=>[b,b.actions.find(x=>x.i===i)]);
       if(pairs.some(([_,a])=>!pass(a.safe)))continue;
       const v=total(pairs.flatMap(([b,a])=>pass(a.goal)?[b.p]:[]));
       if(best===null||cmp(v,best)>0)best=v;
    }
    if(best===null)return null;value=add(value,best);
 }
 return value;
}

/** Instantiate supplied physical laws for the precise argument in the
 * driver issue; Entry and the grant do not depend on it.  Its first effect
 * is after the actual drive dispatch commits and the original draw occurs. */
export function nativeJob(s,u){
 issueOf(s,u);
 const z=Array(s.n).fill('0'),mode=(rank,v,edges=[])=>({instantRank:rank,velocity:v,edges});
 const guard=(to,dwell,report=null,reset=null)=>({a:z,b:'0',dwell,to,report,reset});
 const Id=Array.from({length:s.n},(_,i)=>Array.from({length:s.n},(_,j)=>i===j?'1':'0'));
 const modes={Entry:mode(4,z),Choice:mode(3,z,s.branches.map((b,i)=>guard('Hold'+i,'0',null,{rows:Id.map(()=>z),bias:fix(b.begin)}))),Done:mode(0,z)};
 for(const [i,b] of s.branches.entries()){
   modes['Hold'+i]=mode(2,fix(b.v.map(x=>evalLinear(x,u))),[guard('Ready'+i,show(evalLinear(b.d,u)),b.report)]);
   modes['Ready'+i]=mode(1,z);
 }
 const ops={[argumentOp]:{from:['Entry'],require:[],to:'Choice',reset:null,report:null}};
 s.corrections.forEach((c,i)=>{
   ops[correctionOp(i)]={from:s.branches.map((_,j)=>'Ready'+j),require:[],to:'Done',
      reset:{rows:c.rows.map(fix),bias:fix(c.bias)},report:'settled'};
 });
 const all=Object.keys(ops);
 const ports=Object.fromEntries([[argumentOp,s.port],...s.corrections.map((c,i)=>[correctionOp(i),c.port])]);
 return {format:FORMAT,native:{format:'timed-open-boundary/v1',race:{format:'interruptible-affine-race-v0',
    plant:{initial:[{mode:'Entry',x:fix(s.x)}],modes,operations:ops},
    target:{arm:[],dispatch:all,delays:[],operations:Object.fromEntries(all.map(op=>[op,[show(op===argumentOp?s.latency:s.after)]])),
       reportRoutes:Object.fromEntries([...Object.keys(s.menus),'settled'].map(k=>[k,['0']])),alarmReport:null,
       orders:[['guard','fire','commit','deliver']],clock:'none'},
    specification:{deadline:show(s.deadline),invariant:s.safe.map(h=>({a:fix(h.a),b:show(h.b)})),goal:{modes:['Done'],predicates:[]}}},
    addresses:ports,host:{provider:{clock:'none',start:[['wait']],reports:{settled:[['finish']]}},
      client:{clock:'none',start:[['dispatch',argumentOp]],reports:Object.fromEntries(Object.entries(s.menus)
         .map(([k,rs])=>[k,rs.map(i=>['dispatch',correctionOp(i)])]))}}},
    lower:{format:PROGRAM,role:'provider',initial:0,rows:[{act:['wait'],on:{[code('settled')]:1}},{act:['finish'],on:{}}]},
    chance:{initial:['1'],rows:[{mode:'Choice',atoms:s.branches.map((b,i)=>({to:'Hold'+i,delivery:null,p:show(b.p)}))}]},
    mission:{modes:['Done'],predicates:s.goal.map(h=>({a:fix(h.a),b:show(h.b)})),floor:show(s.floor)}};
}

export function programChoice(s,program){
 const a=program?.rows?.[program.initial];
 need(program?.format===PROGRAM&&program.role==='client'&&a&&same(a.act,['dispatch',argumentOp]),
    'emitted first native command is not the declared rational actuation');
 return label=>{
   const row=program.rows[a.on?.[code(label)]];
   need(row,'emitted image has no correction after the actual delivered report');
   const i=s.menus[label].find(i=>same(row.act,['dispatch',correctionOp(i)]));
   need(i!==undefined,'emitted correction lacks original report-specific authority');
   return i;
 };
}
// Native scalar comparator independent of symbolic polys and partition.
// For fixed argument, explicitly replay each original continuous path's
// exact endpoint, both sides of its reset, and its physical finish.
export function directFixedValue(s,u,choice){
 issueOf(s,u);
 if(!obey(s.safe,s.x))return null;
 let answer=zero;
 for(const b of s.branches){
    if(!positive(b.p))continue;
    const d=evalLinear(b.d,u),v=b.v.map(c=>evalLinear(c,u));
    if(!positive(d)||cmp(add(add(s.latency,d),s.after),s.deadline)>0||!obey(s.safe,b.begin))return null;
    const end=b.begin.map((x,i)=>add(x,mul(d,v[i])));
    if(!obey(s.safe,end))return null;
    const c=s.corrections[choice(b.report)],z=apply(c,end);
    if(!obey(s.safe,z))return null;
    if(obey(s.goal,z))answer=add(answer,b.p);
 }
 return answer;
}
export {digest};
