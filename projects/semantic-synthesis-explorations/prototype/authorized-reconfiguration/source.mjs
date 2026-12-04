// Layouts change directed connections, not local component laws, state
// carriers, active controller grants, or the global draw and clock.
import {FORMAT as NETWORK,readSource,require,exact,own,meter,checked,digest} from '../guarded-causal-feedback/source.mjs';
import {elaborateSpecification} from '../specification.mjs';

import {rat} from '../interruptible-hybrid/source.mjs';
import {readResponseClauses} from '../temporal-obligations/clauses.mjs';

export const FORMAT='authorized-feedback-reconfiguration/v1';
export {require,exact,own,meter,checked,digest};
const dense=a=>Array.isArray(a)&&a.length===Object.keys(a).length;
const dict=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const nm=s=>typeof s==='string'&&/^[A-Za-z][A-Za-z0-9]{0,39}$/.test(s)&&!['constructor','prototype'].includes(s);
const names=o=>Object.keys(o);
const u=x=>Number.isSafeInteger(x)&&x>=0&&!Object.is(x,-0);
const point=w=>JSON.stringify(w.to);
const byWeight=x=>({local:x.local,registers:x.registers,g:x.g,weight:x.weight});
const problem=(b,s)=>require(b,s,'invalid-arrangement-source');
export function readJob(job){
 problem(exact(job,['kind','network','layouts','initial','native','target','specification'])&&job.kind===FORMAT,
   'invalid arrangement job');
 const {native,network,initial,target,specification:spec}=job;
 problem(exact(native,['horizon','actions'])&&u(native.horizon)&&native.horizon>0&&dict(native.actions),
   'supply a bounded positive physical-tick horizon and actual actions');
 require(native.horizon<=64,'numeric physical horizon exceeds this interpreter limit','arrangement-analysis-unresolved');
 problem(dict(job.layouts)&&names(job.layouts).length>0&&names(job.layouts).every(nm),'supply named arrangements');
 problem(dict(network)&&dense(network.wires)&&dict(network.commands)&&dense(network.report),
   'independently authored base network required');
 problem(dense(initial)&&initial.length>0&&initial.every(x=>exact(x,['local','registers','g','weight','layout','remaining'])&&
      own(job.layouts,x.layout)&&u(x.remaining)&&typeof x.weight==='string'),'supply each complete original initial atom');
 problem(dict(spec)&&exact(spec,['procedure','accept','score','floors',...(own(spec,'invariant')?['invariant']:[]),
     ...(own(spec,'temporal')?['temporal']:[])]),
   'expected one authored specification with supported constraints');
 problem(dense(spec.floors)&&spec.floors.length>0,'explicit population score floors are required');
 const proc=spec.procedure, actions=native.actions;
 problem(exact(proc,['op','terms'])&&proc.op==='seq'&&dense(proc.terms)&&proc.terms.length>0,
   'expected the finite authored sequence with command choices');
 const menus=proc.terms.map(t=>{
    const a=exact(t,['op','name'])&&t.op==='act'?[t.name]:exact(t,['op','names'])&&t.op==='choose'?t.names:null;
    problem(dense(a)&&a.length>0&&new Set(a).size===a.length&&a.every(i=>own(actions,i)),
      'invalid authored procedure command');
    return a;
 });
 for(const [a,k] of Object.entries(actions)){
   problem(nm(a)&&exact(k,['from','to','charge','ticks'])&&u(k.charge)&&dense(k.from)&&k.from.length>0&&
      new Set(k.from).size===k.from.length&&k.from.every(q=>own(job.layouts,q))&&dense(k.ticks)&&k.ticks.length>0&&
      k.ticks.every(op=>own(network.commands,op)),'invalid native motion/action '+a);
   problem(k.to===null?k.ticks.length===1:own(job.layouts,k.to)&&!k.from.includes(k.to),
     'ordinary action has one tick; reconfiguration must reach a different declared arrangement');
 }
 const [kind,rC,rP]=network.report,sort=network.components?.[rC]?.outputs?.[rP]?.sort,reportValues=network.sorts?.[sort];
 problem(kind==='port'&&dense(reportValues)&&reportValues.length>0&&reportValues.every(v=>typeof v==='string'),
   'unrecognized native physical report port');
 const atoms=initial.map(byWeight), layouts=new Map();
 for(const [id,L] of Object.entries(job.layouts)){
    problem(exact(L,['rewire'])&&dense(L.rewire),'layouts supply wire replacements only');
    const original=network.wires.map(point);
    const changed=new Map();
    for(const w of L.rewire){
      problem(exact(w,['from','to'])&&dense(w.to)&&original.includes(point(w))&&!changed.has(point(w)),
        'invalid or competing arrangement wire replacement at '+id);
      changed.set(point(w),w);
    }
    const world={...network,wires:network.wires.map(w=>changed.get(point(w))??w)};
    // The base helper needs an environment to type the open law. Its
    // synthetic one-phase authority is never part of the outer controller.
    // Initial cells here witness types only; they are NOT used for entry
    // when the actual controller changes layout.
    const ops=names(network.commands);
    const base={kind:NETWORK,world,initial:atoms,
      specification:{procedure:{op:'seq',terms:[{op:'act',name:ops[0]}]},
        accept:true,score:0,floors:spec.floors.map(()=> '0')},
      target:{ports:ops.map(op=>({kind:'command',op,address:'physical:'+op})),
        delivered:Object.fromEntries(ops.map(op=>[op,reportValues.map(raw=>({raw,report:null,delay:0}))]))}};
    layouts.set(id,{base,law:readSource(base)});
 }
 const law=layouts.values().next().value.law;
 const fields={...Object.fromEntries(Object.entries(law.cells).map(([k,s])=>[k,
   typeof law.sorts[s][0]==='boolean'?'bool':typeof law.sorts[s][0]==='string'?'text':'int'])),
   layout:'text',time:'int',remaining:'int'};
 const discipline=elaborateSpecification({world:{stateFields:fields},specification:spec});
 if(discipline.status!=='checked')
    require(false,discipline.reason??'specification references an undeclared state field',
        discipline.status==='unresolved'?'unresolved-arrangement-law':'invalid-arrangement-source');
 problem(exact(target,['ports','delivered'])&&dense(target.ports)&&exact(target.delivered,names(actions)),
   'original native target addresses and delivery laws required');
 const addresses={},routes=new Map();
 for(const p of target.ports){
    problem(exact(p,['kind','op','address'])&&p.kind==='command'&&own(actions,p.op)&&typeof p.address==='string'&&
       p.address.length>0&&!own(addresses,p.op)&&!Object.values(addresses).includes(p.address),'invalid/ambiguous native authority');
    addresses[p.op]=p.address;
 }
 problem(exact(addresses,names(actions)),'native authority missing for an action');
 for(const [a,rs] of Object.entries(target.delivered)){
    problem(dense(rs),'bad delivery branches');
    const t=new Map();
    for(const r of rs){
      problem(exact(r,['raw','report','after'])&&reportValues.includes(r.raw)&&!t.has(r.raw)&&
        (r.report===null||typeof r.report==='string')&&u(r.after)&&r.after<=Number.MAX_SAFE_INTEGER-native.horizon,
        'incomplete, ambiguous or invalid authored delivery');
      t.set(r.raw,r);
    }
    problem(t.size===reportValues.length,'delivery law incomplete');routes.set(a,t);
 }
 const start=initial.map((a,i)=>({...law.initial[i],
   x:{...law.initial[i].x,layout:a.layout,time:0,remaining:a.remaining}}));
 const {doctrine,cutGuard}=discipline.input;
 const temporal=own(spec,'temporal')?readTemporal(spec.temporal,{fields,layouts,actions,routes,network}):null;
 return {job,layouts,actions,addresses,routes,menus,scale:law.scale,start,doctrine,temporal,
    safe:cutGuard?.holds??(()=>true),cells:names(law.cells),horizon:native.horizon};
}

const selectorFields={
 charged:['action'],'physical-tick':['action','operation'],
 'physical-rewire-commit':['action','from','to'],deliver:['label']
};
function readTemporal(T,{fields,layouts,actions,routes,network}){
 problem(exact(T,['coordinates','clauses'])&&dense(T.coordinates)&&new Set(T.coordinates).size===T.coordinates.length,
   'expected the temporal clause list and an ordered clocked-coordinate projection');
 for(const k of T.coordinates){
   problem(typeof k==='string'&&Object.hasOwn(fields,k),'a temporal coordinate must be a declared clocked state field');
   problem(fields[k]==='int','temporal halfspaces require integer clocked coordinates');
 }
 const knownReports=new Set([...routes.values()].flatMap(rs=>[...rs.values()].flatMap(r=>r.report===null?[]:[r.report])));
 function selector(s){
   problem(dict(s)&&typeof s.kind==='string'&&own(selectorFields,s.kind),'unknown native arrangement event sort');
   for(const [k,v] of Object.entries(s))if(k!=='kind'){
     problem(selectorFields[s.kind].includes(k)&&typeof v==='string','unsupported native arrangement event selector');
     problem(k==='action'?own(actions,v):k==='operation'?own(network.commands,v):
       k==='label'?knownReports.has(v):layouts.has(v),'unbound arrangement event selector');
   }
   return s;
 }
 return {coordinates:T.coordinates,clauses:readResponseClauses(T.clauses,T.coordinates.length,selector,problem)};
}
const R=x=>rat(BigInt(x));
// The supplied digital values change at owned primitives. The only
// interpolated coordinate allowed here is the declared physical clock;
// this is a clocked assertion, not a bound on real motion between ticks.
export function clockedPiece(T,before,after,atom){
 const proj=x=>T.coordinates.map(k=>R(x[k]));
 return {from:R(before.time),t:R(after.time),x:proj(before),
   l:proj({...before,time:after.time}),r:proj(after),atom};
}
