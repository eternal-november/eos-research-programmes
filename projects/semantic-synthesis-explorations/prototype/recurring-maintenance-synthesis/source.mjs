// A recurrent source uses the same local laws as bounded maintenance.
// Recurrence, cyclicity, finite arithmetic witnesses, and the physical clock
// contract are separate: none changes a local plant trajectory.
import {add,cmp,div,floor,mul,parse,rat,show,sub,zero,Unsupported,Budget} from '../interruptible-hybrid/source.mjs';
import {localSource,meter} from '../bounded-maintenance-planning/product.mjs';
import {digest,exact,need,stable} from '../timed-open-capabilities/race.mjs';
export {digest,exact,need,stable,meter};
export const FORMAT='recurrent-maintenance/v1';
export const PROGRAM='addressed-timed-handler/v1';
export const same=(x,y)=>stable(x)===stable(y);
export const allow=(xs,a)=>xs.some(x=>same(x,a));
export const max=(x,y)=>cmp(x,y)<0?y:x;
export const onGrid=(x,d)=>div(x,d)[1]===1n;
export const mod=(x,d)=>sub(x,mul(d,rat(floor(div(x,d)))));
export const unsupported=reason=>{throw new Unsupported(reason);};
export function result(f,error='invalid-recurrent-source'){
 try{return f();}catch(e){return {status:e instanceof Unsupported||e instanceof Budget?'recurrent-unresolved':error,reason:e.message};}
}
const arr=(x,n)=>Array.isArray(x)&&Object.keys(x).length===x.length&&(n===undefined||x.length===n);
const unique=xs=>new Set(xs.map(stable)).size===xs.length;
const ops=['move','inspect','repair'];
function dur(x,strict=true){
 const v=parse(x);need(cmp(v,zero)>=(strict?1:0),'invalid physical duration');return v;
}
export function read(src){
 need(exact(src,['format','components','route','initial','target','mission','lattice'])&&
  src.format===FORMAT,'expected recurrent native source');
 const {route,target,mission,lattice}=src;
 need(exact(route,['stations','legs'])&&arr(route.stations)&&arr(route.legs,route.stations.length),
   'supply every cyclic leg, including wraparound');
 need(exact(target,['clock','orders','start','arrival','ports','timers','alarm'])&&
    arr(target.timers)&&arr(target.orders)&&target.orders.length&&target.orders.every(o=>
      arr(o,4)&&o.slice().sort().join()==='commit,deliver,fire,guard'),'invalid native simultaneous event orders');
 const timers=target.timers.map(a=>{
    need(arr(a,2)&&ops.includes(a[0]),'invalid armable native action');return ['arm',a[0],show(dur(a[1]))];
 });
 need(unique(timers)&&(timers.length||target.alarm===null),'duplicate timer or alarm without timer');
 const grants=new Map(), actions=[['wait'],['cancel'],...ops.map(op=>['dispatch',op]),...timers];
 function menu(xs){
   need(arr(xs)&&xs.length&&unique(xs)&&xs.every(x=>allow(actions,x)),'undeclared/duplicate action in addressed grant');return xs;
 }
 function report(r,label){
   need(exact(r,['owner','delays','grants'])&&['client','provider'].includes(r.owner),'invalid report route '+label);
   if(r.owner==='client')grants.set(label,menu(r.grants));
   else need(arr(r.grants,0),'non-operator route gives no operator authority');
   return {...r,grants:r.owner==='client'?['wait']:[]};
 }
 const start=menu(target.start);
 const components=Object.fromEntries(Object.entries(src.components).map(([id,c])=>[id,{
   ...c,reports:Object.fromEntries(Object.entries(c.reports).map(([l,r])=>[l,report(r,id+'.'+l)]))
 }]));
 const arrival=report(target.arrival,'arrival');
 const ids=Object.keys(components);
 need(ids.every(id=>route.stations.includes(id)),'fixed route must visit each service site');
 // Reuse exactly the bounded source's local typing and halfspace/reset parser.
 // The sentinel endpoint/deadline here are local-parser arguments only.
 const M=localSource({format:'bounded-maintenance/v1',components,
   route:{stations:route.stations,legs:route.legs.slice(0,-1)},
   initial:src.initial,target:{clock:'none',orders:target.orders.map(o=>o.filter(x=>x!=='fire')),
       start:['wait'],arrival,ports:target.ports},mission:{deadline:'1',goals:[]}});
 const delays=xs=>{
    need(arr(xs)&&xs.length,'need a nonempty timing support');return xs.map(x=>dur(x));
 };
 M.legs=route.legs.map(delays);
 M.orders=target.orders;
 for(const [l,r] of M.routes)r.grant=grants.get(l)??[];
 let alarm=null;
 if(target.alarm!==null){
    const a=report(target.alarm,'alarm');need(arr(a.delays)&&a.delays.length,'missing alarm delay support');
    M.routes.set('alarm',{owner:a.owner,delays:a.delays.map(x=>x===null?null:dur(x,false)),grant:grants.get('alarm')??[]});
    alarm='alarm';
 }
 need(exact(lattice,['time','components'])&&exact(lattice.components,ids),'declare numeric finite-domain obligations');
 const step=dur(lattice.time);
 let clock=null;
 if(target.clock!=='none'){
   if(target.clock==='exact')unsupported('absolute timestamps are not an admitted finite observable clock');
   need(exact(target.clock,['period','bucket']),'expected none or actual periodic bucket clock');
   const period=dur(target.clock.period),bucket=dur(target.clock.bucket);
   need(onGrid(period,bucket)&&onGrid(period,step),'clock period needs whole buckets and native quanta');
   clock={period,bucket};
 }
 const domains=M.components.map(c=>{
    const d=lattice.components[c.id];
    need(exact(d,['low','high','step'])&&arr(d.low,c.n)&&arr(d.high,c.n)&&arr(d.step,c.n),'bad local lattice box');
    const low=d.low.map(x=>parse(x)),high=d.high.map(x=>parse(x)),g=d.step.map(x=>dur(x));
    need(low.every((x,i)=>cmp(x,high[i])<=0),'empty local lattice box');
    return {low,high,g};
 });
 const quanta=M.legs.flat().concat(
   M.components.flatMap(c=>Object.values(c.service).flatMap(k=>k.latencies)),
   [...M.routes.values()].flatMap(d=>d.delays).filter(x=>x!==null),
   timers.map(a=>parse(a[2])));
 if(!quanta.every(t=>onGrid(t,step)))unsupported('declared duration has no exact native time lattice image');
 need(exact(mission,['service'])&&exact(mission.service,ids),'state live service duty for each component');
 const duties=M.components.map(c=>{
    const d=mission.service[c.id];
    need(exact(d,['maxGap','entryAge','require'])&&arr(d.require),'bad recurrent mission duty');
    const gap=d.maxGap===null?null:dur(d.maxGap),age=dur(d.entryAge,false);
    need(gap!==null?cmp(age,gap)<=0:cmp(age,zero)===0,'incompatible entry debt or qualitative age');
    if(gap!==null&&(!onGrid(gap,step)||!onGrid(age,step)))unsupported('deadline debt not on declared exact lattice');
    const require=d.require.map(h=>{
       need(exact(h,['a','b'])&&arr(h.a,c.n),'bad qualifying service halfspace');
       return {a:h.a.map(x=>parse(x)),b:parse(h.b)};
    });
    return {gap,age:gap===null?null:age,require};
 });
 const L=[...M.routes.values()].flatMap(r=>r.delays).filter(x=>x!==null).reduce(max,zero);
 const R=M.components.reduce((n,c)=>n+BigInt(Math.max(...Object.values(c.modes).map(m=>m.rank))),0n);
 const mailBound=(R+2n)*(floor(div(L,step))+2n);
 // An implementation sentinel strictly past every finite next candidate
 // from a cut in the exact domain. It never generates an action or a wake.
 let horizon=quanta.reduce(max,zero);
 for(const [i,c] of M.components.entries()) for(const m of Object.values(c.modes))
   for(const e of m.edges){
      const slope=e.a.reduce((a,x,j)=>add(a,mul(x,m.v[j])),zero);
      if(cmp(slope,zero)<=0)continue;
      const lo=e.a.reduce((a,x,j)=>add(a,mul(x,cmp(x,zero)<0?domains[i].high[j]:domains[i].low[j])),zero);
      horizon=max(horizon,div(sub(e.b,lo),slope));
   }
 return {...M,clock,step,domains,duties,mailBound,horizon:add(horizon,step),alarm,start,choices:actions};
}
export function view(M,label,t){
 return M.clock===null?label:label+'@'+floor(div(mod(t,M.clock.period),M.clock.bucket));
}
export const phase=(M,t)=>M.clock===null?zero:mod(t,M.clock.period);
export function checkCut(M,c,t,mailCount){
 if(!onGrid(t,M.step))unsupported('next native event is off the certified time lattice at '+show(t));
 if(BigInt(mailCount)>M.mailBound)throw Error('derived report-buffer bound violated');
 for(const [i,u] of c.entries()){
    const d=M.domains[i];
    if(!u.x.every((x,j)=>cmp(d.low[j],x)<=0&&cmp(x,d.high[j])<=0&&onGrid(sub(x,d.low[j]),d.g[j])))
      unsupported('native event state outside component cut lattice: '+M.components[i].id);
 }
}
