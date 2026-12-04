// Existing native laws interpreted at the report-origin boundary.
// These catalogs cover declared possible productions, not reachability.
import {Budget,Unsupported,stable,digest,parse,show} from '../interruptible-hybrid/source.mjs';
import {readBoundary} from '../timed-open-capabilities/race.mjs';
import {FORMAT as TIMED} from '../temporal-obligations/native-tape.mjs';
import {FORMAT as CYCLE} from '../temporal-recurrent-maintenance/source.mjs';
import {SOURCE as RATE,read as readRate} from '../stochastic-recurring-maintenance/law.mjs';
export {stable,digest,TIMED,CYCLE};
export const own=(x,k)=>Object.hasOwn(x,k);
export const obj=x=>x!==null&&typeof x==='object'&&!Array.isArray(x);
export const exact=(x,ks)=>obj(x)&&Object.keys(x).length===ks.length&&ks.every(k=>own(x,k));
export const need=(ok,msg)=>{if(!ok)throw TypeError(msg);};
export const fail=(status,msg,path)=>{throw Object.assign(Error(msg),{status,path});};
export function result(f,err='invalid-temporal-report-source'){
 try{return f();}catch(e){return {status:e.status??(e instanceof Unsupported||e instanceof Budget?
   'temporal-report-interpretation-unresolved':err),reason:e.message,...e.path?{at:e.path}:{}};}
}
const items=x=>Object.entries(x??{});
const slot=(path,meta,label)=>({path:stable(path),meta,label});
const put=(xs,path,meta,label)=>{if(label!==null)xs.push(slot(path,meta,label));};
const routes=rs=>new Map(rs);
function has(x,name,path){
 if(!obj(x)||!own(x,name))fail('missing-authoritative-report-law','missing supplied native report premise',path.concat(name));
 return x[name];
}
function preflight(job,mode){
 if(mode===TIMED){
   const s=job.native?.race,t=s?.target;
   has(t,'reportRoutes',['native','race','target']);
   has(t,'alarmReport',['native','race','target']);
   for(const [op,d] of items(s?.plant?.operations))has(d,'report',['native','race','plant','operations',op]);
   for(const [q,d] of items(s?.plant?.modes))for(const [i,e] of (d.edges??[]).entries())
     has(e,'report',['native','race','plant','modes',q,'edges',i]);
 }else{
   const n=job.native;
   has(n?.target,'arrival',['native','target']);has(n?.target,'alarm',['native','target']);
   for(const [site,c] of items(n?.components)){
     has(c,'reports',['native','components',site]);
     for(const [op,b] of items(c.service))for(const [m,v] of items(b.cases))
        has(v,'report',['native','components',site,'service',op,'cases',m]);
     for(const [m,d] of items(c.modes))for(const [i,e] of (d.edges??[]).entries())
        has(e,'report',['native','components',site,'modes',m,'edges',i]);
   }
 }
}
export function context(job){
 const mode=job?.format;
 if(mode!==CYCLE&&(mode!==TIMED||job.profile!=='addressed'))
    fail('unsupported-temporal-report-profile','no qualified report provenance for this native profile');
 preflight(job,mode);
 if(mode===TIMED){
    const C=readBoundary(job.native);return {mode,typed:C,clauses:job.clauses,raw:job};
 }
 need(obj(job.native?.mission)&&obj(job.native.mission.temporal),'expected one authored temporal recurrent specification');
 const {temporal,...mission}=job.native.mission;
 const base={...job,format:RATE,native:{...job.native,mission}};
 return {mode,typed:readRate(base).M,clauses:temporal.clauses,raw:job};
}
export function derivedAtlas(C){
 const ps=[];
 if(C.mode===TIMED){
    const {j,owners}=C.typed;
    for(const [op,o] of items(j.operations))put(ps,['op',op],{kind:'commit',op},o.report);
    for(const [mode,m] of items(j.modes))for(const [i,e] of m.edges.entries())
       put(ps,['guard',mode,i],{kind:'guard',from:mode,to:e.to},e.report);
    for(const a of j.actions)if(a[0]==='arm')
       put(ps,['fire',a[1],a[2]],{kind:'fire',op:a[1]},j.alarmReport);
    return {ps,rs:routes(items(j.routes).map(([l,d])=>[l,{recipient:owners.get(l),deliverable:d.some(t=>t!==null)}]))};
 }
 const M=C.typed;
 put(ps,['move'],{kind:'commit',op:'move'},'arrival');
 for(const a of M.choices)if(a[0]==='arm')put(ps,['fire',a[1],a[2]],{kind:'fire',op:a[1]},M.alarm);
 for(const c of M.components){
    for(const [op,s] of items(c.service))for(const [from,m] of items(s.cases))
       put(ps,['service',c.id,op,from],{kind:'commit',site:c.id,op,from,to:m.to},m.report);
    for(const [from,m] of items(c.modes))for(const [i,e] of m.edges.entries())
       put(ps,['local-guard',c.id,from,i],{kind:'guard',site:c.id,from,to:e.to},e.report);
 }
 return {ps,rs:routes([...M.routes].map(([l,r])=>[l,{recipient:r.owner,deliverable:r.delays.some(t=>t!==null)}]))};
}
// Independent authored declaration scan. It does not invoke the
// elaborator's projection or group its normalized producer rows.
export function originalAtlas(C){
 const p=[],r=new Map(),add=(label,path,kind, fields)=>{if(label!==null)p.push({label,path:stable(path),meta:{kind,...fields}});};
 if(C.mode===TIMED){
    const W=C.raw.native,{plant,target}=W.race;
    for(const [role,side] of Object.entries(W.host))for(const l of Object.keys(side.reports))
       r.set(l,{recipient:role,deliverable:target.reportRoutes[l].some(x=>x!==null)});
    for(const op of Object.keys(plant.operations))
       add(plant.operations[op].report,['op',op],'commit',{op});
    for(const [from,m] of Object.entries(plant.modes))m.edges.forEach((e,i)=>
       add(e.report,['guard',from,i],'guard',{from,to:e.to}));
    for(const op of target.arm)for(const delay of target.delays)
       add(target.alarmReport,['fire',op,show(parse(delay))],'fire',{op});
 }else{
    const n=C.raw.native,{target}=n;
    const route=(l,s)=>r.set(l,{recipient:s.owner,deliverable:s.delays.some(d=>d!==null)});
    route('arrival',target.arrival);add('arrival',['move'],'commit',{op:'move'});
    if(target.alarm!==null)route('alarm',target.alarm);
    for(const [op,delay] of target.timers)
       add(target.alarm===null?null:'alarm',['fire',op,show(parse(delay))],'fire',{op});
    for(const [site,c] of Object.entries(n.components)){
       for(const [l,d] of Object.entries(c.reports))route(site+'.'+l,d);
       const label=x=>x===null?null:site+'.'+x;
       for(const [from,m] of Object.entries(c.modes))m.edges.forEach((e,i)=>
          add(label(e.report),['local-guard',site,from,i],'guard',{site,from,to:e.to}));
       for(const op of ['inspect','repair'])for(const [from,k] of Object.entries(c.service[op].cases))
          add(label(k.report),['service',site,op,from],'commit',{op,site,from,to:k.to});
    }
 }
 return {ps:p,rs:r};
}
