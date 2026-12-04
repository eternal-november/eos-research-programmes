// A provisional typed source. No port declaration by itself supplies
// trajectories, an observation, a probability law, or a controller.
import {createHash} from 'node:crypto';
import {add,cmp,neg,one,parseRat,zero} from '../rational.mjs';
export const KIND='fixed-connected-continuous/v1';
export const FORMAT='checked-fixed-connected-continuous/v1';
export const CONST='$1';
export const dense=a=>Array.isArray(a)&&Object.keys(a).length===a.length;
export const obj=o=>o!==null&&typeof o==='object'&&!Array.isArray(o);
export const exact=(o,ks)=>obj(o)&&Object.keys(o).length===ks.length&&ks.every(k=>Object.hasOwn(o,k));
export const need=(x,msg)=>{if(!x)throw Error(msg);};
const ident=x=>typeof x==='string'&&/^[A-Za-z][A-Za-z0-9_-]{0,46}$/.test(x)&&!['constructor','prototype'].includes(x);
export const unique=xs=>new Set(xs).size===xs.length;
export const min=(a,b)=>cmp(a,b)<0n?a:b;
export const max=(a,b)=>cmp(a,b)>0n?a:b;
export function stable(x){
 if(typeof x==='bigint')return JSON.stringify(String(x));
 if(x===null||typeof x!=='object')return JSON.stringify(x);
 if(Array.isArray(x))return '['+x.map(stable).join(',')+']';
 return '{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+stable(x[k])).join(',')+'}';
}
export const digest=x=>createHash('sha256').update(stable(x)).digest('hex');
export const R=x=>{const r=parseRat(x);need(r,'expected canonical rational string');return r;};
export const unset=(status,reason,requires)=>{const e=Error(reason);e.status=status;e.requires=requires;throw e;};
export function result(f,err='invalid-connected-continuous'){
 try{return f();}catch(e){return {status:e.status??err,reason:e.message,...(e.requires?{requires:e.requires}:{})};}
}
export function setRow(m,k,v){const z=add(m.get(k)??zero,v);if(z.n)m.set(k,z);else m.delete(k);}
export function rowComparator(a,b){return a<b?-1:a>b?1:0;}
export function rowOf(h,locals){
 need(exact(h,['quantity','terms','equals'])&&ident(h.quantity)&&obj(h.terms),'invalid dimensional equality');
 const r=new Map();
 for(const [k,v] of Object.entries(h.terms)){
    const t=locals.get(k);need(t,'undeclared local coordinate '+k);
    if(typeof v==='string'){
       need(t.quantity===h.quantity,'cross-quantity coefficient requires explicit conversion');
       setRow(r,t.name,R(v));
    }else{
       need(exact(v,['from','to','factor'])&&v.from===t.quantity&&v.to===h.quantity,'ill-typed coefficient map');
       setRow(r,t.name,R(v.factor));
    }
 }
 setRow(r,CONST,neg(R(h.equals)));return r;
}
export function readComponents(descriptions){
 need(obj(descriptions)&&Object.keys(descriptions).length>0&&Object.keys(descriptions).length<=12,
   'invalid component collection');
 const names=new Map(),components=[],state=[],rates=[],held=[],disturbances=[],outputs=[],ports=new Map();
 for(const [id,c] of Object.entries(descriptions).sort(([a],[b])=>rowComparator(a,b))){
    need(ident(id)&&exact(c,['states','ports','private','outputs','held','disturbances','laws']),'invalid local law interface');
    const locals=new Map();
    function decl(k,quantity,role,name=id+'.'+k){
       need((role==='rate'?k.startsWith('dt:')&&ident(k.slice(3)):ident(k))&&ident(quantity)&&!locals.has(k)&&!names.has(name),
          'invalid or duplicate local '+role+' coordinate '+k);
       const x={name,quantity,role};locals.set(k,x);names.set(name,x);return x;
    }
    need(obj(c.states),'missing state carrier');
    for(const [k,q] of Object.entries(c.states).sort(([a],[b])=>rowComparator(a,b))){
       need(exact(q,['quantity','rate']),'declare state and time-derivative quantities');
       state.push(decl(k,q.quantity,'state').name);
       rates.push(decl('dt:'+k,q.rate,'rate',id+'.dt:'+k).name);
    }
    for(const role of ['ports','private','outputs','held','disturbances']){
       need(obj(c[role]),'expected local '+role+' declarations');
       for(const [k,q] of Object.entries(c[role]).sort(([a],[b])=>rowComparator(a,b))){
          const d=decl(k,q,role);
          if(role==='held')held.push(d.name);
          if(role==='disturbances')disturbances.push(d.name);
          if(role==='outputs')outputs.push(d.name);
          if(role==='ports')ports.set(d.name,d);
       }
    }
    if(c.laws===null)unset('connected-law-incomplete','missing supplied local law',{component:id});
    need(dense(c.laws)&&c.laws.length<=100&&locals.size<=52,'invalid authored affine law presentation');
    const rows=c.laws.map(r=>rowOf(r,locals)), hidden=[...locals.values()].filter(x=>x.role==='private').map(x=>x.name);
    components.push({id,rows,hidden,digest:digest(c),count:locals.size});
 }
 return {names,components,state,rates,held,disturbances,outputs,ports};
}
export function read(job){
 need(exact(job,['kind','world','analysis','specification','target','initial'])&&job.kind===KIND,'expected fixed connected continuous source');
 const {world:w,analysis:a,target:t,specification:s}=job;
 need(exact(w,['scope','components','connections','modes','lottery'])&&w.scope==='all-differential-states-on-declared-input-hull'&&
   obj(w.components)&&Object.keys(w.components).length>0&&Object.keys(w.components).length<=12&&
   dense(w.connections)&&w.connections.length<=36&&obj(w.modes)&&Object.keys(w.modes).length>0&&Object.keys(w.modes).length<=24,
  'declare fixed connections, modes, and the native execution scope');
 const {names,components,state,rates,held,disturbances,outputs,ports}=readComponents(w.components);
 need(state.length>0,'no differential state declared');
 if(state.length>6||disturbances.length>12||names.size>200)
   unset('connected-elaboration-unresolved','outside finite arithmetic and sampled affine analysis profile');
 const wires=[];
 for(const w of job.world.connections){
    need(exact(w,['kind','ports'])&&['identify','balance'].includes(w.kind)&&dense(w.ports)&&w.ports.length>=2,'invalid connection equation');
    const refs=w.kind==='identify'?w.ports:w.ports.map(p=>{
       need(exact(p,['at','sign'])&&[1,-1].includes(p.sign),'oriented balance needs explicit signs');return p.at;
    });
    need(unique(refs)&&refs.every(p=>ports.has(p))&&refs.every(p=>ports.get(p).quantity===ports.get(refs[0]).quantity),
       'connection must use distinct open ports of one quantity');
    if(w.kind==='identify')for(const p of refs.slice(1))wires.push(new Map([[refs[0],one],[p,neg(one)]]));
    else wires.push(new Map(w.ports.map(p=>[p.at,p.sign===1?one:neg(one)])));
 }
 const modes=Object.fromEntries(Object.entries(w.modes).map(([id,q])=>{
    need(ident(id)&&exact(q,['held','disturbances'])&&exact(q.held,held)&&dense(q.disturbances)&&q.disturbances.length>0&&
       q.disturbances.length<=64&&q.disturbances.every(v=>exact(v,disturbances)),'incomplete held input or joint disturbance hull');
    return [id,{held:new Map(held.map(k=>[k,R(q.held[k])])),vertices:q.disturbances.map(v=>disturbances.map(k=>R(v[k]))) }];
 }));
 need((exact(a,['grid'])||exact(a,['grid','precision']))&&obj(a.grid)&&
    exact(t,w.lottery===null?['ports','reports','holds']:['ports','reports','holds','delivered'])&&
    dense(t.reports)&&unique(t.reports)&&t.reports.length<=state.length&&t.reports.every(k=>state.includes(k)||outputs.includes(k))&&
    exact(t.holds,Object.keys(modes)),'invalid sampled target coordinate or timing declaration');
 need(dense(t.ports)&&t.ports.length&&t.ports.every(p=>exact(p,['kind','op','address'])&&p.kind==='command'&&ident(p.op)&&
     typeof p.address==='string'&&p.address.length>0)&&unique(t.ports.map(p=>p.op))&&unique(t.ports.map(p=>p.address)),
      'duplicate or invalid command authority');
 for(const [m,d] of Object.entries(t.holds)){
   need(dense(d)&&d.length===2&&R(d[0]).n>0n&&cmp(R(d[0]),R(d[1]))<=0n,'invalid native hold window '+m);
 }
 if(!dense(s?.flowSafety)||!dense(s.flowGoal))throw Error('declare actual trajectory and terminal assertions');
 const wanted=new Set(t.reports.filter(k=>outputs.includes(k)));
 const facets=xs=>xs.map(f=>{
    need(exact(f,['terms','bound'])&&obj(f.terms)&&Object.keys(f.terms).every(k=>state.includes(k)||outputs.includes(k)),
      'only named source state or declared pointwise outputs in a predicate');
    const terms=Object.entries(f.terms).map(([k,v])=>{if(outputs.includes(k))wanted.add(k);return [k,R(v)];});
    return {terms,bound:R(f.bound)};
 });
 const safe=facets(s.flowSafety),goal=facets(s.flowGoal);
 need(dense(job.initial)&&job.initial.length&&job.initial.length<=64,'expect joint native initial atoms');
 const initial=job.initial.map(z=>{
    need(exact(z,w.lottery===null?['box','g','w']:['box','x','g','w'])&&exact(z.box,state)&&
      Number.isSafeInteger(z.g)&&z.g>=0&&typeof z.w==='string'&&/^[1-9][0-9]*$/.test(z.w)&&z.w.length<=128,
      'invalid joint initial atom');
    const box=state.map(k=>{
       const pair=z.box[k];need(dense(pair)&&pair.length===2,'expected original coordinate interval');
       const x=pair.map(R);need(cmp(x[0],x[1])<=0n,'empty original coordinate interval');return x;
    });
    return {box,w:z.w,g:z.g,...(w.lottery===null?{}:{x:z.x})};
 });
 return {components,wires,all:[...names.keys()],state,rates,disturbances,held,outputs,ports,modes,
    wanted:[...wanted].sort(),target:t,lottery:w.lottery,analysis:a,specification:s,safe,goal,initial,source:digest(job)};
}
