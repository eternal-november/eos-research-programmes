// The solver consumes the existing per-occurrence temporal residual.
// Translation and coalescing are private and happen AFTER each ordered
// event; a response must never consume a trigger at that same occurrence.
import {add,cmp,mul,sub,zero} from '../interruptible-hybrid/source.mjs';
import {openResidual,progress} from '../temporal-obligations/residual.mjs';
import {physicalAtom,stable} from './source.mjs';

const owned=(s,q)=>({...s,temporal:q});
const strip=({temporal,...s})=>s;
export function recenter(q,dt){
 const classes=new Map();
 for(const p of q.pending){
    const since=sub(p.since,dt);
    classes.set(stable([p.index,since]),{...p,since,trigger:0,
       earliest:sub(p.earliest,dt),deadline:sub(p.deadline,dt)});
 }
 return {occurrence:0,pending:[...classes.values()].sort((a,b)=>a.index-b.index||cmp(a.since,b.since)),bad:null};
}
export function decorate({L,R,coordinates}){
 const piece=(s,e)=>{
    const x=coordinates.map(([i,j])=>s.c[i].x[j]);
    const l=coordinates.map(([i,j],k)=>add(x[k],mul(L.M.components[i].modes[s.c[i].q].v[j],e.dt)));
    const r=coordinates.map(([i,j])=>e.s.c[i].x[j]);
    return {from:zero,t:e.dt,x,l,r,atom:physicalAtom(L.M,e)};
 };
 const apply=(s,a)=>{
    const q=s.temporal,o=strip(s);
    return L.step(o,a).map(e=>{
       if(e.bad)return e;
       const v=progress(R,q,piece(o,e));
       if(v.bad)return {bad:v.bad.reason,event:e.event};
       return {...e,s:owned(e.s,recenter(v,e.dt))};
    });
 };
 return {...L,key:s=>stable([L.normalized(strip(s)),s.temporal]),step:apply,
    menu:s=>L.menu(strip(s)),initial:L.initial.map(z=>({...z,s:owned(z.s,openResidual())}))};
}
