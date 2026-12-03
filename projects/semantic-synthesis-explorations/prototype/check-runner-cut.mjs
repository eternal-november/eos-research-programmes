import assert from "node:assert/strict";
import {runnerCut,lowerAtRunnerReturn,checkRunnerLower} from "./runner-cut.mjs";
import {zero,one,add,sub,mul,div,cmp,rational,show} from "./rational.mjs";
const half=rational(1n,2n), atoms=[{next:0},{next:1},{exit:"e0"},{exit:"e1"}], lots=[];
for (let i=0;i<4;i++)for(let j=i;j<4;j++)
 lots.push(i===j?[{...atoms[i],p:one}]:[{...atoms[i],p:half},{...atoms[j],p:half}]);
const menus=lots.flatMap((lot,i)=>lots.slice(i).map(l=>l===lot?[lot]:[lot,l]));
const score=k=>k==="e0"?rational(-2n,1n):rational(3n,1n);
const state=e=>"next" in e, edges=(rows,s)=>rows[s].flat().filter(state).map(e=>e.next);
function oracleProgress(rows,entry){
 const reach=new Set([entry]);for(const s of reach)for(const t of edges(rows,s))reach.add(t);
 let long=new Set([entry]);for(let i=0;i<reach.size;i++)long=new Set([...long].flatMap(s=>edges(rows,s)));
 let a=true;
 for(let mask=1;mask<4;mask++){
   const set=[0,1].filter(s=>mask&(1<<s));
   if(set.every(s=>reach.has(s)&&rows[s].some(l=>l.every(e=>state(e)&&set.includes(e.next)))))a=false;
 }
 return [!long.size,a,reach];
}
function oracleValue(rows,entry,reach){
 let best=null;
 for(const l0 of rows[0])for(const l1 of rows[1]){
   const l=[l0,l1], q=(s,t)=>l[s].reduce((p,e)=>e.next===t?add(p,e.p):p,zero);
   const r=s=>l[s].reduce((p,e)=>state(e)?p:add(p,mul(e.p,score(e.exit))),zero);
   let v;
   if(reach.size===1){
     v=div(r(entry),sub(one,q(entry,entry)));
   }else{
     const a=sub(one,q(0,0)), b=sub(one,q(1,1)), c=q(0,1), d=q(1,0), D=sub(mul(a,b),mul(c,d));
     v=entry===0?div(add(mul(r(0),b),mul(r(1),c)),D):div(add(mul(r(1),a),mul(r(0),d)),D);
   }
   if(best===null||cmp(v,best)<0n)best=v;
 }
 return show(best);
}
let cases=0,exact=0,almostOnly=0,miss=0;
for(const a of menus)for(const b of menus)for(const entry of [0,1]){
 const rows=[a,b], cut=runnerCut(rows,entry), [s,p,reach]=oracleProgress(rows,entry);
 assert.equal(cut.sureReturn,s);assert.equal(cut.almostSureReturn,p);
 const out=lowerAtRunnerReturn(rows,entry,score);
 if(p){
   assert.equal(out.status,"exact-lower-at-return");
   assert.equal(show(out.value),oracleValue(rows,entry,reach));
   assert.equal(show(checkRunnerLower(rows,entry,score,out.certificate)),show(out.value));
   const forged=out.certificate.map(row=>({...row,v:add(row.v,one)}));
   assert.equal(checkRunnerLower(rows,entry,score,forged),null);
   exact++;
   if(!s)almostOnly++;
 }else{
   assert.equal(out.status,"unresolved-runner-return");miss++;
 }
 cases++;
}
console.log({cases,exact,almostOnly,miss});
