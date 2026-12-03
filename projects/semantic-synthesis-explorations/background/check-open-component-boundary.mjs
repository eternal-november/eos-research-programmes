// Finite diagnostics for OC-SUB-1. Standard library only; no prototype imports.
import assert from "node:assert/strict";

const rows=[];
for(let a=0;a<=4;a++)for(let b=0;b<=4-a;b++)for(let c=0;c<=4-a-b;c++)
 rows.push([a,b,c,4-a-b-c]); // exact masses, denominator four
const project=r=>[r[0]+r[1],r[2]+r[3]];
let comparisons=0;
for(const C of rows)for(const D of rows){
 if(JSON.stringify(project(C))!==JSON.stringify(project(D)))continue;
 for(let p=0;p<=4;p++)for(let q=0;q<=4;q++){
   // Continuation returns success with numerator p or q over four.
   const direct=r=>r.reduce((sum,mass,y)=>sum+mass*(y<2?p:q),0);
   const grouped=r=>project(r)[0]*p+project(r)[1]*q;
   assert.equal(direct(C),grouped(C));
   assert.equal(direct(D),direct(C));
   comparisons++;
 }
}
const sets=n=>Array.from({length:(1<<n)-1},(_,i)=>
 Array.from({length:n},(_,j)=>j).filter(j=>(i+1)&(1<<j)));
const subset=(a,b)=>a.every(x=>b.includes(x));
let supportChecks=0;
for(const C of sets(4))for(const D of sets(4)){
 const p=xs=>[...new Set(xs.map(y=>Math.floor(y/2)))];
 if(!subset(p(D),p(C)))continue;
 for(const L0 of sets(2))for(const L1 of sets(2)){
   const close=xs=>[...new Set(xs.flatMap(y=>[L0,L1][Math.floor(y/2)]))];
   assert(subset(close(D),close(C)));
   supportChecks++;
 }
}
// Fair report marginals conceal a correlation with a persistent spectator.
const C=[[0,0],[1,1]],D=[[0,1],[1,0]];
assert.deepEqual(C.map(([,r])=>r).sort(),D.map(([,r])=>r).sort());
const wins=law=>law.filter(([h,r])=>h===r).length;
assert.equal(wins(C),2);assert.equal(wins(D),0);
assert.notDeepEqual(C,D);
// Separately nonempty choices need not share one exported binding.
const left=new Set([0]),right=new Set([1]);
assert(left.size&&right.size);
assert.equal([...left].filter(s=>right.has(s)).length,0);
// Recovery and alternate-support diagnostics used by the environmental account.
for(let x=-10;x<=10;x++){
 const f=x=>x+1,g=x=>x-1,h=x=>2*x;
 assert.equal(g(f(x)),x);
 assert.notEqual(g(h(f(x))),h(x));
}
const support=[new Set(["a","b"]),new Set(["c"])];
const live=new Set(["b","c"]);
assert(support.some(s=>[...s].every(x=>live.has(x))));
console.log(JSON.stringify({status:"passed",serialKernelChecks:comparisons,
 supportChecks,additional:"correlation, shared binding, interference, alternate support"}));
