const result = (() => {
function find(A,used=new Set(),i=0){if(i===A.length)return [];for(const r of A[i])if(!used.has(r)){const q=find(A,new Set([...used,r]),i+1);if(q)return [r,...q]}return null}
function cover(old,now,j){const C=new Set([j]);const R=new Set();for(let n=-1;C.size!==n;){n=C.size;for(const d of C)for(const r of [...old[d],...now[d]])R.add(r);for(let d=0;d<now.length;d++)if([...old[d],...now[d]].some(r=>R.has(r)))C.add(d)}return C}
let total=0,strict=0;
for(let tasks of [2,3])for(let m=0;m<(1<<(tasks*3));m++){
 const a=Array.from({length:tasks},(_,i)=>[0,1,2].filter(k=>m&(1<<(i*3+k))));
 for(const locked of [new Set(),new Set([0]),new Set([1]),new Set([2])]){
  const old=find(a,locked);if(!old)continue;
  for(let j=0;j<tasks;j++)for(let k=0;k<8;k++){
   const b=a.map((v,i)=>i===j?[0,1,2].filter(r=>k&(1<<r)):v);
   const C=cover(a,b,j),idx=[...C].sort(),kept=new Set([...locked,...old.filter((r,i)=>!C.has(i))]);
   if(!!find(b,locked)!==!!find(idx.map(i=>b[i]),kept))throw Error("repair differs");
   if(C.size<tasks)strict++;
   total++;
  }
 }
}
const scope=cover([['a','b'],['c']],[['a','b'],['a']],1);
if(scope.size!==2)throw Error("rebind aliases");
return {total,strict};
})();
if (result.total !== 8008 || result.strict !== 762) throw Error(JSON.stringify(result));
console.log(JSON.stringify(result));
