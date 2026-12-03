import {add,sub,mul,div,cmp,zero,one} from "./rational.mjs";

// Solve the augmented affine system with one column per selected vertex.
// A rank deficient system is unnecessary: any feasible combination can
// discard dependent positive weights while retaining the same point.
function simplex(vertices,columns,point){
 const n=columns.length;
 const rows=point.map((x,i)=>columns.map(j=>vertices[j][i]).concat([x]));
 rows.push(columns.map(()=>one).concat([one]));
 for(let k=0;k<n;k++){
   const pivot=rows.findIndex((row,i)=>i>=k&&row[k].n!==0n);
   if(pivot<0)return null;
   [rows[k],rows[pivot]]=[rows[pivot],rows[k]];
   const p=rows[k][k];
   rows[k]=rows[k].map(x=>div(x,p));
   for(let i=0;i<rows.length;i++){
     if(i===k||rows[i][k].n===0n)continue;
     const c=rows[i][k];
     rows[i]=rows[i].map((x,j)=>sub(x,mul(c,rows[k][j])));
   }
 }
 if(rows.slice(n).some(row=>row[n].n!==0n))return null;
 const weights=rows.slice(0,n).map(row=>row[n]);
 return weights.some(w=>w.n<0n)?null:weights;
}

// Both arguments are exact rational vectors from the law interpreters,
// not a response supplied by the synthesizer. Bound search, not truth.
function hullMembership(vertices,point,budget){
 if(!vertices.length)return {status:"outside-hull"};
 if(vertices.length>256||point.length>256||
    vertices.some(v=>v.length!==point.length))return {status:"outside-hull-profile"};
 const exact=vertices.findIndex(v=>v.every((x,i)=>cmp(x,point[i])===0n));
 if(exact>=0)return {status:"inside-hull",columns:[exact],weights:[one]};
 if(point.some((x,i)=>vertices.every(v=>cmp(v[i],x)<0n)||vertices.every(v=>cmp(v[i],x)>0n)))
   return {status:"outside-hull"};
 const limit=Math.min(vertices.length,point.length+1);
 for(let size=2;size<=limit;size++){
   const columns=Array.from({length:size},(_,i)=>i);
   for(;;){
     if(budget.remaining--<=0)return {status:"hull-budget-exhausted"};
     const weights=simplex(vertices,columns,point);
     if(weights)return {status:"inside-hull",columns,weights};
     let k=size-1;
     while(k>=0&&columns[k]===vertices.length-size+k)k--;
     if(k<0)break;
     columns[k]++;
     for(let j=k+1;j<size;j++)columns[j]=columns[j-1]+1;
   }
 }
 return {status:"outside-hull"};
}
export {hullMembership};
