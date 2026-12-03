import {rational,zero,one,add,mul,parseRat,sub,div,cmp,abs} from "./rational.mjs";

const integer=n=>rational(BigInt(n),1n);
const sum=xs=>xs.reduce(add,zero);
const max=(a,b)=>cmp(a,b)>0n?a:b;
const dot=(x,y)=>sum(x.map((v,i)=>mul(v,y[i])));
const norm1=v=>sum(v.map(abs));
const normInf=v=>v.map(abs).reduce(max,zero);
const sup=(vertices,normal)=>vertices.map(v=>dot(normal,v)).reduce(max);
const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
function vector(xs,n){
 if(!Array.isArray(xs)||xs.length!==n)return null;
 const v=Array.from(xs,parseRat);
 return v.includes(null)?null:v;
}
function hull(xs,n){
 if(!Array.isArray(xs)||!xs.length||xs.length>256)return null;
 const out=Array.from(xs,x=>vector(x,n));
 return out.includes(null)?null:out;
}

// Sum of terms through N and a geometric majorant for the scalar tail.
function exponentialBound(s,N){
 const ratio=div(s,integer(N+2));
 if(cmp(ratio,one)>=0n)return null;
 let t=one, total=one;
 for(let i=1;i<=N;i++){t=div(mul(t,s),integer(i));total=add(total,t);}
 const tail=div(div(mul(t,s),integer(N+1)),sub(one,ratio));
 return {scale:add(total,tail),tail};
}
function polynomial(coeff,t){
 let v=coeff.at(-1).slice();
 for(let k=coeff.length-2;k>=0;k--)v=v.map((x,i)=>add(mul(x,t),coeff[k][i]));
 return v;
}
function transposeStep(A,v,k){
 return v.map((_,i)=>div(sum(v.map((x,j)=>mul(A[j][i],x))),integer(k)));
}

// Laws: x' = A x + drift + d(t); independent, arbitrary measurable d(t)
// in the convex hull of disturbances. No timing or observation is inferred
// from this arithmetic object; the target must supply a hold window.
function prepareAffineFlow(declaration){
 if(!record(declaration)||!Array.isArray(declaration.matrix)||
    !declaration.matrix.length||declaration.matrix.length>12)return null;
 const n=declaration.matrix.length;
 const A=Array.from(declaration.matrix,row=>vector(row,n));
 const b=vector(declaration.drift,n),D=hull(declaration.disturbances,n);
 if(A.includes(null)||!b||!D)return null;
 const a=A.map(norm1).reduce(max,zero),rD=D.map(normInf).reduce(max,zero);
 return Object.freeze({
   dimension:n,
   supportWindow(input,normal,window,precision){
     const X=hull(input,n), L=vector(normal,n), time=vector(window,2);
     const {order,segments}=precision??{};
     if(!X||!L||!time||cmp(time[0],zero)<0n||cmp(time[0],time[1])>0n||
        !Number.isSafeInteger(order)||order<0||order>96||
        !Number.isSafeInteger(segments)||segments<1||segments>128)
       return {status:"invalid-affine-query"};
     const [start,end]=time;
     const rX=X.map(normInf).reduce(max,zero),len=norm1(L);
     const majorant=exponentialBound(mul(a,end),order);
     if(!majorant)return {status:"uncertified",requires:"a convergent rational tail bound at this order"};
     const coeff=[L];
     for(let k=1;k<=order;k++)coeff.push(transposeStep(A,coeff[k-1],k));
     const Γ=coeff.map((v,k)=>v.map(x=>div(x,integer(k+1))));
     // If the next vector vanishes the directional series stops exactly.
     const epsilon=transposeStep(A,coeff.at(-1),order+1).every(x=>x.n===0n)?
       zero:mul(len,majorant.tail);
     const lD=mul(mul(mul(len,rD),a),majorant.scale);
     const lMax=mul(mul(len,majorant.scale),sum([mul(a,rX),normInf(b),rD]));
     let t=zero, integral=zero, quadError=zero, lower=null,upper=null;
     let at=polynomial(coeff,t);
     function step(h){
       // Left point rule. Distinct uncertainty selectors may maximize
       // different directions. No independence between those optima.
       integral=add(integral,mul(h,sup(D,at)));
       quadError=add(quadError,div(mul(lD,mul(h,h)),integer(2)));
       t=add(t,h);at=polynomial(coeff,t);
     }
     function enclose(){
       const value=sum([sup(X,at),mul(t,dot(polynomial(Γ,t),b)),integral]);
       const error=add(quadError,mul(epsilon,add(rX,mul(t,add(normInf(b),rD)))));
       const lo=sub(value,error),hi=add(value,error);
       lower=lower===null?lo:max(lower,lo);
       upper=upper===null?hi:max(upper,hi);
     }
     if(start.n!==0n){
       const h=div(start,integer(segments));
       for(let i=0;i<segments;i++)step(h);
     }
     enclose();
     const h=div(sub(end,start),integer(segments));
     if(h.n!==0n){
       for(let i=0;i<segments;i++){step(h);enclose();}
       upper=add(upper,div(mul(lMax,h),integer(2)));
     }
     return {status:"bounded",lower,upper};
   }
 });
}
export {prepareAffineFlow};
