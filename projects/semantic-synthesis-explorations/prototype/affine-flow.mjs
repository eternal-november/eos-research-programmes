import {rational,zero,one,add,mul,parseRat,sub,div,cmp,abs} from "./rational.mjs";

const integer=n=>rational(BigInt(n),1n);
const half=rational(1n,2n);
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

// Upper envelope of v·(c+t*a). Sort by increasing slope, keeping the
// largest intercept per slope. Every new line removes predecessors whose
// intervals become empty; all comparisons are rational.
function supportEnvelope(vertices,c,a){
  const lines=vertices.map(v=>({base:dot(v,c),slope:dot(v,a)}))
    .sort((l,r)=>Number(cmp(l.slope,r.slope)||cmp(r.base,l.base)));
  const envelope=[];
  for(let i=0;i<lines.length;i++){
    const l=lines[i];
    if(i&&cmp(l.slope,lines[i-1].slope)===0n)continue;
    let from=null;
    while(envelope.length){
      const r=envelope.at(-1);
      from=div(sub(r.base,l.base),sub(l.slope,r.slope));
      if(r.from===null||cmp(from,r.from)>0n)break;
      envelope.pop();
    }
    envelope.push({...l,from});
  }
  return envelope;
}
const lineAt=(l,t)=>add(l.base,mul(l.slope,t));

// Once (A^T)^2 c=0, the exact directional exponential is c+t*a.
// For the declared independent, arbitrary measurable disturbance,
// maximizing among the finite vertices gives an admissible selector.
function exactWindow(X,D,b,c,a,start,end){
  const entry=supportEnvelope(X,c,a),noise=supportEnvelope(D,c,a);
  const points=[zero,start,end,...[...entry,...noise].flatMap(l=>
    l.from!==null&&cmp(l.from,zero)>0n&&cmp(l.from,end)<0n?[l.from]:[])];
  points.sort((l,r)=>Number(cmp(l,r)));
  const knots=points.filter((t,i)=>!i||cmp(t,points[i-1])!==0n);
  const b0=dot(c,b),b1=dot(a,b);
  let i=0,j=0,area=zero,best=null;
  const record=value=>{best=best===null?value:max(best,value);};
  for(let k=0;k<knots.length;k++){
    const t=knots[k];
    while(i+1<entry.length&&cmp(entry[i+1].from,t)<=0n)i++;
    while(j+1<noise.length&&cmp(noise[j+1].from,t)<=0n)j++;
    const E=entry[i],F=noise[j],inWindow=cmp(t,start)>=0n;
    const h=sum([lineAt(E,t),mul(t,b0),mul(half,mul(mul(t,t),b1)),area]);
    if(inWindow)record(h);
    if(k+1===knots.length)break;
    const dt=sub(knots[k+1],t),d0=lineAt(F,t);
    const slope=sum([E.slope,b0,mul(t,b1),d0]),curvature=add(b1,F.slope);
    if(inWindow&&cmp(curvature,zero)<0n&&cmp(slope,zero)>0n){
      const peak=div(sub(zero,slope),curvature);
      if(cmp(peak,dt)<0n)
        record(sum([h,mul(slope,peak),mul(half,mul(mul(peak,peak),curvature))]));
    }
    area=add(area,add(mul(dt,d0),mul(half,mul(mul(dt,dt),F.slope))));
  }
  return {status:"bounded",lower:best,upper:best};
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
        (precision!==undefined&&(!Number.isSafeInteger(order)||order<0||order>96||
          !Number.isSafeInteger(segments)||segments<1||segments>128)))
       return {status:"invalid-affine-query"};
     const [start,end]=time;
     const slope=transposeStep(A,L,1);
     const degree=slope.every(q=>q.n===0n)?0:1;
     // An explicit order still caps the directional polynomial. Without
     // tuning the request has to earn exactness from this very law.
     if((precision===undefined||degree<=order)&&transposeStep(A,slope,2).every(q=>q.n===0n))
       return exactWindow(X,D,b,L,slope,start,end);
     if(precision===undefined)
       return {status:"uncertified",requires:"an exact held direction or explicit affine analysis precision"};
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
