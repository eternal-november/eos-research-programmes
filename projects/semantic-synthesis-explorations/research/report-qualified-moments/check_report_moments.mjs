// Exact finite test; run with Node.js. The source model is authored below.
const text=(x)=>console.log(JSON.stringify(x));
import {H,scale,sources,all,direct,makeMoments,compile} from './inspection_model.mjs';
const pp=all(H,0);const cfg=sources.map(atoms=>{
 const m=makeMoments(atoms);const c=compile(m);const dv=pp.map(p=>[direct(p,atoms),p]).reduce((a,b)=>a[0]>=b[0]?a:b);
 if(c[0]!==dv[0]||c[0]!==direct(c[1],atoms))throw Error("failed agreement");
 return {optimal:Number(c[0])/Number(scale),byRoot:c[2],policy:c[1],numerator:c[0].toString(),moments:m.map(String)};
});
text({policies:pp.length,scale:String(scale),cfg,cross:cfg.map(c=>sources.map(atoms=>Number(direct(c.policy,atoms))/Number(scale)))});

const A=sources[0],C=sources[1],L=[[0n,4n]],R=[[2n,4n]];
const mean=(atoms)=>atoms.reduce((a,[t,w])=>a+t*w,0n); 
if(mean(A)!==6n||mean(C)!==6n||mean(L)===6n||mean(R)===6n)throw Error("report filter");
const bestSafe=pp.map(policy=>[policy,direct(policy,A),direct(policy,C)]).reduce((q,x)=>(q[1]<q[2]?q[1]:q[2])>=(x[1]<x[2]?x[1]:x[2])?q:x);
if(bestSafe[1]!==656100n||bestSafe[2]!==656100n)throw Error("convexified robust endpoint");
if(4n*803142n<=scale || 100n*803142n<=28n*scale||100n*656100n>=28n*scale)throw Error("threshold");
text({reportMatchesActual:[L,R,C].map(mean).map(String),convexifiedEndpointPolicy:bestSafe[0],endpointValues:bestSafe.slice(1).map(String)});

const descriptors=[L,R,C];
// The test provider evaluates lawful reports on original descriptors, then
// projects only compatible descriptors to their moment certificates.
const provider=(report)=>descriptors.filter(d=>mean(d)===report).map(makeMoments);
const cert=provider(6n);
if(cert.length!==1)throw Error("unauthenticated model selection");
const [v,tree]=compile(cert[0]);
if(v!==803142n||direct(tree,C)!==v||direct(tree,A)!==317142n||
   v*100n<=28n*scale||pp.length!==1655||
   (compile(makeMoments(A))[0]!==656100n))
 throw Error("source-level report replay");
text({emittedAfterReport:tree,exact:[v.toString(),scale.toString()]});
