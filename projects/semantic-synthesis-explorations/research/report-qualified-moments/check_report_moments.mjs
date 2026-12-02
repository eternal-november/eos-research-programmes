// Exact finite test; run with Node.js. The source model is authored below.
const text=(x)=>console.log(JSON.stringify(x));
const H=5,D=8,scale=400n*3n**BigInt(D), cs=[30n,45n],ds=[2,3], cp=7n;
const sources=[[[0n,1n],[2n,3n]],[[1n,3n],[3n,1n]]];
const leaves=new Map();
function all(t,i) {
 if(i===2)return [["end"]];
 const key=t+":"+i;if(leaves.has(key))return leaves.get(key);
 let v=[];
 if(t>=2-i)for(const a of all(t-1,i+1))v.push(["fast",a]);
 if(t>=3-i)for(const a of all(t-2,i+1))v.push(["ref",a]);
 if(t>=3-i)for(const a of all(t-1,i))for(const b of all(t-1,i))v.push(["probe",a,b]);
 leaves.set(key,v);return v;
}
function direct(p,atoms) {
 function run(node,k,theta,pow,spent) {
  if(node[0]==="end")return ((scale * theta**BigInt(pow))/(3n**BigInt(pow)))-(scale*spent/100n);
  if(node[0]==="fast")return run(node[1],k+1,theta,pow+ds[k],spent);
  if(node[0]==="ref")return run(node[1],k+1,theta,pow,spent+cs[k]);
  return (theta*run(node[1],k,theta,pow,spent+cp)+(3n-theta)*run(node[2],k,theta,pow,spent+cp))/3n;
 }
 return atoms.reduce((a,[t,w])=>a+w*run(p,0,t,0,0n),0n)/4n;
}
function makeMoments(atoms) {
 return Array.from({length:D+1},(_,d)=>100n*3n**BigInt(D-d)*atoms.reduce((a,[t,w])=>a+w*t**BigInt(d),0n));
}
function compile(m) {
 const mem=new Map();
 const choose=(t,i,r,vec)=>{
  if(i===2)return [vec[r],["end"],{}];
  const k=[t,i,r,...vec].join(":");if(mem.has(k))return mem.get(k);
  const candidates=[];
  if(t>=2-i){const a=choose(t-1,i+1,r+ds[i],vec);candidates.push([a[0],["fast",a[1]]]);}
  if(t>=3-i){const a=choose(t-2,i+1,r,vec);candidates.push([a[0]-cs[i]*vec[0]/100n,["ref",a[1]]]);}
  if(t>=3-i){const yes=vec.slice(1),no=vec.slice(0,-1).map((x,i)=>x-vec[i+1]);
   const a=choose(t-1,i,r,yes),b=choose(t-1,i,r,no);
   candidates.push([a[0]+b[0]-cp*vec[0]/100n,["probe",a[1],b[1]]]);
  }
  const vals=Object.fromEntries(candidates.map(c=>[c[1][0],c[0].toString()]));
  const best=candidates.reduce((x,y)=>x[0]>=y[0]?x:y), o=[...best,vals];mem.set(k,o);return o;
 };
 return choose(H,0,0,m);
}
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
