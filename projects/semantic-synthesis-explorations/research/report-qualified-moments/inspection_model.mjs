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
function compile(m,requiredRoot=null) {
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
  const allowed=vec===m&&t===H&&i===0&&requiredRoot?candidates.filter(c=>c[1][0]===requiredRoot):candidates;
  const best=allowed.reduce((x,y)=>x[0]>=y[0]?x:y), o=[...best,vals];mem.set(k,o);return o;
 };
 return choose(H,0,0,m);
}
export {H,scale,sources,all,direct,makeMoments,compile};
