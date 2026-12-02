const text=x=>console.log(JSON.stringify(x));
const exact=LOAD=>{


const roots=["bg","idle","strongA","strongB","weakA","weakB","serveA","serveB"];
const supply=Array.from({length:2},(_,h)=>({h,p:[0,0],q:[5,5],b:false,s:false}));
function direct(x,action){
 let I=[0,0],g=false,sv=false,out=[null],port=action.endsWith("A")?0:1;
 const isProbe=action.startsWith("strong")||action.startsWith("weak");
 if(isProbe)I[port]=action.startsWith("strong")?1.8:.8;
 if(action.startsWith("serve")){I[port]=2.5;sv=true;}
 if(action==="bg"){g=true;I[0]=LOAD;port=0;}
 const p=x.p.map((a,i)=>a/2+.06*I[i]),q=x.q.map((a,i)=>a-I[i]);
 if(q.some(z=>z<0))return null;
 if(isProbe||sv||g){
  const v=3.6-(port===x.h?.1:.25)*I[port]-Math.max(x.p[port],p[port]);
  if(v<(sv?3.15:3)-1e-10)return null;
  if(isProbe){
   const obs=3.6-(port===x.h?.1:.25)*I[port]-p[port];
   const T=action.startsWith("strong")?3.18:3.41;
   out=[...(obs-.11<T?["low"]:[]),...(obs+.11>=T?["high"]:[])];
  }
 }
 return out.map(o=>[o,{h:x.h,p,q,b:x.b||g,s:x.s||sv}]);
}
let calls=0;
function viable(B,n,forced=null){
 calls++;
 if(B.every(x=>x.b&&x.s))return {done:true};
 if(!n)return null;
 for(const a of forced?[forced]:roots){
  const map=new Map();let bad=false;
  for(const x of B){
   const z=direct(x,a);if(!z){bad=true;break;}
   for(const [o,y] of z){if(!map.has(o))map.set(o,[]);map.get(o).push(y);}
  }
  if(bad)continue;
  const branches=[...map].map(([o,S])=>[o,viable(S,n-1)]);
  if(branches.every(x=>x[1]))return {a,branches};
 }return null;
}
const good=viable(supply,3), late=viable(supply,3,"bg");
const allowed=roots.filter(a=>viable(supply,3,a));
if(!good||late)throw Error("counterexample invalid");
return {good,late,allowed,calls};

};
const certified=LOAD=>{


const actions=["bg","idle","strongA","strongB","weakA","weakB","serveA","serveB"];
const init=[0,1].map(h=>({h,p:[[0,0],[0,0]],q:[5,5],b:false,s:false}));
function intervalOracle(x,a,{ignoreEffects=false}={}){
 const probe=/^(strong|weak)/.test(a),service=a.startsWith("serve"),j=a.endsWith("A")?0:1;
 const I=[0,0];if(probe)I[j]=a.startsWith("strong")?1.8:.8;if(service)I[j]=2.5;if(a==="bg")I[0]=LOAD;
 // Input polarization is nonnegative. Carrying both end intervals bounds a
 // monotonic constant-current trajectory between its endpoints.
 const p=x.p.map(([l,h],i)=>[.49*l+.49*.118*I[i],.51*h+.51*.122*I[i]]);
 const q=x.q.map((v,i)=>v-I[i]);
 if(q.some(z=>z<-1e-12))return null;
 let obs=[null];
 if(probe||service||a==="bg"){
  const rs=j===x.h?[.099,.101]:[.249,.251];
  const min=3.598-rs[1]*I[j]-Math.max(x.p[j][1],p[j][1]);
  if(min<(service?3.15:3))return null;
  if(probe){
   const v=[3.598-rs[1]*I[j]-p[j][1]-.11,3.602-rs[0]*I[j]-p[j][0]+.11], limit=a.startsWith("strong")?3.18:3.41;
   obs=[...(v[0]<limit?["low"]:[]),...(v[1]>=limit?["high"]:[])];
  }
 }
 return obs.map(o=>[o,{h:x.h,p:ignoreEffects&&probe?x.p:p,q,b:x.b||a==="bg",s:x.s||service}]);
}
function synth(B,n,flags,first=undefined){
 if(B.every(x=>x.b&&x.s))return {done:true};
 if(!n)return null;
 for(const a of first?[first]:actions){
  const ms=new Map();let bad=false;
  for(const x of B){const y=intervalOracle(x,a,flags);if(y===null){bad=true;break;}
   for(const [o,z] of y){if(!ms.has(o))ms.set(o,[]);ms.get(o).push(z);}
  }
  if(bad)continue;
  const obs=Object.fromEntries([...ms].map(([o,ys])=>[o,synth(ys,n-1,flags)]));
  if(Object.values(obs).every(Boolean))return {a,obs};
 }return null;
}
const actual=synth(init,3,{}), forced=synth(init,3,{},"bg"),readOnly=synth(init,3,{ignoreEffects:true},"bg");
if(!actual||forced)throw Error("bad discriminator");
return {actual,forced,readOnly};

};

const spread=[
 [.49,.51],[3.598,3.602],[.118,.122]
];
const parameters=(h)=>spread[0].flatMap(alpha=>spread[1].flatMap(E=>spread[2].flatMap(R1=>(h?[.099,.101]:[.249,.251]).map(R0=>({alpha,E,R1,R0})))));
function runODE(tree,load,packs,noise){
 let state=[0,0], charge=[5,5], diag=Infinity, svc=Infinity, trace=[];
 while(!tree.done){
  const a=tree.a, j=a.endsWith("B")?1:0, I=[0,0], probe=/^(weak|strong)/.test(a), serve=a.startsWith("serve");
  if(a==="bg")I[0]=load;
  if(probe)I[j]=a.startsWith("strong")?1.8:.8;
  if(serve)I[j]=2.5;
  trace.push(a);
  let min=Infinity,V=0;
  for(let step=0;step<=64;step++){
   if(I[j]>0){V=packs[j].E-packs[j].R0*I[j]-state[j];min=Math.min(min,V);}
   if(step===64)break;
   for(let z=0;z<2;z++){
    const pi=packs[z], f=p=>-Math.log(pi.alpha)*(pi.R1*I[z]-p), h=1/64, p=state[z];
    const a=f(p), b=f(p+h*a/2), c=f(p+h*b/2), d=f(p+h*c);
    state[z]+=h*(a+2*b+2*c+d)/6;
    charge[z]-=h*I[z];
   }
  }
  if(serve)svc=Math.min(svc,min);else diag=Math.min(diag,min);
  if(charge.some(q=>q< -1e-9)||(serve?min<3.15:min<3))return {ok:false,trace,diag,svc};
  const o=probe?(V+noise>=(a.startsWith("strong")?3.18:3.41)?"high":"low"):null;
  tree=tree.obs[String(o)];if(!tree)return {ok:false,trace,diag,svc};
 }
 return {ok:true,trace,diag,svc};
}
let checks=0, points=[];
for(const load of [0,.9,1.9]){
 const a=exact(load), b=certified(load);
 const expected=load===0?["strongA","strongB"]:["strongB"];
 if(a.allowed.join()!==expected.join()||a.good.a!==b.actual.a)throw Error("mismatched direct trace");
 let minD=Infinity,minS=Infinity;
 for(const good of [0,1])for(const p0 of parameters(good===0))for(const p1 of parameters(good===1))for(const noise of [-.11,.11]){
  const x=runODE(b.actual,load,[p0,p1],noise); checks++;
  if(!x.ok)throw Error("numerical replay outside certificate");
  if(load===1.9&&x.trace[1] !==(good===0?"serveA":"bg"))throw Error("wrong ordering");
  minD=Math.min(minD,x.diag);minS=Math.min(minS,x.svc);
 }
 points.push([load,b.actual.a,Number(minD.toFixed(6)),Number(minS.toFixed(6))]);
}
const nominal=[{alpha:.5,E:3.6,R1:.12,R0:.1},{alpha:.5,E:3.6,R1:.12,R0:.25}];
const falseWitness=runODE(certified(0).readOnly,0,nominal,0);
if(falseWitness.ok||Math.abs(falseWitness.svc-3.146)>1e-8)throw Error("missing false witness");
text({ODECornerTraceChecks:checks,points,readOnlyFalseWitness:falseWitness});
