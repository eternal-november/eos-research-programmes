import {advance,sq,act,budget,compileController} from './core.mjs';
const spread=[
 [.49,.51],[3.598,3.602],[.118,.122]
];
const parameters=(h)=>spread[0].flatMap(alpha=>spread[1].flatMap(E=>spread[2].flatMap(R1=>(h?[.099,.101]:[.249,.251]).map(R0=>({alpha,E,R1,R0})))));
function runODE(program,load,packs,noise,decode=String){
 let state=[0,0], charge=[5,5], diag=Infinity, svc=Infinity, trace=[];
 let pc=program.start;
 while(!program.rows[pc].done){
  const port=program.rows[pc].port;
  if(!port.startsWith("power:"))throw Error("invalid power target");
  const a=port.slice(6), j=a.endsWith("B")?1:0, I=[0,0], probe=/^(weak|strong)/.test(a), serve=a.startsWith("serve");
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
  const next=advance(program,pc,decode(o));if(next.status!=="running")return {ok:false,trace,diag,svc};pc=next.pc;
 }
 return {ok:trace.includes("bg")&&trace.some(a=>a.startsWith("serve")),trace,diag,svc};
}
function batteryFixture(LOAD){
const actions=["bg","idle","strongA","strongB","weakA","weakB","serveA","serveB"];
const init=[0,1].map(h=>({h,p:[[0,0],[0,0]],q:[5,5],b:false,s:false}));
function intervalOracle(x,a,{ignoreEffects=false}={}){
 const probe=/^(strong|weak)/.test(a),service=a.startsWith("serve"),j=a.endsWith("B")?1:0;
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

 const world={ops:Object.fromEntries(actions.map(a=>[a,z=>{
  const rows=intervalOracle(z.x,a);
  return rows?.map(([o,x])=>[String(o),{...z,x}]);
 }]))};
 const doc={done:x=>x.b&&x.s,score:()=>0n,floors:[0n]};
 const initZ=init.map(x=>({g:0,x,w:1n}));
 const source=budget(3,actions);
 const target={ports:actions.map(op=>({op,kind:"command",address:"power:"+op}))};

 const sourceInput={world,source,initial:initZ,doctrine:doc,target,semantics:"support",interpretation:"outer"};
 return sourceInput;
}
function battery(LOAD) {
 const sourceInput=batteryFixture(LOAD);
 const actions=sourceInput.target.ports.map(x=>x.op), source=sourceInput.source;
 const make=source=>compileController({...sourceInput,source});
 const artifact=make(source), p=artifact.plan;
 const forced=source=>make(source).plan;
 if(!p||forced(sq(act("bg"),budget(2,actions)))||!forced(sq(act("strongB"),budget(2,actions))))throw Error("battery");
 const program=artifact.program;
 let replay=0;
 for(const h of [0,1])for(const a of parameters(h===0))for(const b of parameters(h===1))for(const noise of [-.11,.11]){
  if(!runODE(program,LOAD,[a,b],noise).ok)throw Error("ODE");
  replay++;
 }
 return [LOAD,p.tree.a,replay];
}


export {battery, batteryFixture, parameters, runODE};
