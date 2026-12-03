import {elaborateWorldTables} from "./world-tables.mjs";
import {advance,sq,act,budget,compileController} from './core.mjs';
const spread=[
 [.49,.51],[3.598,3.602],[.118,.122]
];
const parameters=(h)=>spread[0].flatMap(alpha=>spread[1].flatMap(E=>spread[2].flatMap(R1=>(h?[.099,.101]:[.249,.251]).map(R0=>({alpha,E,R1,R0})))));
function runODE(program,load,packs,noise,decode=String, voltage={normal:3,service:3.15}){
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
  if(charge.some(q=>q< -1e-9)||(serve?min<voltage.service:min<voltage.normal))return {ok:false,trace,diag,svc};
  const o=probe?(V+noise>=(a.startsWith("strong")?3.18:3.41)?"high":"low"):null;
  const next=advance(program,pc,decode(o));if(next.status!=="running")return {ok:false,trace,diag,svc};pc=next.pc;
 }
 return {ok:trace.includes("bg")&&trace.some(a=>a.startsWith("serve")),trace,diag,svc};
}
const minimumVoltage="terminal-voltage-min";
const enclosureContract="thevenin-hold-enclosure/v1";
function batteryPresentation(LOAD,{checkLegacyFloor=true,renameCells={},evidenceMode="eager",onEvidenceRequest}={}){
 const revision="stationary-supply/v1/load:"+LOAD;
 const actions=["bg","idle","strongA","strongB","weakA","weakB","serveA","serveB"];
 function onePack(action,index){
  const probe=/^(strong|weak)/.test(action),
        serve=action.startsWith("serve"),bg=action==="bg",
        selected=action.endsWith("B")?1:0, active=selected===index;
  const effects=active&&(probe||serve||bg)?{[minimumVoltage]:{
   contract:enclosureContract,revision,before:[["health"],["p"],["q"]],after:[]
  }}:{};
  const current=active?(serve?2.5:bg?LOAD:probe?(action.startsWith("strong")?1.8:.8):0):0;
  const update=p=>[.49*p[0]+.49*.118*current,.51*p[1]+.51*.122*current];
  const resistance=h=>index===h?[.099,.101]:[.249,.251];
  const makeClaim=(health,p,q)=>{
   const rs=resistance(health), next=update(p);
   return {contract:enclosureContract,operation:action,measure:minimumVoltage,revision,
     at:[health,p,q],
     lo:3.598-rs[1]*current-Math.max(p[1],next[1]),
     hi:3.602-rs[0]*current-Math.max(p[0],next[0])};
  };
  const analyzer=evidenceMode==="query"&&Object.hasOwn(effects,minimumVoltage)?{
   analyze(request){
    onEvidenceRequest?.(request);
    if(request.measure!==minimumVoltage||request.operation!==action||request.contract!==enclosureContract||request.revision!==revision)return null;
    return makeClaim(...request.before);
   }}:{};
  return {read:["health","p","q"],write:["p","q"],effects,...analyzer,run(v){
   const p=update(v.p),q=v.q-current;
   if(q< -1e-12)return null;
   const patch={p,q};
   if(!active||(!probe&&!serve&&!bg))return [{patch,label:"null"}];
   const claim=checkLegacyFloor||evidenceMode==="eager"?makeClaim(v.health,v.p,v.q):null;
   if(checkLegacyFloor&&claim.lo<(serve?3.15:3))return null;
   const evidence=evidenceMode==="eager"?{edgeEvidence:{[minimumVoltage]:claim}}:{};
   if(!probe)return [{patch,label:"null",...evidence}];
   const rs=resistance(v.health);
   const vmin=3.598-rs[1]*current-p[1]-.11,vmax=3.602-rs[0]*current-p[0]+.11;
   const cut=action.startsWith("strong")?3.18:3.41;
   return [...(vmin<cut?[{patch,label:"low",...evidence}]:[]),...(vmax>=cut?[{patch,label:"high",...evidence}]:[])];
  }};
 }
 const worldProviders=new Map();
 const pack=Object.fromEntries([["A",0],["B",1]].map(([k,i])=>[k,Object.fromEntries(actions.map(a=>{
   const law=onePack(a,i),id="thevenin:"+k+":"+a;
   const providerRevision=revision+(checkLegacyFloor?"/legacy-floor":"/source-floor")+(evidenceMode==="query"?"/demand":"");
   worldProviders.set(id,{revision:providerRevision,semantics:"support",run:law.run,effects:law.effects,
    ...(law.analyze?{analyze:law.analyze}:{}),
    read:{health:"int",p:"closed-real-interval",q:"real"},write:{p:"closed-real-interval",q:"real"}});
   return [a,{provider:{id,revision:providerRevision},read:{health:"pack",p:"interval",q:"amount"},
    write:{p:"interval",q:"amount"}}];
 }))]));
 const duty=Object.fromEntries(actions.map(a=>[a,{read:{},write:{b:"flag",s:"flag"},
  cases:[{when:{},outcomes:[{patch:a==="bg"?{b:true}:a.startsWith("serve")?{s:true}:{},label:"null"}]}]}]));
 const modules={...pack,duty};
const cell=k=>renameCells[k]??k;
 const bind={A:{health:cell("h"),p:cell("pA"),q:cell("qA")},
  B:{health:cell("h"),p:cell("pB"),q:cell("qB")},duty:{b:"b",s:"s"}};
 const sync=Object.fromEntries(actions.map(a=>[a,{with:[["A",a],["B",a],["duty",a]],report:a.endsWith("B")?"B":"A",joint:"product"}]));
 const worldDescription={semantics:"support",sorts:{flag:[false,true],pack:[0,1],
  interval:{domain:"closed-real-interval"},amount:{domain:"real"}},
  cells:{[cell("h")]:"pack",[cell("pA")]:"interval",[cell("pB")]:"interval",
   [cell("qA")]:"amount",[cell("qB")]:"amount",b:"flag",s:"flag"},modules,bind,sync};
 const encode=({h,p,q,b,s})=>({[cell("h")]:h,[cell("pA")]:p[0],[cell("pB")]:p[1],
  [cell("qA")]:q[0],[cell("qB")]:q[1],b,s});
 return {worldDescription,worldProviders,source:budget(3,actions),target:{ports:actions.map(op=>({op,kind:"command",address:"power:"+op}))},
  initial:[0,1].map(h=>({g:0,w:1n,x:encode({h,p:[[0,0],[0,0]],q:[5,5],b:false,s:false})})),
  doctrine:{done:x=>x.b&&x.s,score:()=>0n,floors:[0n]},semantics:"support",interpretation:"outer"};
}
function batteryFixture(LOAD,options){
 const {worldDescription,worldProviders,...context}=batteryPresentation(LOAD,options);
 const checked=elaborateWorldTables(worldDescription,worldProviders);
 if(checked.status!=="checked")throw Error("battery presentation did not elaborate");
 return {...context,world:checked.world};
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


export {battery, batteryFixture, batteryPresentation, parameters, runODE, minimumVoltage};
