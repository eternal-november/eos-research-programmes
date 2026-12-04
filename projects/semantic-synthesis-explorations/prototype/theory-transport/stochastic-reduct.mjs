import {elaborateStochasticAuthority} from '../stochastic-authority.mjs';
import {zero,add,show,rational} from '../rational.mjs';
const insist=(v,s)=>{if(!v)throw Error(s);};
const key=x=>JSON.stringify(x,Object.keys(x).sort());
const pick=(x,keys)=>Object.fromEntries(keys.map(k=>[k,x[k]]));
const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
function states(plant){
 let result=[{}];for(const [k,s] of Object.entries(plant.cells).sort(([a],[b])=>a.localeCompare(b))){
   const values=plant.sorts[s];insist(Array.isArray(values),'finite retained law signature required');
   insist(result.length*values.length<=1024,'finite law comparison budget');
   result=result.flatMap(x=>values.map(v=>({...x,[k]:v})));
 }return result;
}
function ready(job){const m=elaborateStochasticAuthority(job);insist(m.status==='checked','unsupported native stochastic presentation: '+m.status);insist(!m.runner,'runner internal semantics needs a different comparison constructor');return m;}
function columns(job,kept){const p=job.worldDescription.plant;
 insist(Array.isArray(kept)&&kept.length>0&&new Set(kept).size===kept.length&&kept.every(k=>Object.hasOwn(p.cells,k)),'invalid finite retained coordinates');return p;}
function fields(expr,out=new Set()){if(Array.isArray(expr)){if(expr[0]==='field')out.add(expr[1]);else expr.forEach(x=>fields(x,out));}return out;}
function requireAssertionScope(job,kept){for(const k of ['accept','score','invariant'])if(Object.hasOwn(job.specification,k))insist([...fields(job.specification[k])].every(f=>kept.includes(f)),'assertion needs forgotten field in '+k);}
function distribution(rows,kept){
 const m=new Map();for(const {label,x,p} of rows){const id=JSON.stringify([label,pick(x,kept)]);m.set(id,add(m.get(id)??zero,p));}
 return [...m].filter(([,p])=>p.n>0n).sort(([a],[b])=>a.localeCompare(b)).map(([id,p])=>[id,show(p)]);
}
function initial(job,kept){const m=new Map();for(const z of job.initial){insist(typeof z.w==='bigint'&&z.w>0n,'positive exact initial weights required');const x=pick(z.x,kept),k=JSON.stringify([x,z.g]);const old=m.get(k);m.set(k,{x,g:z.g,w:(old?.w??0n)+z.w});}return [...m.values()].sort((a,b)=>JSON.stringify([a.x,a.g]).localeCompare(JSON.stringify([b.x,b.g])));}
function initialKey(job,kept){return JSON.stringify(initial(job,kept),(_,x)=>typeof x==='bigint'?String(x):x);}
function deriveStochasticReduct(source,kept){
 const plant=columns(source,kept);requireAssertionScope(source,kept);const native=ready(source);
 const hidden=Object.keys(plant.cells).filter(k=>!kept.includes(k));
 const vals=states(plant),groups=new Map();for(const x of vals){const k=key(pick(x,hidden));if(!groups.has(k))groups.set(k,[]);groups.get(k).push(x);}
 const target=structuredClone(source),newCells=Object.fromEntries(kept.map(k=>[k,plant.cells[k]])),M={},menus={};let serial=0;
 for(const cmd of Object.keys(source.worldDescription.menus)){
   menus[cmd]=[];
   for(const fiber of groups.values())for(const primitive of source.worldDescription.menus[cmd]){
     const entries=fiber.map(x=>({x,lottery:native.lotteries(cmd,x).find(l=>l.name===primitive)}));
     if(!entries.some(e=>e.lottery))continue;
     let scale=1n;for(const {lottery} of entries)for(const row of lottery?.rows??[])scale=lcm(scale,row.p.d);
     const op='law'+serial++;menus[cmd].push(op);
     M[op]={read:newCells,write:newCells,scale:String(scale),cases:entries.map(({x,lottery})=>({when:pick(x,kept),...(lottery?{outcomes:lottery.rows.map(r=>({label:r.label,patch:pick(r.x,kept),mass:String(r.p.n*(scale/r.p.d))}))}:{disabled:true})}))};
   }
   insist(menus[cmd].length>0&&menus[cmd].length<=32,'derived lottery menu outside native method budget');
 }
 target.worldDescription.plant={semantics:'weighted',sorts:structuredClone(plant.sorts),cells:newCells,bind:{Reduct:Object.fromEntries(kept.map(k=>[k,k]))},modules:{Reduct:M},sync:Object.fromEntries(Object.keys(M).map(op=>[op,{with:[['Reduct',op]],report:'Reduct'}]))};
 target.worldDescription.menus=menus;target.initial=initial(source,kept);
 // Premise names are annotations, not witnesses. Their scope is enforced by
 // the enclosing manifest's exact source and target digests.
 return target;
}
function structural(source,target,kept){
 const p=columns(source,kept);requireAssertionScope(source,kept);
 insist(JSON.stringify(source.target)===JSON.stringify(target.target),'causal interface reindexing not supplied');
 insist(JSON.stringify(source.specification)===JSON.stringify(target.specification),'specification reindexing not supplied');
 insist(Object.keys(target.worldDescription.plant.cells).length===kept.length&&kept.every(k=>target.worldDescription.plant.cells[k]===p.cells[k]&&JSON.stringify(p.sorts[p.cells[k]])===JSON.stringify(target.worldDescription.plant.sorts[p.cells[k]])),'changed retained sort');
 insist(initialKey(source,kept)===initialKey(target,kept),'initial joint pushforward differs');
 const a=ready(source),b=ready(target);
 insist(JSON.stringify(Object.keys(source.worldDescription.menus).sort())===JSON.stringify(Object.keys(target.worldDescription.menus).sort()),'command authority differs');
 return {a,b,xs:states(p),commands:Object.keys(source.worldDescription.menus).sort()};
}
function proveStochasticReduct(source,target,kept){
 try{const {a,b,xs,commands}=structural(source,target,kept),entries=[];let exact=true;
   for(const x of xs)for(const command of commands){const old=a.lotteries(command,x),next=b.lotteries(command,pick(x,kept));
     if(next.length&&!old.length)return {status:'transport-residual',requires:'native-enablement-reflection',state:x,command};
     const images=old.map(l=>JSON.stringify(distribution(l.rows,kept))),news=next.map(l=>JSON.stringify(distribution(l.rows,kept)));
     const matches=images.map(s=>news.indexOf(s));if(matches.some(i=>i<0))return {status:'transport-residual',requires:'whole-joint-lottery-coverage',state:x,command};
     exact&&=news.every(s=>images.includes(s));entries.push({state:x,command,matches});
   }
   return {status:'stochastic-reduct-proof',entries,exactLawFibres:exact};
 }catch(e){return {status:'transport-residual',requires:'stochastic-comparison',reason:e.message};}
}
function checkStochasticReduct(source,target,kept,proof){
 try{
   const {a,b,xs,commands}=structural(source,target,kept);insist(proof?.status==='stochastic-reduct-proof'&&Array.isArray(proof.entries),'missing finite law witness');
   insist(proof.entries.length===xs.length*commands.length,'incomplete state-command coverage');let i=0,exact=true;
   for(const x of xs)for(const command of commands){
     const e=proof.entries[i++];insist(key(e.state)===key(x)&&e.command===command,'wrong source law index');
     const old=a.lotteries(command,x),next=b.lotteries(command,pick(x,kept));
     insist(!next.length||old.length,'enabled abstract command may be disabled natively');
     insist(e.matches?.length===old.length,'missing whole-lottery witness');
     const images=old.map(l=>JSON.stringify(distribution(l.rows,kept))),news=next.map(l=>JSON.stringify(distribution(l.rows,kept)));
     for(let j=0;j<old.length;j++)insist(Number.isInteger(e.matches[j])&&e.matches[j]>=0&&e.matches[j]<next.length&&images[j]===news[e.matches[j]],'joint probability/report correlation changed');
     exact&&=news.every(s=>images.includes(s));
   }
   insist(proof.exactLawFibres===exact,'incorrect exactness claim');
   return {status:'checked-theory-edge',mode:'sound-positive-only',law:'joint-pushforward/adversarial-fibre-union/v1',exactLawFibres:exact,states:xs.length};
 }catch(e){return {status:'rejected-theory-edge',reason:e.message};}
}
export {deriveStochasticReduct,proveStochasticReduct,checkStochasticReduct};
