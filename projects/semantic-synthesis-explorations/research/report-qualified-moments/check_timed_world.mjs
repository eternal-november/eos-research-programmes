const text=x=>console.log(JSON.stringify(x));
import {H,scale,sources,all,direct,makeMoments,compile} from './inspection_model.mjs';

const worlds={L:[[0n,4n]],R:[[2n,4n]],C:sources[1]}, modes=Object.keys(worlds);
const roots=["ref","fast","probe"], pp=all(H,0), ticks={ref:2,fast:1,probe:1};
const code=atoms=>atoms.reduce((s,[a,w])=>s+a*w,0n);
const catalogue=Object.fromEntries(modes.map(k=>[k,{code:code(worlds[k]),moments:makeMoments(worlds[k])}]));
const key=x=>JSON.stringify([x.subject,x.supplier,x.version,x.kind]);
function residual(domains,eqs){
 const par=domains.map((_,i)=>i),find=i=>i===par[i]?i:(par[i]=find(par[i]));
 for(const [x,y] of eqs)par[find(x)]=find(y);
 const slots=domains.map((_,i)=>find(i)),values={};
 for(let i=0;i<slots.length;i++){ const k=slots[i];values[k]=k in values?values[k].filter(x=>domains[i].includes(x)):domains[i].slice(); }
 let answers=[{}];
 for(const [k,d] of Object.entries(values))answers=answers.flatMap(o=>d.map(x=>({...o,[k]:x})));
 return answers.map(a=>slots.map(i=>a[i]));
}
function worldSource(ready,ambiguous=false){
 const names=[{subject:"A",supplier:"lab",version:2,kind:"mean"},
              {subject:"B",supplier:"lab",version:2,kind:"mean"},
              {subject:"A",supplier:"lab",version:1,kind:"mean"}];
 return {names,domains:[[0,1,2],ambiguous?[0,1]:[0]],equal:[[0,1]],ready};
}
function elaborate(s){
 if(![0,1].includes(s.ready))return {status:"unsupported_cut"};
 const answers=residual(s.domains,s.equal);
 if(answers.length!==1)return {status:answers.length?"ambiguous":"inconsistent",answers};
 const expected=s.names[answers[0][0]];
 return {status:"checked",ready:s.ready, observe(pkt,clock){
  if(!pkt||pkt.arrival>clock||pkt.arrival!==s.ready||key(pkt)!==key(expected))return undefined;
  return modes.find(k=>catalogue[k].code===pkt.payload);
 }};
}
const by=Object.fromEntries(modes.map(k=>[k,Object.fromEntries(roots.map(a=>{
 const [v,p]=compile(catalogue[k].moments,a);
 return [a,{v,p}];
}))]));
for(const k of modes)for(const a of roots){
 const q=pp.filter(p=>p[0]===a).map(p=>direct(p,worlds[k])).reduce((x,y)=>x>y?x:y);
 const {v,p}=by[k][a];
 if(v!==q||v!==direct(p,worlds[k])||p[0]!==a)throw Error("matched optimum mismatch");
}
function synthesize(W,spec){
 if(W.status!=="checked")return {status:W.status};
 const early=W.ready===0;
 const best=Object.fromEntries(modes.map(k=>[k,roots.map(a=>by[k][a]).reduce((a,b)=>a.v>=b.v?a:b)]));
 const common=roots.find(a=>modes.every(k=>by[k][a].v>=spec[k]));
 if(early ? !modes.every(k=>best[k].v>=spec[k]) : !common)return {status:"unrealizable"};
 return {status:"emitted", first(pkt){
  if(!early)return common;
  const k=W.observe(pkt,0);return k===undefined?"ref":best[k].p[0];
 }, next(pkt,previous,probe){
  const k=W.observe(pkt,ticks[previous]);
  if(k===undefined)return previous==="probe"?["ref",["ref",["end"]]]:["ref",["end"]];
  const tree=early?best[k].p:by[k][previous].p;
  if(tree[0]!==previous)throw Error("changed an executed command");
  return previous==="probe"?tree[probe?1:2]:tree[1];
 }};
}
function replay(plan,pkt,k){
 // The receiver gets only the mailbox available at the actual decision cut.
 const act=plan.first(pkt.arrival<=0?pkt:null), delivered=pkt.arrival<=ticks[act]?pkt:null;
 const tree=act==="probe"?[act,plan.next(delivered,act,true),plan.next(delivered,act,false)]:[act,plan.next(delivered,act,null)];
 return {act,score:direct(tree,worlds[k])};
}
const spec={L:scale/4n,R:scale/4n,C:scale*28n/100n};
const weaker={L:scale*18n/100n,R:scale*18n/100n,C:scale*28n/100n};
const early=synthesize(elaborate(worldSource(0)),spec),late=synthesize(elaborate(worldSource(1)),spec);
const lateWeaker=synthesize(elaborate(worldSource(1)),weaker);
const packet=(k,arrival)=>({subject:"A",supplier:"lab",version:2,kind:"mean",payload:code(worlds[k]),arrival});
const e=modes.map(k=>replay(early,packet(k,0),k));
const w=modes.map(k=>replay(lateWeaker,packet(k,1),k));
if(late.status!=="unrealizable"||!modes.every((k,i)=>e[i].score>=spec[k]&&w[i].score>=weaker[k])||
 !w.every(x=>x.act==="probe")||by.L.ref.v!==spec.L||by.L.fast.v>=spec.L||by.L.probe.v>=spec.L||by.C.ref.v>=spec.C)throw Error("timed synthesis");
for(const change of [{subject:"B"},{supplier:"another"},{version:1},{arrival:1}]){
 if(replay(early,{...packet("C",0),...change},"C").score!==scale/4n)throw Error("unqualified data reached control");
}
const a=elaborate(worldSource(0,true)), b=elaborate({...worldSource(0),domains:[[1],[0]]});
const explicit=worldSource(0);explicit.domains=[[0],[0]];
const r=worldSource(0);r.names=r.names.map(x=>({...x,subject:x.subject+"-renamed"}));
const renamed=synthesize(elaborate(r),spec), stated=synthesize(elaborate(explicit),spec);
if(a.status!=="ambiguous"||a.answers.length!==2||b.status!=="inconsistent"||
 !modes.every((k,i)=>replay(renamed,{...packet(k,0),subject:"A-renamed"},k).score===e[i].score&&
 replay(stated,packet(k,0),k).score===e[i].score))throw Error("binding scope");
text({policies:pp.length,denominator:String(scale),early:e.map(x=>[x.act,String(x.score)]),
 late:late.status,lateWeaker:w.map(x=>[x.act,String(x.score)]),unqualified:4,
 ambiguity:a.answers,contradiction:b.status});
