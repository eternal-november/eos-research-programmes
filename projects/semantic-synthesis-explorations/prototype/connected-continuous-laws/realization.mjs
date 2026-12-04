// Affine observation charts connect the original coupled solution to the
// existing sampled native target. They do not create an extra sensor.
import {add,cmp,div,mul,show,sub,zero} from '../rational.mjs';
import {coordinateBasis,eye,inverse,laws,localCaps,mm,mv,range,vsub} from './relation.mjs';
import {dense,digest,exact,FORMAT,need,R,read,readComponents,result,stable,unset} from './source.mjs';
import {buildChecked,checkProposedImage,checkInstalled} from '../verify-installed.mjs';
import {installStream} from '../installed-stream.mjs';
import {synthesizeHeldStochastic,acceptHeldStochastic,checkHeldStochastic,installHeldStochastic} from '../held-stochastic.mjs';

const text=A=>A.map(a=>a.map(show));
export function chart(D,L){
 const basis=eye(D.state.length);
 const means=new Map(D.state.map((k,i)=>[k,{a:basis[i],b:zero}]));
 const modes=Object.keys(L);
 for(const k of D.wanted){
    const f=L[modes[0]].functions[k], b=f.c[0];
    if(!modes.every(m=>{
       const g=L[m].functions[k];return stable(g.a)===stable(f.a)&&g.c.every(p=>cmp(p,b)===0n);
    }))unset('unsupported-native-observation-chart',
          'algebraic view is determined but has a mode- or disturbance-dependent chart',
          {output:k,needs:'native sampled interpretation of a nonpersistent algebraic quantity'});
    means.set(k,{a:f.a,b});
 }
 const names=coordinateBasis(D.target.reports.map(k=>[k,means.get(k).a]),D.state.map(k=>[k,means.get(k).a]));
 const C=names.map(k=>means.get(k).a), c=names.map(k=>means.get(k).b), H=inverse(C);
 need(stable(mm(C,H))===stable(eye(C.length))&&stable(mm(H,C))===stable(eye(C.length)),
      'unproved native coordinate-chart inverse');
 const groups=Object.fromEntries(modes.map(m=>{
    const f=L[m].functions, A=mm(mm(C,D.rates.map(k=>f[k].a)),H);
    const shift=mv(A,c), values=f[D.rates[0]].c.map((_,i)=>vsub(mv(C,D.rates.map(k=>f[k].c[i])),shift));
    const b=values[0];
    return [m,{matrix:text(A),drift:b.map(show),disturbances:text(values.map(v=>vsub(v,b)))}];
 }));
 const boxAxis=names.map(k=>{
    const axis=D.analysis.grid[k];
    if(!dense(axis)||axis.length<2||axis.length>32)
      unset('connected-native-analysis-unresolved','missing chart-cell boundaries for '+k,{grid:k});
    const q=axis.map(R);need(q.every((x,i)=>!i||cmp(q[i-1],x)<0n),'chart-cell cuts must strictly increase');
    return q;
 });
 const initial=D.initial.map(z=>{
    const axes=C.map((a,j)=>range(a,c[j],z.box));
    const found=axes.map(([lo,hi],j)=>{
       const a=boxAxis[j],i=a.findIndex((q,i)=>i<a.length-1&&cmp(q,lo)<=0n&&cmp(hi,a[i+1])<=0n);
       if(i<0)unset('connected-native-analysis-unresolved','joint initial atom has no single declared enclosing chart cell',
          {quantity:names[j],range:[show(lo),show(hi)]});
       return i;
    });
    return {...z,cell:found.join(',')};
 });
 function facets(xs){
    return xs.map(f=>{
       const x=Array(D.state.length).fill(zero);let bound=f.bound;
       for(const [k,v] of f.terms){
          const p=means.get(k);p.a.forEach((t,j)=>{x[j]=add(x[j],mul(t,v));});
          bound=sub(bound,mul(p.b,v));
       }
       const a=mm([x],H)[0];bound=add(bound,mv([a],c)[0]);
       return {normal:a.map(show),bound:show(bound)};
    });
 }
 const proof={chart:names,coordinateMap:text(C),offset:c.map(show),
    targetReports:D.target.reports,
    outputFunctions:Object.fromEntries(D.wanted.map(k=>{
       const r=means.get(k);return [k,{state:r.a.map(show),offset:show(r.b)}];
    }))};
 return {flow:{kind:'sampled-affine-flow',semantics:'support',grid:text(boxAxis),modes:groups,
     ...(Object.hasOwn(D.analysis,'precision')?{precision:D.analysis.precision}:{})},
   flowInterface:{sample:'at-hold-end',reportAxes:D.target.reports.map((_,i)=>i),holds:D.target.holds},
   flowSafety:facets(D.safe),flowGoal:facets(D.goal),initial,proof};
}
function rawJob(D,L){
 const q=chart(D,L), T=D.target;
 const s={...D.specification,flowSafety:q.flowSafety,flowGoal:q.flowGoal};
 const authority={ports:T.ports,flowInterface:q.flowInterface};
 if(D.lottery!==null){
    need(exact(D.lottery,['authority','plant','menus','branchModes'])&&
      D.lottery.authority==='lottery-after-command-then-adversarial-hold','invalid authored joint lottery/held mode binding');
    return {weighted:true,proof:q.proof,job:{kind:'held-affine-lotteries',world:{...D.lottery,flow:q.flow},specification:s,
       target:{...authority,delivered:T.delivered},initial:q.initial.map(({x,cell,g,w})=>({x,cell,g,w}))}};
 }
 need(T.ports.every(p=>Object.hasOwn(D.modes,p.op))&&T.ports.length===Object.keys(D.modes).length,
   'each supported direct held mode needs its original command address');
 const premises=Object.fromEntries(['initial','mission',...T.ports.flatMap(p=>['world:'+p.op,'target:'+p.op])].map(k=>[k,D.source+':'+k]));
 return {weighted:false,proof:q.proof,job:{worldDescription:q.flow,
    specification:s,target:authority,initial:q.initial.map(({cell,g,w})=>({x:{cell},g,w:BigInt(w)})),
    semantics:'support',interpretation:'outer',premises}};
}
function attest(n,image){
 if(n.weighted){
    const a=acceptHeldStochastic(n.job,image);
    if(a.status!=='held-stochastic-accepted')return {status:'connected-original-not-certified',native:a};
    const checked=checkHeldStochastic(n.job,a.artifact);
    if(checked.status!=='verified-held-stochastic-image')return {status:'connected-original-not-certified',native:checked};
    return {status:'connected-original-verified',receipt:a.artifact,lower:checked.lower,proof:n.proof};
 }
 const p=checkProposedImage(n.job,image);
 if(p.status!=='emitted')return {status:'connected-original-not-certified',native:p};
 const check=checkInstalled(n.job,p,{diagnose:true});
 if(check.status!=='verified-relative-to-premises')return {status:'connected-original-not-certified',native:check};
 return {status:'connected-original-verified',receipt:p,proof:n.proof};
}
export const componentCapabilities=(source,options)=>result(()=>({
   status:'local-projection-proposals',capabilities:localCaps(readComponents(source?.world?.components??source),options)
 }));
export function interpretConnected(source,{method='original',capabilities,...opt}={}){
 return result(()=>{
    const D=read(source);need(['original','component'].includes(method),'unknown connection interpretation');
    return {status:'checked-connected-execution',...rawJob(D,laws(D,method,opt,capabilities))};
 });
}
export function checkConnectedOriginal(source,img,opt){
 return result(()=>{
    const D=read(source), N=rawJob(D,laws(D,'original',opt));
    const a=attest(N,img);if(a.status!=='connected-original-verified')return a;
    const {receipt,...r}=a;return r;
 });
}
export function compileConnected(source,options={}){
 return result(()=>{
   const D=read(source), C=options.capabilities??localCaps(D,options);
   const L=laws(D,'component',options,C), G=rawJob(D,L);
   const raw=laws(D,'original',options), N=rawJob(D,raw);
   need(stable(G)===stable(N),'component/local projection and original native interpretation differ');
   const attempt=G.weighted?synthesizeHeldStochastic(G.job):buildChecked(G.job);
   const status=G.weighted?'held-stochastic-synthesized':'emitted';
   if(attempt.status!==status){
      const obstruction=!G.weighted?findFirstHold(D,raw):null;
      if(obstruction)return {status:'original-first-hold-obstruction',obstruction,solver:attempt.status};
      return {status:'connected-continuous-not-certified',solver:attempt,
        scope:'sampled outer interpretation; not native unrealizability'};
   }
   const image=G.weighted?attempt.artifact.image:attempt.image;
   const check=attest(N,image);if(check.status!=='connected-original-verified')return check;
   return {status:'connected-continuous-compiled',source:D.source,proof:N.proof,...(N.weighted?{lower:check.lower}:{}),
      artifact:{format:FORMAT,source:D.source,image,digest:digest(image)}};
 });
}
function installed(source,a,opt,doRun){
 const D=read(source);
 need(exact(a,['format','source','image','digest'])&&a.format===FORMAT&&a.source===D.source&&a.digest===digest(a.image),
      'stale connected source or executable artifact');
 const N=rawJob(D,laws(D,'original',opt)), receipt=attest(N,a.image);
 if(receipt.status!=='connected-original-verified')return receipt;
 if(!doRun){const {receipt:_omit,...r}=receipt;return r;}
 return N.weighted?installHeldStochastic(N.job,receipt.receipt):installStream(N.job,receipt.receipt);
}
export const checkConnected=(source,artifact,opt)=>result(()=>installed(source,artifact,opt,false),'connected-original-rejected');
export const installConnected=(source,artifact,opt)=>result(()=>installed(source,artifact,opt,true),'refused-before-dispatch');

// An independent narrow negative path: exact polynomial exponentiation
// for nilpotent first holds, and one explicit supported bad path per
// legally available first command. Nothing here treats an enclosure
// failure as a physical counterexample.
function finiteStart(D){
 const p=D.specification.procedure;
 if(exact(p,['op','name'])&&p.op==='act')return [p.name];
 if(exact(p,['op','names'])&&p.op==='choose'&&dense(p.names)&&p.names.length&&new Set(p.names).size===p.names.length)return p.names;
 return null;
}
function calculateBad(D,L,name,claim){
 if(!Object.hasOwn(L,name)||!Object.hasOwn(D.target.holds,name))return null;
 const n=D.state.length, f=L[name].functions;
 const A=D.rates.map(k=>f[k].a), powers=[eye(n)];
 for(let i=1;i<=n;i++)powers.push(mm(powers[i-1],A));
 if(powers[n].flat().some(p=>p.n))return null;
 const {time,atom,vertex,facet}=claim,z=D.initial[atom], F=D.safe[facet];
 const w=D.modes[name].vertices[vertex];if(!z||!F||!w)return null;
 const t=R(time);if(t.n<0n||cmp(t,R(D.target.holds[name][0]))>0n)return null;
 // A concrete admitted initial point; cannot choose separately by state
 // coordinate after the act. The initial atom is allowed by the source.
 const x=z.box.map(b=>b[0]);let tpow=R('1'),out=Array(n).fill(zero);
 const factor=D.rates.map(k=>f[k].c[vertex]);
 for(let i=0;i<n;i++){
    out=out.map((a,j)=>add(a,mul(tpow,mv(powers[i],x)[j])));
    tpow=mul(tpow,{n:t.n,d:t.d*BigInt(i+1)});
    out=out.map((a,j)=>add(a,mul(tpow,mv(powers[i],factor)[j])));
 }
 const term=k=>{
    const i=D.state.indexOf(k);if(i>=0)return out[i];
    const r=f[k];return add(mv([r.a],out)[0],r.c[vertex]);
 };
 const v=F.terms.reduce((a,[k,p])=>add(a,mul(p,term(k))),zero);
 return cmp(v,F.bound)>0n?{...claim,at:out.map(show),value:show(v),bound:show(F.bound)}:null;
}
function findFirstHold(D,L){
 const names=D.lottery===null?finiteStart(D):null;if(!names)return null;
 const paths={};
 for(const name of names){
    if(!Object.hasOwn(L,name))return null;
    const t=R(D.target.holds[name][0]), times=['0',show(div(t,R('2'))),show(t)];
    let failed;
    for(const time of times) for(const [atom] of D.initial.entries())
       for(const [vertex] of D.modes[name].vertices.entries())for(const [facet] of D.safe.entries())
          failed??=calculateBad(D,L,name,{time,atom,vertex,facet});
    if(!failed)return null;
    paths[name]=failed;
 }
 return {kind:'exact-nilpotent-first-hold/v1',source:D.source,paths};
}
export function checkFirstHoldObstruction(source,w,opt){
 return result(()=>{
    const D=read(source), L=laws(D,'original',opt), acts=D.lottery===null?finiteStart(D):null;
    rawJob(D,L); // same declared target and state scope, no synthesis
    need(acts&&exact(w,['kind','source','paths'])&&w.kind==='exact-nilpotent-first-hold/v1'&&w.source===D.source&&exact(w.paths,acts),
      'first-hold obstruction does not cover the original choices');
    for(const a of acts){
       const p=w.paths[a];
       need(exact(p,['time','atom','vertex','facet','at','value','bound'])&&stable(p)===stable(calculateBad(D,L,a,p)),'failed original first-hold countertrajectory');
    }
    return {status:'verified-original-first-hold-obstruction',choices:acts};
 },'invalid-connected-obstruction');
}
