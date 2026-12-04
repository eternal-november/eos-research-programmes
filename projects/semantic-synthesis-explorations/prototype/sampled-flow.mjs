import {prepareAffineFlow} from "./affine-flow.mjs";
import {zero,neg,add,mul,parseRat,cmp,show} from "./rational.mjs";
import {OpenKernelCase} from "./world.mjs";

const record=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,names)=>record(x)&&Object.keys(x).length===names.length&&names.every(k=>Object.hasOwn(x,k));
const invalid=(reason,kind="world")=>({status:"invalid-"+kind,reason});
const plus=(n,i,positive)=>Array.from({length:n},(_,j)=>i===j?(positive?"1":"-1"):"0");
function vector(a,n){
 if(!Array.isArray(a)||a.length!==n)return null;
 const v=Array.from(a,parseRat);
 return v.includes(null)?null:v;
}
function facets(xs,n){
 if(!Array.isArray(xs)||xs.length>48)return null;
 const result=Array.from(xs, f=>{
   if(!exact(f,["normal","bound"]))return null;
   const normal=vector(f.normal,n),bound=parseRat(f.bound);
   return normal&&bound?{normal,bound,authored:structuredClone(f)}:null;
 });
 return result.includes(null)?null:result;
}
function fits(box,region){
 return region.every(({normal,bound})=>{
   const cap=normal.reduce((total,a,j)=>add(total,mul(a,box[j][a.n<0n?0:1])),zero);
   return cmp(cap,bound)<=0n;
 });
}

// Cells are analysis state. The target announces only its declared
// coordinate quantization, simultaneously with the end of a held command.
// Every compatible cell/report pair remains possible at a common face.
function elaborateSampledFlow(declaration,source,target,initial){
 const tuned=declaration!=null&&Object.hasOwn(declaration,"precision");
 if(!exact(declaration,["kind","semantics","grid","modes",...(tuned?["precision"]:[])])||
    declaration.semantics!=="support"||!Array.isArray(declaration.grid)||
    !declaration.grid.length||declaration.grid.length>6||!record(declaration.modes)||
    !Object.keys(declaration.modes).length||Object.keys(declaration.modes).length>32)
   return invalid("expected bounded rational grid of affine modes");
 const n=declaration.grid.length,{order,segments}=declaration.precision??{};
 if(tuned&&(!Number.isSafeInteger(order)||order<0||order>96||
     !Number.isSafeInteger(segments)||segments<1||segments>128))
   return invalid("invalid rational flow precision");
 const precision=tuned?{order,segments}:undefined;
 const axes=Array.from(declaration.grid,a=>Array.isArray(a)&&a.length>=2&&a.length<=32?Array.from(a,parseRat):null);
 if(axes.some(a=>!a||a.includes(null)||a.some((x,i)=>i&&cmp(a[i-1],x)>=0n)))return invalid("grid cuts must strictly increase");
 if(axes.reduce((v,a)=>v*(a.length-1),1)>512)return invalid("finite flow cell budget exceeded");
 const safe=facets(source?.flowSafety,n),goal=facets(source?.flowGoal,n);
 if(!safe||!goal)return invalid("flowSafety and flowGoal must give affine halfspaces","specification");
 const iface=target?.flowInterface;
 if(!exact(iface,["sample","reportAxes","holds"])||iface.sample!=="at-hold-end"||
    !Array.isArray(iface.reportAxes)||new Set(iface.reportAxes).size!==iface.reportAxes.length||
    !Array.from(iface.reportAxes).every(a=>Number.isSafeInteger(a)&&a>=0&&a<n)||
    !exact(iface.holds,Object.keys(declaration.modes))||Object.hasOwn(target,"eventProtocol")||Object.hasOwn(target,"delivered"))
   return {status:"unresolved",holes:[{requires:{sort:"atomic sampled-hold interface with explicit duration and quantized reports"}}]};
 const modes=new Map(), windows=new Map();
 for(const [name,def] of Object.entries(declaration.modes)){
   if(!name||name==="__proto__"||!exact(def,["matrix","drift","disturbances"]))
     return invalid("invalid affine mode");
   const flow=prepareAffineFlow(def),bounds=vector(iface.holds[name],2);
   if(!flow||flow.dimension!==n)return invalid("invalid affine mode "+name);
   if(!bounds||cmp(bounds[0],zero)<=0n||cmp(bounds[1],bounds[0])<0n)
     return invalid("hold requires positive ordered end times","target");
   modes.set(name,flow);windows.set(name,iface.holds[name]);
 }
 let indices=[[]];
 for(const a of axes)indices=indices.flatMap(row=>a.slice(1).map((_,i)=>[...row,i]));
 const cells=new Map(indices.map(id=>{
   const box=id.map((c,j)=>[axes[j][c],axes[j][c+1]]);
   const vertices=box.reduce((vs,[lo,hi])=>vs.flatMap(v=>[[...v,show(lo)],[...v,show(hi)]]),[[]]);
   return [id.join(","),{box,vertices,report:"sample:"+JSON.stringify(iface.reportAxes.map(i=>id[i]))}];
 }));
 if(!Array.isArray(initial)||!initial.length||!initial.every(z=>exact(z?.x,["cell"])&&cells.has(z.x.cell)))
   return invalid("initial state must be a declared flow cell");
 for(const z of initial)if(!fits(cells.get(z.x.cell).box,safe))
   return {status:"unresolved",holes:[{requires:{sort:"initial cell implies continuous safety",cell:z.x.cell}}]};
 const reports=[...new Set([...cells.values()].map(c=>c.report))].map(raw=>({raw,report:raw,delay:0}));
 const delivered=Object.fromEntries([...modes.keys()].map(name=>[name,reports]));
 const ops=Object.fromEntries([...modes].map(([name,flow])=>{
   const analyzed=new Map(),window=windows.get(name);
   function open(cell,requires){
     const error=new OpenKernelCase("sampled-flow",name,{cell});
     error.requires={...requires,operation:name,cell};
     throw error;
   }
   return [name,z=>{
     const cell=z.x.cell,entry=cells.get(cell);
     if(!entry)open(cell,{sort:"declared affine flow entry"});
     let rows=analyzed.get(cell);
     if(!rows){
       for(const f of safe){
         const range=flow.supportWindow(entry.vertices,f.authored.normal,["0",window[1]],precision);
         if(range.status!=="bounded"||cmp(range.upper,f.bound)>0n)
           open(cell,{sort:"certified continuous invariant over hold",window:["0",window[1]],assertion:f.authored,
             ...(!tuned&&range.requires?{analysis:range.requires}:{})});
       }
       const lower=[], upper=[];
       for(let j=0;j<n;j++){
         const u=flow.supportWindow(entry.vertices,plus(n,j,true),window,precision);
         const l=flow.supportWindow(entry.vertices,plus(n,j,false),window,precision);
         if(u.status!=="bounded"||l.status!=="bounded"){
           const requires=u.requires??l.requires;
           open(cell,{sort:"certified affine endpoint enclosure",window,...(!tuned&&requires?{analysis:requires}:{})});
         }
         lower.push(neg(l.upper));upper.push(u.upper);
         if(cmp(lower[j],axes[j][0])<0n||cmp(upper[j],axes[j].at(-1))>0n)
           open(cell,{sort:"endpoint enclosure fits declared domain",axis:j,window});
       }
       rows=[...cells].filter(([,dest])=>dest.box.every(([a,b],j)=>cmp(a,upper[j])<=0n&&cmp(b,lower[j])>=0n))
         .map(([id,dest])=>[dest.report,id]);
       if(!rows.length)open(cell,{sort:"total sampled successor cover",window});
       analyzed.set(cell,rows);
     }
     return rows.map(([report,id])=>[report,{...z,x:{cell:id}}]);
   }];
 }));
 return {status:"checked",world:{ops,stateFields:{cell:"text"}},target:{...target,delivered},
   goal:x=>cells.has(x.cell)&&fits(cells.get(x.cell).box,goal),
   flowAssertion:{safety:structuredClone(source.flowSafety),goal:structuredClone(source.flowGoal)}};
}
export {elaborateSampledFlow};
