import {zero,one,add,sub,mul,div,cmp} from "./rational.mjs";

// Internal edges carry probabilities but not observations of the caller.
// Exit keys name already-qualified joint boundary atoms (not just replies).
function runnerCut(rows,entry){
 if(!Array.isArray(rows)||!rows.length||!Number.isSafeInteger(entry)||entry<0||entry>=rows.length)
   throw Error("invalid runner entry");
 const reachable=new Set([entry]), exits=new Set(), missing=new Set();
 const successors=new Map();
 for(const s of reachable){
   if(reachable.size>128)throw Error("runner graph budget");
   const menu=rows[s];
   if(!Array.isArray(menu)||!menu.length){missing.add(s);continue;}
   const next=new Set();
   for(const lot of menu){
     if(!Array.isArray(lot)||!lot.length)throw Error("empty runner lottery");
     let total=zero;
     for(const edge of lot){
       const {p}=edge;
       if(typeof p?.n!=="bigint"||typeof p?.d!=="bigint"||p.n<=0n||p.d<=0n)
         throw Error("expected positive exact runner probability");
       total=add(total,p);
       if(Object.hasOwn(edge,"next")===Object.hasOwn(edge,"exit"))throw Error("ambiguous runner outcome");
       if(Object.hasOwn(edge,"next")){
         if(!Number.isSafeInteger(edge.next)||edge.next<0||edge.next>=rows.length)
           throw Error("invalid runner successor");
         next.add(edge.next);reachable.add(edge.next);
       }else{
         if(typeof edge.exit!=="string")throw Error("invalid runner exit key");
         exits.add(edge.exit);
       }
     }
     if(cmp(total,one)!==0n)throw Error("runner lottery is not normalized");
   }
   successors.set(s,next);
 }
 if(missing.size)return {status:"runner-disabled-or-incomplete",entries:[...missing]};
 const states=[...reachable];
 // Greatest controlled invariant avoiding *every* return. A nonempty
 // invariant is reachable with positive probability, then supports staying
 // inside with probability one. Without one, removal ranks give a uniform
 // positive chance of exit in at most |states| steps, under all schedulers.
 const trap=new Set(states);
 let change=true;
 while(change){
   change=false;
   for(const s of trap)if(!rows[s].some(lot=>lot.every(e=>trap.has(e.next)))){
     trap.delete(s);change=true;
   }
 }
 const indegree=new Map(states.map(s=>[s,0]));
 for(const next of successors.values())for(const t of next)indegree.set(t,indegree.get(t)+1);
 const sources=states.filter(s=>indegree.get(s)===0);
 for(let i=0;i<sources.length;i++)for(const t of successors.get(sources[i])){
   const n=indegree.get(t)-1;indegree.set(t,n);if(!n)sources.push(t);
 }
 return {status:"checked-cut",states,exits:[...exits],sureReturn:sources.length===states.length,
   almostSureReturn:trap.size===0,trap:[...trap]};
}

function solve(A){
 let n=A.length;
 for(let i=0;i<n;i++){
   const pivot=A.findIndex((row,j)=>j>=i&&row[i].n!==0n);
   if(pivot<0)throw Error("nonabsorbing policy");
   [A[i],A[pivot]]=[A[pivot],A[i]];
   const scale=A[i][i];
   for(let k=i;k<=n;k++)A[i][k]=div(A[i][k],scale);
   for(let j=0;j<n;j++)if(j!==i){
     const weight=A[j][i];
     if(weight.n!==0n)for(let k=i;k<=n;k++)A[j][k]=sub(A[j][k],mul(weight,A[i][k]));
   }
 }
 return A.map(row=>row[n]);
}

// Worst expected continuation *in the original timed cut*, given that the
// supplied graph already includes retained timing/monitor state when needed.
// Selective queries avoid enumerating the extreme projections of the exit law.
function lowerAtRunnerReturn(rows,entry,payoff){
 const cut=runnerCut(rows,entry);
 if(cut.status!=="checked-cut"||!cut.almostSureReturn)
   return {status:"unresolved-runner-return",cut};
 const {states,exits}=cut,n=states.length,index=new Map(states.map((s,i)=>[s,i]));
 const values=new Map(exits.map(k=>[k,payoff(k)]));
 if([...values.values()].some(v=>typeof v?.n!=="bigint"||typeof v?.d!=="bigint"||v.d<=0n))
   throw Error("missing exact runner continuation value");
 const policy=states.map(()=>0);
 const expectation=(lot,v)=>lot.reduce((acc,e)=>
   add(acc,mul(e.p,index.has(e.next)?v[index.get(e.next)]:values.get(e.exit))),zero);
 for(let iteration=0;iteration<4096;iteration++){
   const A=states.map((s,i)=>{
     const row=Array(n+1).fill(zero);row[i]=one;
     for(const e of rows[s][policy[i]]){
       if(index.has(e.next)){
         const j=index.get(e.next);row[j]=sub(row[j],e.p);
       }else row[n]=add(row[n],mul(e.p,values.get(e.exit)));
     }
     return row;
   });
   const v=solve(A);
   let improve=false;
   for(let i=0;i<n;i++)for(let j=0;j<rows[states[i]].length;j++){
     const lot=rows[states[i]][j];
     if(cmp(expectation(lot,v),expectation(rows[states[i]][policy[i]],v))<0n){
       policy[i]=j;improve=true;
     }
   }
   if(!improve)return {status:"exact-lower-at-return",value:v[index.get(entry)],
     certificate:states.map((state,i)=>({state,v:v[i],choice:policy[i]}))};
 }
 return {status:"unresolved-runner-iteration-budget"};
}

// Independent Bellman certificate scan (no iteration or equation solving).
// Properness was separately derived from the original graph, not assumed
// from the stationary strategy offered as the minimizing witness.
function checkRunnerLower(rows,entry,payoff,certificate){
 try{
   const cut=runnerCut(rows,entry);
   if(cut.status!=="checked-cut"||!cut.almostSureReturn||!Array.isArray(certificate)
      ||certificate.length!==cut.states.length)return null;
   const data=new Map(certificate.map(row=>[row.state,row]));
   const values=new Map(cut.exits.map(k=>[k,payoff(k)]));
   const rational=v=>typeof v?.n==="bigint"&&typeof v?.d==="bigint"&&v.d>0n;
   if([...values.values()].some(v=>!rational(v)))return null;
   for(const s of cut.states){
     const w=data.get(s);
     if(!rational(w?.v)||!Number.isSafeInteger(w.choice)||w.choice<0||w.choice>=rows[s].length)
       return null;
   }
   for(const s of cut.states)for(const [a,lot] of rows[s].entries()){
     let t=zero;
     for(const e of lot)t=add(t,mul(e.p,Object.hasOwn(e,"next")?data.get(e.next).v:values.get(e.exit)));
     const d=cmp(data.get(s).v,t);
     if(d>0n||data.get(s).choice===a&&d!==0n)return null;
   }
   return data.get(entry).v;
 }catch{return null;}
}

export {runnerCut,lowerAtRunnerReturn,checkRunnerLower};
