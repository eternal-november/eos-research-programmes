const text=x=>console.log(JSON.stringify(x));

const D=2, n=D+(1<<D), h=D+1, N=1<<n, scale=100*N, cost=1;
const worlds=Array.from({length:N},(_,b)=>b);
function val(b){return (b>>(D+(b&((1<<D)-1))))&1;}
const parity=b=>{let q=0;while(b){q^=b&1;b>>=1;}return q;};
const card=b=>{let q=0;while(b){q+=b&1;b>>=1;}return q;};
function exportMoments(w) {
 const m={};for(let k=0;k<=h+1;k++)for(let s=0;s<N;s++)if(card(s)+k<=h+1)
  m[s+":"+k]=w.reduce((a,b)=>a+(parity(s&b)?-1:1)*(k?val(b):1)*100,0);
 return m;
}
function pullback(m,bit,out,r) {
 const z={};for(let k=0;k<=r;k++)for(let s=0;s<N;s++)if(card(s)+k<=r)
  z[s+":"+k]=(m[s+":"+k]+(out?-1:1)*m[(s^(1<<bit))+":"+k])/2;
 return z;
}
const weighted=(name,m)=>name==="backup"?m["0:0"]*80/100:name==="one"?m["0:1"]:m["0:0"]-m["0:1"];
function fromMoments(cert){
 function solve(m,budget,seen){
  let ans=["backup",weighted("backup",m)];for(const name of ["zero","one"]){const s=weighted(name,m);if(s>ans[1])ans=[name,s];}
  if(!m["0:0"]||!budget)return ans;
  for(let i=0;i<n;i++)if(!(seen&(1<<i))){
   const l=solve(pullback(m,i,0,budget),budget-1,seen|(1<<i)),r=solve(pullback(m,i,1,budget),budget-1,seen|(1<<i)); 
   const v=l[1]+r[1]-m["0:0"]*cost/100;
   if(v>ans[1])ans=["ask",v,i,l,r];
  }
  return ans;
 }
 return solve(cert,h,0);
}
function direct(w,budget,seen){
 const one=w.filter(val).length*100;let best=Math.max(one,w.length*100-one,w.length*80);
 if(!budget||!w.length)return best;
 for(let i=0;i<n;i++)if(!(seen&(1<<i))){
  const x=w.filter(b=>!(b>>i&1)),y=w.filter(b=>b>>i&1);
  best=Math.max(best,direct(x,budget-1,seen|(1<<i))+direct(y,budget-1,seen|(1<<i))-w.length*cost);
 }
 return best;
}
function replay(tree,b){
 if(tree[0]==="ask")return replay(tree[3+(b>>tree[2]&1)],b)-cost;
 if(tree[0]==="backup")return 80;
 return (tree[0]==="one"?val(b):1-val(b))*100;
}
function nonAdaptive(w){
 let best=0, max=0;
 for(let s=0;s<N;s++)if(card(s)<=h){
  let cells={};for(const b of w)(cells[b&s]??=[]).push(b);
  let stat=Object.values(cells).reduce((v,a)=>v+direct(a,0,n),0);
  best=Math.max(best,stat-w.length*card(s)*cost);max=Math.max(max,stat);
 }
 return [best,max];
}
const opt=fromMoments(exportMoments(worlds));const baseline=direct(worlds,h,0);const staticControl=nonAdaptive(worlds);
const replayScore=worlds.reduce((a,b)=>a+replay(opt,b),0);
if(opt[1]!==baseline||baseline!==replayScore||opt[1]!==97*N||staticControl[0]>=baseline)throw Error("mismatch");
text({n,h,worlds:N,opt:opt[1],scale,staticControl,cert: Object.keys(exportMoments(worlds)).length,policy:opt});

function checkCoupling() {
 const n=4,h=3,nn=1<<n;
 const all=Array.from({length:nn},(_,i)=>i), S=7, samples=[0,1,2,3,4];
 const theta=(b,sign)=>parity(b&S)^sign;
 function descriptorLikelihood(list,sign){
  return all.filter(b=>list.every(([i,a])=>i===n?theta(b,sign)===a:((b>>i)&1)===a)).length;
 }
 let checks=0;
 function visit(xs,k){
  if(descriptorLikelihood(xs,0)!==descriptorLikelihood(xs,1))throw Error("premature distinction");
  checks++;
  if(k)for(const i of samples)for(const a of [0,1])visit([...xs,[i,a]],k-1);
 }
 visit([],h);
 const e=[[0,0],[1,0],[2,0],[n,0]];
 if(descriptorLikelihood(e,0)===descriptorLikelihood(e,1))throw Error("missing distinction");
 text({checkedFixedPrefixes:checks,firstDistinguishingLength:e.length});
}
checkCoupling();
