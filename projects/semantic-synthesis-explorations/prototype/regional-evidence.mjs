// Data-only certificates for a declared closed affine branch cover.
// Arithmetic describes IEEE-754 endpoints exactly, not rounded decimals.
const rec=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
const exact=(x,keys)=>rec(x)&&Object.keys(x).length===keys.length&&keys.every(k=>Object.hasOwn(x,k));
const gcd=(x,y)=>{x=x<0n?-x:x;while(y)[x,y]=[y,x%y];return x;};
const rational=(n,d)=>{const g=gcd(n,d);return {n:n/g,d:d/g};};
const zero={n:0n,d:1n};
const neg=x=>({n:-x.n,d:x.d});
const add=(x,y)=>rational(x.n*y.d+y.n*x.d,x.d*y.d);
const mul=(x,y)=>rational(x.n*y.n,x.d*y.d);

function parseRat(x){
 if(typeof x!=="string"||x.length>128||!/^(-?[1-9][0-9]*|0)(\/[1-9][0-9]*)?$/.test(x))return null;
 const [n,d="1"]=x.split("/");
 return rational(BigInt(n),BigInt(d));
}
function exactFloat(x){
 if(typeof x!=="number"||!Number.isFinite(x))return null;
 const data=new DataView(new ArrayBuffer(8));
 data.setFloat64(0,x);
 const bits=data.getBigUint64(0), field=(bits>>52n)&2047n;
 const mantissa=(field?1n<<52n:0n)|(bits&((1n<<52n)-1n));
 const exponent=(field||1n)-1075n,n=(bits>>63n?-1n:1n)*mantissa;
 return exponent>=0n?rational(n<<exponent,1n):rational(n,1n<<(-exponent));
}

function contradiction(rows,coefficients,dimension){
 if(!Array.isArray(coefficients)||coefficients.length!==rows.length)return false;
 const weights=Array.from(coefficients,parseRat);
 if(weights.some(w=>w===null||w.n<0n))return false;
 const v=Array(dimension).fill(zero);let bound=zero;
 for(const [i,{lhs,rhs}] of rows.entries()){
   for(let j=0;j<dimension;j++)v[j]=add(v[j],mul(weights[i],lhs[j]));
   bound=add(bound,mul(weights[i],rhs));
 }
 return v.every(x=>x.n===0n)&&bound.n<0n;
}

// The authored tree defines the transition law. At equality both closed
// branches are possible. The provider never supplies its own output row.
function prepareRegionalLaw(declaration,read,checkOutcome){
 if(!exact(declaration,["variables","cover"])||!Array.isArray(declaration.variables)||
    declaration.variables.length!==read.length||!read.length||read.length>32||
    new Set(declaration.variables).size!==read.length||
    !Array.from(declaration.variables).every(key=>typeof key==="string"&&read.includes(key)))return null;
 const variables=declaration.variables.slice(),leaves=new Map();
 const todo=[{node:declaration.cover,path:"",guards:[]}];let seen=0;
 for(const {node,path,guards} of todo){
   if(++seen>2047||path.length>32)return null;
   if(exact(node,["outcome"])){
     checkOutcome(node.outcome);leaves.set(path,{outcome:structuredClone(node.outcome),guards});
     continue;
   }
   if(!exact(node,["normal","bound","le","ge"])||!Array.isArray(node.normal)||node.normal.length!==variables.length)return null;
   const lhs=Array.from(node.normal,parseRat),rhs=parseRat(node.bound);
   if(lhs.includes(null)||rhs===null)return null;
   todo.push({node:node.le,path:path+"L",guards:[...guards,{lhs,rhs}]},
     {node:node.ge,path:path+"R",guards:[...guards,{lhs:lhs.map(neg),rhs:neg(rhs)}]});
 }
 return {variables,leaves};
}

// Certificate row order: for each variable in declaration order, upper
// then lower box row; then the guard rows from root to leaf.
function regionalBox(law,inputs){
 const input=new Map(inputs), box=[];
 for(const [i,key] of law.variables.entries()){
   const interval=input.get(key);
   if(!Array.isArray(interval)||interval.length!==2)return null;
   const [lo,hi]=Array.from(interval,exactFloat);
   if(!lo||!hi||lo.n*hi.d>hi.n*lo.d)return null;
   const e=Array(law.variables.length).fill(zero);e[i]={n:1n,d:1n};
   box.push({lhs:e,rhs:hi},{lhs:e.map(neg),rhs:neg(lo)});
 }
 return box;
}
function regionalConstraints(law,inputs){
 const box=regionalBox(law,inputs);
 if(!box)return null;
 const show=({n,d})=>d===1n?String(n):String(n)+"/"+String(d);
 return [...law.leaves].map(([path,leaf])=>({path,
   rows:[...box,...leaf.guards].map(row=>({normal:row.lhs.map(show),bound:show(row.rhs)}))}));
}
function checkRegionalProjection(law,query,answer){
 if(answer?.status!=="certified-cover"||!Array.isArray(answer.exclude)||Object.hasOwn(answer,"outcomes"))return null;
 const box=regionalBox(law,query.inputs);
 if(!box)return null;
 const omitted=new Set();
 for(const item of answer.exclude){
   if(!exact(item,["path","weights"])||typeof item.path!=="string"||
      omitted.has(item.path)||!law.leaves.has(item.path))return null;
   const {guards}=law.leaves.get(item.path);
   if(!contradiction([...box,...guards],item.weights,law.variables.length))return null;
   omitted.add(item.path);
 }
 return [...law.leaves.entries()].flatMap(([path,{outcome}])=>omitted.has(path)?[]:
   [{label:outcome.label,patch:Object.fromEntries(Object.entries(outcome.patch).filter(([slot])=>query.outputs.includes(slot)))}]);
}
export {prepareRegionalLaw,regionalConstraints,checkRegionalProjection};
