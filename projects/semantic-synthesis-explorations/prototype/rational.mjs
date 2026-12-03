const gcd=(x,y)=>{x=x<0n?-x:x;while(y)[x,y]=[y,x%y];return x;};
const rational=(n,d)=>{if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return {n:n/g,d:d/g};};
const zero=Object.freeze({n:0n,d:1n}),one=Object.freeze({n:1n,d:1n});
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

const sub=(a,b)=>add(a,neg(b));
const div=(a,b)=>rational(a.n*b.d,a.d*b.n);
const cmp=(a,b)=>a.n*b.d-b.n*a.d;
const abs=a=>a.n<0n?neg(a):a;
const show=({n,d})=>d===1n?String(n):String(n)+"/"+String(d);
export {rational,zero,one,neg,add,mul,parseRat,exactFloat,sub,div,cmp,abs,show};
