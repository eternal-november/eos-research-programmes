import {spawnSync} from "node:child_process";
import {fileURLToPath} from "node:url";

const bridge=fileURLToPath(new URL("./counter-oracle.py",import.meta.url));
const integer=n=>n<0n?"(- "+String(-n)+")":String(n);
const op=(name,...xs)=>"("+name+" "+xs.join(" ")+")";
const both=(...xs)=>xs.length>1?op("and",...xs):xs[0]??"true";
const either=(...xs)=>xs.length>1?op("or",...xs):xs[0]??"false";
const not=p=>op("not",p);
const eq=(x,y)=>op("=",x,y);
const le=(x,y)=>op("<=",x,y);
const some=(vars,p)=>vars.length?"(exists ("+vars.map(v=>"("+v+" Int)").join(" ")+") "+p+")":p;
const integerString=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x);
const numberString=x=>typeof x==="string"&&/^(0|[1-9][0-9]*)$/.test(x);
function counterOracle(max=500){
 let remaining=max;
 return (q,wanted=[])=>{
   if(--remaining<0||q.length>1000000)throw Error("Presburger query budget exhausted");
   if(!wanted.every(k=>/^w_[0-9]+$/.test(k)))throw Error("invalid model coordinates");
   const query="(set-option :timeout 3500)\n"+wanted.map(k=>"(declare-const "+k+" Int)").join("\n")+"\n(assert "+q+")";
   const r=spawnSync("python3",[bridge],{input:JSON.stringify({query,wanted}),encoding:"utf8",timeout:5000,maxBuffer:2**20});
   if(r.status!==0)throw Error("Presburger oracle unavailable or failed");
   const result=JSON.parse(r.stdout);
   if(result.status==="unsat")return null;
   if(result.status!=="sat")throw Error("Presburger oracle: "+result.status);
   if(wanted.length&&!wanted.every(k=>numberString(result.values?.[k])))
     throw Error("Presburger oracle did not return a natural witness");
   return wanted.map(k=>BigInt(result.values[k]));
 };
}
export {integer,op,both,either,not,eq,le,some,integerString,numberString,counterOracle};
