// Authored bounded-response doctrine; the native producer owns the event sorts
// and qualifies the state coordinates. Parsing a clause creates no new event,
// decision grant, continuous law, or observation.
import {cmp,parse,zero} from '../interruptible-hybrid/source.mjs';
function dense(s){
 if(!Array.isArray(s)||Object.keys(s).length!==s.length)return false;
 for(let i=0;i<s.length;i++)if(!Object.hasOwn(s,i))return false;
 return true;
}
const exact=(x,ks)=>x!==null&&typeof x==='object'&&!Array.isArray(x)&&
   Object.keys(x).length===ks.length&&ks.every(k=>Object.hasOwn(x,k));
export function readResponseClauses(sourceRules,width,selector,need){
 need(dense(sourceRules)&&sourceRules.length>0,'supply temporal clauses');
 const number=x=>{
   try{return parse(x);}catch(e){if(!(e instanceof TypeError))throw e;need(false,e.message);}
 };
 const result=sourceRules.map(r=>{
   need(exact(r,['id','trigger','response','window','whilePending'])&&typeof r.id==='string'&&r.id.length>0,
      'invalid triggered temporal clause');
   need(dense(r.window)&&r.window.length===2,'expected physical interval [minimum,maximum]');
   const [min,max]=r.window.map(number);
   need(cmp(min,zero)>=0&&cmp(max,min)>=0,'invalid closed response window');
   need(dense(r.whilePending),'expected qualified affine hold assertions');
   const safe=r.whilePending.map(h=>{
      need(exact(h,['a','b'])&&dense(h.a)&&h.a.length===width,'bad native trajectory halfspace');
      return {a:h.a.map(number),b:number(h.b)};
   });
   return {id:r.id,trigger:selector(r.trigger),response:selector(r.response),min,max,safe};
 });
 need(new Set(result.map(x=>x.id)).size===result.length,'duplicate temporal clause label');
 return result;
}
