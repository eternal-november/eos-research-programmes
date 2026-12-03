// A frontier is an antichain of sequences of actually delivered event
// vectors. It names where a retained execution may hand over, not any
// privileged predicate on the plant's internal state.
function deriveRetainedPrefix(delivery,image,frontier){
 const invalid=reason=>({status:"invalid-sketch-frontier",reason});
 const selection={links:new Map()};
 if(!Array.isArray(frontier)||!frontier.length)return invalid("declare a delivered-history cut");
 for(const history of frontier){
   if(!Array.isArray(history)||!history.length||!Array.from(history).every(vector=>
     Array.isArray(vector)&&Array.from(vector).every(event=>typeof event==="string")))
     return invalid("a cut is a nonempty sequence of delivered vectors");
   let s=selection;
   for(const vector of history){
     if(s.cut)return invalid("cut histories must be prefix-free");
     const label=JSON.stringify(vector);
     if(!s.links.has(label))s.links.set(label,{links:new Map()});
     s=s.links.get(label);
   }
   if(s.cut||s.links.size)return invalid("cut histories must be distinct and prefix-free");
   s.cut=true;
 }
 const fixed=new Map(), until=new Map(), beyond=new Map(), root={};
 const pending=[[delivery,selection,root,[]]];
 let serial=0, cutCount=0;
 for(const [d,s,point,history] of pending){
   if(s?.cut){
     cutCount++;
     const scan=[[d,history]];
     for(const [tail,h] of scan){
       if(!beyond.has(tail.pc))beyond.set(tail.pc,h);
       if(tail.next)for(const [label,child] of Object.entries(tail.next))scan.push([child,[...h,JSON.parse(label)]]);
     }
     point.cut=true;
     continue;
   }
   if(s&&[...s.links.keys()].some(label=>!d.next||!Object.hasOwn(d.next,label)))
     return invalid("declared cut was not admitted by the old checked execution");
   const row=image.rows[d.pc];
   fixed.set(d.pc,row);
   if(!until.has(d.pc))until.set(d.pc,history);
   point.id=serial++;point.pc=d.pc;point.row=row;point.next=new Map();
   if(d.next)for(const [label,child] of Object.entries(d.next)){
     const n={};point.next.set(label,n);pending.push([child,s?.links.get(label),n,[...history,JSON.parse(label)]]);
   }
 }
 if(cutCount!==frontier.length)return invalid("missing admitted cut");
 for(const [pc,earlier] of until){
   if(beyond.has(pc))return {status:"shared-row-crosses-sketch-cut",row:pc,retainedHistory:earlier,openHistory:beyond.get(pc)};
 }
 return {status:"derived",root,fixed};
}

function checkOpenPrefix(delivery,prefix,fixed){
 const cuts=[], pending=[[delivery,prefix,[]]];
 for(const [d,point,history] of pending){
   if(point.cut){
     const scan=[[d,history]];
     for(const [tail,h] of scan){
       if(fixed.has(tail.pc))return {status:"retained-prefix-alias",row:tail.pc,history:h};
       if(tail.next)for(const [label,child] of Object.entries(tail.next))scan.push([child,[...h,JSON.parse(label)]]);
     }
     cuts.push(history);
     continue;
   }
   if(d.pc!==point.pc||Boolean(d.done)!==(point.row.done===true))return {status:"retained-prefix-mismatch",history};
   if(d.next)for(const [label,child] of Object.entries(d.next)){
     const h=[...history,JSON.parse(label)];
     if(!point.next.has(label))return {status:"retained-prefix-mismatch",history:h};
     pending.push([child,point.next.get(label),h]);
   }
 }
 return {status:"checked",cuts};
}
export {deriveRetainedPrefix,checkOpenPrefix};
