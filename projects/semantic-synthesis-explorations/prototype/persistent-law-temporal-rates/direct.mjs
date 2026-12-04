// Strongest simple independent baseline for the finite table grammar:
// enumerate all complete observation/memory tables (including don't-care
// entries) and run the original per-law verifiers, not the product search.
import {div,show} from '../interruptible-hybrid/source.mjs';
import {PROGRAM} from '../temporal-recurrent-maintenance/source.mjs';
import {inspectOriginal} from '../temporal-recurrent-maintenance/synthesis.mjs';
import {admitted,attempt,need,read,stable} from './source.mjs';

export function enumerateCommon(job,{limit=4096,evidence=null,...opts}={}){
 return attempt(()=>{
   need(Number.isSafeInteger(limit)&&limit>0,'invalid original enumeration limit');
   const m=read(job),scope=admitted(m,evidence,{original:true}),{M,maxMemory}=m.scopes.get(scope[0]).J.L;
   const alphabet=[['$entry',M.start]];
   const buckets=M.clock===null?1:Number(show(div(M.clock.period,M.clock.bucket)));
   if(!Number.isSafeInteger(buckets)||buckets<1||buckets>32)return {status:'direct-common-enumeration-unresolved'};
   for(const [label,r] of M.routes)if(r.owner==='client')
      for(let k=0;k<buckets;k++)alphabet.push([M.clock===null?label:label+'@'+k,r.grant]);
   const rows=[],keys=[];
   for(let memory=0;memory<maxMemory;memory++)for(const [view,menu] of alphabet)keys.push({memory,view,menu});
   const choice=keys.reduce((a,s)=>a*BigInt(s.menu.length)*BigInt(maxMemory),1n);
   if(choice>BigInt(limit))return {status:'direct-common-enumeration-unresolved',tablesRequired:String(choice)};
   const ids=new Map(keys.map(({memory,view},i)=>[stable([memory,view]),i]));
   let tested=0,unresolved=false,answer=null;
   function visit(i){
     if(i===keys.length){
        const program={format:PROGRAM,role:'client',initial:0,rows:structuredClone(rows)};
        ++tested;let blocked=false,open=false;
        for(const id of scope){
          const r=inspectOriginal(m.scopes.get(id).complete,program,opts);
          if(r.rate?.status==='original-rate-rejected'||r.temporal?.status==='original-temporal-duty-rejected'){blocked=true;break;}
          if(r.rate?.status!=='original-rate-verified'||r.temporal?.status!=='original-temporal-prefix-closure')open=true;
        }
        unresolved||=open&&!blocked;
        if(!blocked&&!open)answer=program;
        return answer!==null;
     }
     for(const act of keys[i].menu)for(let memory=0;memory<maxMemory;memory++){
        rows[i]={act,on:Object.fromEntries(alphabet.slice(1).map(([label])=>[label,ids.get(stable([memory,label]))]))};
        if(visit(i+1))return true;
     }
     return false;
   }
   if(visit(0))return {status:'direct-common-policy',program:answer,scope,tested};
   return {status:unresolved?'direct-common-enumeration-unresolved':'direct-no-common-policy',scope,tested};
 });
}
