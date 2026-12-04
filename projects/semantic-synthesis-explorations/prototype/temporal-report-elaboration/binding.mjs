// Proofs cover every candidate label at every partial occurrence. The
// original-source witness checker never invokes proposal generation.
import {context,derivedAtlas,originalAtlas,exact,obj,own,need,result,stable,digest,TIMED} from './atlas.mjs';
const FORMAT='native-report-completion-witness/v1',yes='member';
const refs=['trigger','response'],ordered=x=>[...x].sort();
const match=(q,s)=>Object.entries(q).every(([k,v])=>s[k]===v);
const same=(x,y)=>stable(x)===stable(y);
function requests(C){
 need(Array.isArray(C.clauses)&&C.clauses.length&&Object.keys(C.clauses).length===C.clauses.length,
     'supply ordered native response clauses');
 const q=[];
 for(const [i,clause] of C.clauses.entries())for(const field of refs){
    const s=clause?.[field],h=s?.label;if(!obj(h))continue;
    need(s.kind==='deliver'&&exact(h,['hole','from','recipient'])&&typeof h.hole==='string'&&
      /^[A-Za-z][A-Za-z0-9_-]{0,39}$/.test(h.hole)&&obj(h.from)&&['commit','guard','fire'].includes(h.from.kind)&&
      ['client','provider'].includes(h.recipient),'invalid scoped delivered-report omission');
    const role=C.mode===TIMED?'role':'owner';
    need(!own(s,role)||s[role]===h.recipient,'explicit recipient contradicts the same omission');
    const p=h.from;
    const allowed=p.kind==='guard'?['from','to',...(C.mode===TIMED?[]:['site'])]:
      p.kind==='fire'||C.mode===TIMED?['op']:['site','op','from','to'];
    const nativeOps=C.mode===TIMED?Object.keys(C.typed.j.operations):Object.keys(C.typed.ports);
    const sites=C.mode===TIMED?[]:C.typed.components.map(c=>c.id);
    const modes=C.mode===TIMED?Object.keys(C.typed.j.modes):C.typed.components.filter(c=>!p.site||c.id===p.site).flatMap(c=>Object.keys(c.modes));
    for(const [k,v] of Object.entries(p))if(k!=='kind'){
       need(allowed.includes(k)&&typeof v==='string'&&
         (k==='op'?nativeOps:k==='site'?sites:modes).includes(v),'unbound original producer selector');
    }
    q.push({id:stable([i,field]),i,field,...h});
 }
 need(q.length>0,'no explicit scoped report hole found');
 return q;
}
const producers=(atlas,l)=>atlas.ps.filter(p=>p.label===l);
function proposal(a,r,l){
 const d=a.rs.get(l);
 if(d.recipient!==r.recipient)return {why:'recipient'};
 if(!d.deliverable)return {why:'suppressed'};
 const ps=producers(a,l);
 if(!ps.length)return {why:'not-produced'};
 const bad=ps.find(p=>!match(r.from,p.meta));
 return bad?{why:'foreign-origin',origin:bad.path}:{why:yes,origins:ordered(ps.map(p=>p.path))};
}
function domains(rs,choices){
 const groups=new Map();
 for(const r of rs){
    const xs=choices.get(r.id);
    groups.set(r.hole,groups.has(r.hole)?groups.get(r.hole).filter(x=>xs.includes(x)):xs);
 }
 return groups;
}
function summarize(groups){
 const domains=Object.fromEntries([...groups].map(([h,labels])=>[h,ordered(labels)]));
 if([...groups.values()].some(xs=>!xs.length))return {status:'no-admissible-report-reference',domains};
 if([...groups.values()].some(xs=>xs.length>1))return {status:'ambiguous-report-reference',domains};
 return {status:'forced-report-references',domains,assignments:Object.fromEntries([...groups].map(([h,ls])=>[h,ls[0]]))};
}
export function propose(job){
 return result(()=>{
   const C=context(job),rs=requests(C),a=derivedAtlas(C),labels=ordered(a.rs.keys());
   const rows=Object.fromEntries(rs.map(r=>[r.id,Object.fromEntries(labels.map(l=>[l,proposal(a,r,l)]))]));
   const certificate={format:FORMAT,scope:digest(job),rows};
   return {certificate,...summarize(domains(rs,new Map(rs.map(r=>[r.id,labels.filter(l=>rows[r.id][l].why===yes)]))))};
 });
}
function reconstruct(C,rs,assignments){
 const output=structuredClone(C.raw);
 const rules=C.mode===TIMED?output.clauses:output.native.mission.temporal.clauses;
 for(const r of rs)rules[r.i][r.field].label=assignments[r.hole];
 return output;
}
export function replay(job,certificate){
 return result(()=>{
   const C=context(job),rs=requests(C),a=originalAtlas(C),labels=ordered(a.rs.keys());
   need(exact(certificate,['format','scope','rows'])&&certificate.format===FORMAT&&certificate.scope===digest(job)&&
      exact(certificate.rows,rs.map(r=>r.id)),'stale or incomplete source-occurrence receipt');
   const accepted=new Map();
   for(const q of rs){
      const row=certificate.rows[q.id],winners=[];
      need(exact(row,labels),'certificate does not cover every original report channel');
      for(const l of labels){
         const proof=row[l],{recipient,deliverable}=a.rs.get(l);
         const ps=a.ps.filter(origin=>origin.label===l);
         const hasForeign=p=>Object.keys(q.from).some(k=>q.from[k]!==p.meta[k]);
         if(proof?.why===yes){
            need(exact(proof,['why','origins'])&&same(proof.origins,ordered(ps.map(p=>p.path)))&&
                recipient===q.recipient&&deliverable&&ps.length&&ps.every(p=>!hasForeign(p)),
                'member has missing, foreign, undeliverable, or wrong-recipient origin');
            winners.push(l);
         }else{
            const valid=proof?.why==='foreign-origin'?exact(proof,['why','origin'])&&ps.some(p=>p.path===proof.origin&&hasForeign(p)):
               exact(proof,['why'])&&(proof.why==='recipient'?recipient!==q.recipient:
                   proof.why==='suppressed'?!deliverable:proof.why==='not-produced'&&ps.length===0);
            need(valid,'exclusion is not justified by the original native source');
         }
      }
      accepted.set(q.id,winners);
   }
   const summary=summarize(domains(rs,accepted));
   return summary.status==='forced-report-references'?{...summary,completed:reconstruct(C,rs,summary.assignments)}:summary;
 },'invalid-report-elaboration-certificate');
}
// Simple independent reference solver: enumerate each whole simultaneous
// assignment (not producer proposal grouping) and check it pointwise.
export function enumerateOriginal(job,{limit=50_000}={}){
 return result(()=>{
   const C=context(job),rs=requests(C),a=originalAtlas(C),hs=[...new Set(rs.map(q=>q.hole))],labels=ordered(a.rs.keys());
   const answers=[];let visited=0;
   function loop(i,x){
      if(++visited>limit)return false;
      if(i<hs.length){for(const l of labels)if(!loop(i+1,{...x,[hs[i]]:l}))return false;return true;}
      const pass=rs.every(q=>{
          const l=x[q.hole],r=a.rs.get(l),ps=a.ps.filter(p=>p.label===l);
          return r?.recipient===q.recipient&&r.deliverable&&ps.length>0&&
             ps.every(p=>Object.entries(q.from).every(([k,v])=>p.meta[k]===v));
      });
      if(pass)answers.push(x);return true;
   }
   return loop(0,{})?{status:'original-reference-completions',answers}:{status:'original-reference-enumeration-unresolved'};
 });
}
