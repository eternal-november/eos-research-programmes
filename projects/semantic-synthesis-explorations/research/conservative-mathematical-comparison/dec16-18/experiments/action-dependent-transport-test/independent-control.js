const laws=[[[0,1],[1,3]],[[0,3],[1,1]]],cost=[[3,1],[1,3]],old=[0,1],modes=[0,1],deadline=4,commit=1;
const cases=[['default',0,[0,1],0],['retime only',2,[0,1],0],['normalize law only',0,[1,1],0],['retime + normalize law',2,[1,1],0],['rename observation only',0,[0,1],1],['swap laws only',0,[1,0],0],['rename + swap laws',0,[1,0],1]];
const product=xs=>xs.reduce((a,x)=>a.flatMap(p=>x.map(v=>[...p,v])),[[]]);
for(const [name,reportTick,lawIDs,rename] of cases){
 const delivered=lawIDs.map((_,w)=>reportTick<commit?'r'+(w^rename):'pending');
 const views=[...new Set(delivered)],scope=delivered.map(v=>views.indexOf(v)),atoms=lawIDs.map(i=>laws[i]);
 const success=(m,z,t)=>t+cost[m][z]<=deadline;
 const evalPolicy=p=>Math.min(...atoms.map((a,w)=>a.filter(([z,t])=>success(p[scope[w]],z,t)).length));
 const full=product(views.map(()=>modes)),max=Math.max(...full.map(evalPolicy)),optimal=full.filter(p=>evalPolicy(p)===max);
 const scores=atoms.map(a=>modes.map(m=>a.filter(([z,t])=>success(m,z,t)).length));
 const cutOpt=Math.min(...views.map((_,i)=>Math.max(...modes.map(m=>Math.min(...scores.filter((_,w)=>scope[w]===i).map(s=>s[m]))))));
 const cutPolicies=product(views.map((_,i)=>modes.filter(m=>scores.every((s,w)=>scope[w]!==i||s[m]>=cutOpt))));
 if(max!==cutOpt||JSON.stringify(optimal)!==JSON.stringify(cutPolicies))throw Error(name);
 const oldCodeNumerator=reportTick<commit?evalPolicy(views.map(v=>Number(v[1]))):null;
 const protectedModeVectorRealizable=views.every((_,i)=>new Set(old.filter((_,w)=>scope[w]===i)).size===1);
 const protectedIfAdmissibleNumerator=protectedModeVectorRealizable?Math.min(...scores.map((s,w)=>s[old[w]])):null;
 console.log(name+':'+JSON.stringify({max,profiles:scores,optimal:optimal.map(p=>Object.fromEntries(views.map((v,i)=>[v,p[i]]))),oldCodeNumerator,protectedModeVectorRealizable,protectedIfAdmissibleNumerator}));
}

