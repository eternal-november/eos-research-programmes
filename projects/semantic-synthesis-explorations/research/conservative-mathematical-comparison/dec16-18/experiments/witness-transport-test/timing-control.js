const K=[[[0,1],[1,3]],[[0,3],[1,1]]],duration=[[3,1],[1,3],[1,1]],commit=1,deadline=4;
const cases=[['early',0,0,[0,1]],['early, renamed',0,1,[0,1]],['late',2,0,[0,1]],['late with fallback',2,0,[0,1,2]],['late with fallback, legacy modes protected',2,0,[0,1,2],[0,1]]];
const product=xs=>xs.reduce((a,x)=>a.flatMap(p=>x.map(v=>[...p,v])),[[]]);
for(const [name,reportTick,rename,available,protect] of cases){
 const viewed=K.map((_,w)=>reportTick<commit?'r'+(w^rename):'pending');
 const views=[...new Set(viewed)],scope=viewed.map(v=>views.indexOf(v));
 const M=available.filter(m=>!protect||protect.includes(m));
 const onTime=(m,z,t)=>t+duration[m][z]<=deadline;
 const full=product(views.map(()=>M)).filter(p=>K.every((law,w)=>law.every(([z,t])=>onTime(p[scope[w]],z,t))));
 const scores=K.map(law=>M.map(m=>law.filter(([z,t])=>onTime(m,z,t)).length));
 const wc=scores.map(s=>M.filter((_,i)=>s[i]===2));
 const cut=product(views.map((_,i)=>M.filter(m=>wc.every((set,w)=>scope[w]!==i||set.includes(m)))));
 if(JSON.stringify(full)!==JSON.stringify(cut))throw Error(name+' split/whole disagree');
 const decoded=full.map(p=>Object.fromEntries(views.map((v,i)=>[v,p[i]])));
 console.log(name+':'+JSON.stringify({numeratorsOutOf2:scores,decoded}));
}

