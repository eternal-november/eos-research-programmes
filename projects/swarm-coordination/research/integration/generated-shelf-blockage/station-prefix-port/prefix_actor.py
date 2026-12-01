"""One ordered station's receipt journal. The plant's transfer callback is trusted."""
import json,sqlite3,sys,os
from contextlib import closing
n=tuple(f'item{i}' for i in range(9,0,-1))
with closing(sqlite3.connect('station-prefix.sqlite')) as db:
 with db:
  db.execute('create table if not exists commit_log(rank int primary key, cut int, actor text, old int, goods text)')
  db.execute("insert or ignore into commit_log values(0,0,'initial',0,'[]')")
  db.execute('create table if not exists authority(id int primary key, generation int, verified_rank int, tick int)')
  db.execute('insert or ignore into authority values(0,0,0,0)')
 def ask(op,cut,*a):
  if op=='grants':return db.execute('select generation,verified_rank,tick from authority').fetchone()
  if op=='audit':return db.execute('select rank,cut,actor,old,goods from commit_log order by rank').fetchall()
  with db:
   db.execute('begin immediate')
   p,t=db.execute('select rank,cut from commit_log order by rank desc limit 1').fetchone()
   assert cut>=t
   g=db.execute("select generation from authority").fetchone()[0]
   if op=='read':return [cut,p]
   if op=='historical':
    assert len(a)==1
    t=a[0]
    assert t<=cut
    return [t,db.execute('select max(rank) from commit_log where cut<=?',(t,)).fetchone()[0]]
   if op=='rotate':
    old,claimed=a
    if (g,p)!=(old,claimed) or p>=9:return None
    db.execute('update authority set generation=?,verified_rank=?,tick=? where id=0',(g+1,p,cut))
    return [g+1,p]
   if op=='authorize':
    gen,old,goods=a
    return (g==gen and tuple(old)==n[:p] and len(old)==p and
            bool(goods) and tuple(goods)==n[p:p+len(goods)])
   assert op in ('land','land-and-exit') 
   gen,actor,old,actual=a
   assert gen==g
   assert len(old)==p and tuple(old)==n[:p]
   k=p+len(actual);assert p<k<=9 and tuple(actual)==n[p:k]
   db.execute('insert into commit_log values(?,?,?,?,?)',(k,cut,actor,p,json.dumps(actual)))
   return k
 for line in sys.stdin:
  row=json.loads(line)
  ans=ask(*row)
  if row[0]=='land-and-exit':os._exit(17)
  print(json.dumps(ans),flush=True)
