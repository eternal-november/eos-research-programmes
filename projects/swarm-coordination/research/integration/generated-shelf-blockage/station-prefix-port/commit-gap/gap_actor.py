"""Source-specific prepared effect: the physical effect and its journal are distinct."""
import json,sqlite3,sys,os
from contextlib import closing
items=tuple(json.loads(sys.argv[1]))
style=sys.argv[2]
assert items and len(items)<=9 and len(set(items))==len(items)
with closing(sqlite3.connect('source.sqlite')) as db:
 with db:
  db.executescript("""create table if not exists receipt(p int primary key, cut int, actor text, old int, body text);
      create table if not exists grant_row(id int primary key,g int, anchor int, cut int);
      create table if not exists pending(id int primary key,g int,cut int,actor text,old int, body text);
      create table if not exists audit(seq int primary key,cut int, event text, body text);""")
  db.execute("insert or ignore into receipt values(0,0,'origin',0,'[]')")
  db.execute('insert or ignore into grant_row values(0,0,0,0)')
 def log(cut,event,data):
  db.execute('insert into audit(cut,event,body) values(?,?,?)',(cut,event,json.dumps(data)))
 def ask(op,cut,*args):
  with db:
   db.execute('begin immediate')
   p,last=db.execute('select p,cut from receipt order by p desc limit 1').fetchone()
   gen=db.execute('select g from grant_row').fetchone()[0]
   intent=db.execute('select g,cut,actor,old,body from pending').fetchone()
   assert cut>=last and (intent is None or cut>=intent[1])
   if op=='inspect':return [gen,p,list(intent) if intent else None]
   if op=='audit':
    return db.execute('select p,cut,actor,old,body from receipt order by p').fetchall(),db.execute('select cut,event,body from audit order by seq').fetchall()
   if op=='read':return [cut,p if intent is None else None]
   if op=='rotate':
    old,rank=args
    if intent is not None or gen!=old or p!=rank or p==len(items):return None
    db.execute('update grant_row set g=?,anchor=?,cut=?',(gen+1,p,cut))
    log(cut,'rotate',[gen+1,p])
    return [gen+1,p]
   if op=='stage':
    g,a,old,body=args
    assert g==gen and len(old)==p and tuple(old)==items[:p]
    assert body and tuple(body)==items[p:p+len(body)]
    if intent is not None:return False
    db.execute('insert into pending values(0,?,?,?,?,?)',(g,cut,a,p,json.dumps(body)))
    log(cut,'stage',[g,a,p,body]);return True
   if op=='cut-loss':
    assert intent is not None
    return None
   assert intent is not None
   g,issued,a,old,raw=intent;k=old+len(json.loads(raw))
   assert g==gen and old==p and k<=len(items)
   if op=='ack':
    assert list(args)==[g,a,p,json.loads(raw)] and cut==issued
    outcome='landed'
   else:
    assert op=='reconcile'
    cargo,end=args
    # None is an unavailable read; -1 is a complete authentic native
    # completion-registry read which reports this order not complete.
    if cargo is not None:
     before=cargo==list(items[:p])
     after=cargo==([] if k==len(items) else list(items[:k]))
    else:before=after=True
    if end is not None:
     before=before and end==-1
     after=after and end==(issued if k==len(items) else -1)
    if style=='literal':
     def same(expected,stamp):
      return (cargo is None or expected==cargo) and (end is None or stamp==end)
     reps=[(list(items[:p]),-1),([] if k==len(items) else list(items[:k]),issued if k==len(items) else -1)]
     direct=tuple(same(*r) for r in reps)
     assert (before,after)==direct
     before,after=direct
    if before==after: # two candidates or inconsistent evidence, no change
     log(cut,'hold',[cargo,end,before,after]);return None
    outcome='landed' if after else 'absent'
   if outcome=='landed':
    db.execute('insert into receipt values(?,?,?,?,?)',(k,issued,a,p,raw))
   db.execute('delete from pending')
   log(cut,outcome,[g,issued,a,p,k])
   return [outcome,k if outcome=='landed' else p]
 for line in sys.stdin:
  row=json.loads(line);v=ask(*row)
  if row[0]=='cut-loss':os._exit(19)
  print(json.dumps(v),flush=True)
