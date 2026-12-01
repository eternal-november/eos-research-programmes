"""Role-local prepare and recover; physical interpretation is an installed book."""
from hashlib import sha256
from fractions import Fraction as Q
from contextlib import closing
import os,json,sqlite3,sys
from pathlib import Path
raw=sys.argv[1];style=sys.argv[2]
book=json.loads(raw)
role=book['role'];done=book['done'];width=book['arity']
assert style in ('scoped','literal','unchecked','serial','instant')
sha=sha256(raw.encode()).hexdigest()
code=sha256(Path(__file__).read_bytes()).hexdigest()
edges={}
for p,k,b,v,w in book['steps']:
 assert type(p) is type(k) is int and 0<=p<k<=done and len(v)==len(w)==width
 key=(p,json.dumps(b,sort_keys=True))
 assert key not in edges
 edges[key]=(k,v,w)
def terms(seq,cut):
 return [cut if x=={'slot':'issue'} else x for x in seq]
with closing(sqlite3.connect('source.sqlite')) as db:
 with db:
  db.executescript("""create table if not exists installed(id int primary key, role text, book text, code text, method text);
      create table if not exists receipt(p int primary key, cut text, actor text, old int, body text);
      create table if not exists grant_row(id int primary key,g int,anchor int,cut text);
      create table if not exists pending(id int primary key,g int,cut text,actor text,old int,body text);
      create table if not exists fellow(job text primary key, slot text unique, body text, paid int);
      create table if not exists revision(id int primary key, rev int, fallback text, outcomes text, receipt text);
      create table if not exists audit(seq int primary key,cut text,event text,body text);""")
  install=(role,sha,code,style)
  db.execute('insert or ignore into installed values(0,?,?,?,?)',install)
  assert db.execute('select role,book,code,method from installed').fetchone()==install
  db.execute("insert or ignore into receipt values(0,'0','origin',0,'[]')")
  db.execute("insert or ignore into grant_row values(0,0,0,'0')")
  if 'amendment' in book:
   db.execute('insert or ignore into revision values(0,0,?,?,NULL)',
              (book['fellow']['fallback'],json.dumps(book['fellow']['outcomes'])))
 # The earlier native warehouse driver emits integer cuts, while other
 # profiles use exact fractional clocks. Both use ordered text on disk.
 def wire(t):
  return int(t) if book['clock']=='integer' else str(Q(t))
 def rows(typ):
  if typ=='receipt':
   return [[p,wire(t),a,b,c] for p,t,a,b,c in db.execute('select p,cut,actor,old,body from receipt order by p')]
  return [[wire(t),e,b] for t,e,b in db.execute('select cut,event,body from audit order by seq')]
 def log(cut,event,data):
  db.execute('insert into audit(cut,event,body) values(?,?,?)',(str(cut),event,json.dumps(data)))
 def ask(op,cut,*args):
  with db:
   db.execute('begin immediate')
   p,last=db.execute('select p,cut from receipt order by p desc limit 1').fetchone()
   gen=db.execute('select g from grant_row').fetchone()[0]
   old=db.execute('select g,cut,actor,old,body from pending').fetchone()
   intent=[old[0],wire(old[1]),*old[2:]] if old else None
   assert Q(cut)>=Q(last) and (intent is None or Q(cut)>=Q(intent[1]))
   policy=book.get('fellow')
   fall=policy['fallback'] if policy else None
   outcomes=policy['outcomes'] if policy else []
   if 'amendment' in book:
    rev,fall,declared,token=db.execute('select rev,fallback,outcomes,receipt from revision').fetchone()
    outcomes=json.loads(declared)
   if op=='revision':
    return [rev,fall,outcomes,token]
   if op=='amend':
    expected,authority,wire_tag,candidate,arrived=args
    cfg=book['amendment']
    if (expected!=rev or authority!=cfg['source'] or wire_tag!=cfg['wire'] or
        candidate not in cfg['options'] or rev!=0 or intent is None or gen!=0):
     log(cut,'amend-refused',[candidate,'scope']);return None
    if candidate!=policy['fallback']:
     if arrived is None or Q(arrived)>Q(cut) or Q(cfg['aux_use'])-Q(arrived)<=1:
      log(cut,'amend-refused',[candidate,'no-through-certificate']);return None
    taken={row[0] for row in db.execute('select slot from fellow')}
    # Check actual already-reserved companion space. An omitted grant
    # receipt is distinct from a certified usable different slot.
    if style=='literal':
     possible=any(all(y not in taken for y in support) for support in [[candidate]])
    else:
     possible=candidate not in taken
    if not possible and style!='unchecked':
     log(cut,'amend-refused',[candidate,'older-duty']);return None
    result=[rev+1,candidate,['absent','landed'],cfg['permit']]
    db.execute('update revision set rev=?,fallback=?,outcomes=?,receipt=? where id=0',
               (result[0],result[1],json.dumps(result[2]),result[3]))
    log(cut,'amend-admitted',result)
    return result
   if op=='identity':return install
   if op=='inspect':return [gen,p,intent]
   if op=='audit':return [rows('receipt'),rows('audit')]
   if op=='read':return [cut,p if intent is None else None]
   if op=='rotate':
    if tuple(args)!=(gen,p) or intent is not None or p==done:return None
    db.execute('update grant_row set g=?,anchor=?,cut=? where id=0',(gen+1,p,str(cut)))
    log(cut,'rotate',[gen+1,p])
    return [gen+1,p]
   if op=='stage':
    g,a,expected,b=args
    if intent is not None:return False
    assert g==gen and (len(expected) if type(expected) is list else expected)==p
    rep=json.dumps(b,sort_keys=True)
    assert (p,rep) in edges
    if 'fellow' in book and gen>0:
     if db.execute('select count(*) from fellow where slot=?',(fall,)).fetchone()!=(0,):
      log(cut,'old-no-slot',[g,a,p]);return False
    if type(expected) is list:assert expected==edges[p,rep][1][0]
    db.execute('insert into pending values(0,?,?,?,?,?)',(g,str(cut),a,p,rep))
    log(cut,'stage',[g,a,p,b]);return True
   if op=='offer':
    job,offered,frame=args
    policy=book['fellow']
    assert job==policy['job'] and frame==policy['body']
    assert offered in policy['offers']
    slot=policy['offers'][offered]
    # These are physical receive ledger/custody slots, not job labels.
    # An absent effect does not retire the older duty. Its backup
    # footprint remains protected even between two prepared attempts.
    if intent is not None:
     current=set(policy['active']) if gen==0 else {fall}
     futures=policy['residual'] if gen==0 else [[[fall]]]
     if gen==0 and 'amendment' in book:
      futures=[[[fall]],[[]]] if 'absent' in outcomes else [[[]]]
    elif p==done:
     current=set(policy['active']) if gen==0 else {fall}
     futures=[[[]]]
    else:
     last_event=db.execute("select event from audit where event in ('absent','landed') order by seq desc limit 1").fetchone()
     assert last_event==('absent',)
     current=set()
     futures=[[[fall]]]
    used={v[0] for v in db.execute('select slot from fellow')}
    floor=slot not in current|used
    if style=='serial':ok=floor and p==done
    elif style=='instant':ok=floor
    elif style=='literal':
     ok=floor and all(any(not (set(x)&(used|{slot})) for x in world) for world in futures)
    else:
     blocked=used|{slot}
     ok=floor and not any(all(blocked.intersection(x) for x in world) for world in futures)
    log(cut,'fellow-admit' if ok else 'fellow-hold',[job,slot])
    if not ok:return None
    db.execute('insert into fellow values(?,?,?,0)',(job,slot,json.dumps(frame)))
    return slot
   if op=='fellow-ack':
    job,slot,frame=args
    assert db.execute('update fellow set paid=1 where job=? and slot=? and body=? and not paid',
                      (job,slot,json.dumps(frame))).rowcount==1
    log(cut,'fellow-settled',[job,slot])
    return True
   if op=='fellow-audit':return db.execute('select job,slot,body,paid from fellow order by job').fetchall()
   if op=='cut-loss':
    assert intent is not None
    return None
   assert intent is not None
   g,issued,a,base,body=intent
   k,bef,aft=edges[(p,body)]
   assert (g,base)==(gen,p)
   if op=='ack':
    assert cut==issued and list(args)==[g,a,p,json.loads(body)]
    verdict='landed'
   else:
    assert op=='reconcile' and len(args)==width
    candidates=(terms(bef,issued),terms(aft,issued))
    if style=='literal':
     matches=tuple(all(v is None or v==r or r=={'field':'ignored'}
                         for v,r in zip(args,c)) for c in candidates)
    else:
     masks=[0,0]
     for i,v in enumerate(args):
      if v is not None:
       for j,x in enumerate(candidates):
        if x[i]!=v and x[i]!={'field':'ignored'}:masks[j]|=1<<i
     matches=tuple(x==0 for x in masks)
    before,after=matches
    if before==after:
     log(cut,'hold',[*args,before,after]);return None
    verdict='landed' if after else 'absent'
    if 'fellow' in book and verdict not in outcomes:
     log(cut,'hold-outside-book',[verdict]);return None
   if verdict=='landed':
    db.execute('insert into receipt values(?,?,?,?,?)',(k,str(issued),a,p,body))
   db.execute('delete from pending where id=0')
   log(cut,verdict,[g,issued,a,p,k])
   return [verdict,k if verdict=='landed' else p]
 for line in sys.stdin:
  row=json.loads(line)
  command=['amend',*row[1:]] if row[0]=='amend-and-exit' else row
  result=ask(*command)
  if row[0]=='cut-loss':os._exit(19)
  if row[0]=='amend-and-exit':assert result is not None;os._exit(21)
  print(json.dumps(result),flush=True)
