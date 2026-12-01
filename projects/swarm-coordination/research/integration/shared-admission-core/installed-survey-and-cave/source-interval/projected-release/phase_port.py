"""Closed simulated owner: every later change must go through this port."""
import json,sqlite3,sys
from fractions import Fraction as Q
from contextlib import closing
catalog=json.loads(sys.stdin.readline())
caps={k:set(v) for k,v in catalog['phases'].items()}
ends={k:Q(v) for k,v in catalog['requests'].items()}
resolution=Q('1/8')
with closing(sqlite3.connect('projection.sqlite')) as c:
 with c:
  c.executescript('''create table if not exists plant(id int primary key, actual text, now text, served int);
  create table if not exists claim(effect text primary key, finish text, done int);
  create table if not exists audit(op text, at text, arg text);''')
  c.execute('insert or ignore into plant values(0,?,"3",0)',(catalog['initial'],))
 def log(op,t,arg):c.execute('insert into audit values(?,?,?)',(op,str(t),arg))
 def release(mode,t,phase,claims,actual):
  if mode=='blanket':
   prev=max([u for _,u in claims],default=t-resolution) if actual!=phase else t-resolution
  elif mode=='checked':
   prev=max((u for e,u in claims if e not in caps[phase]),default=t-resolution)
  elif mode=='direct':
   # Enumerate every bounded source tick, not the compiled support maximum.
   for i in range(int((ends[phase]-t)/resolution)+1):
    s=t+i*resolution
    if all(u<s or e in caps[phase] for e,u in claims):return s
   return None
  else:raise AssertionError(mode)
  s=max(t,prev+resolution)
  return s if s<=ends[phase] else None
 def advance(t):
  row=c.execute("select at,arg from audit where op='plan' and not exists (select 1 from audit where op='apply')").fetchone()
  if row and Q(row[0])<=t:
   u,p=row
   c.execute('update plant set actual=?,served=1',(p,))
   log('apply',Q(u),p)
 def rpc(op,stamp,*data):
  t=Q(stamp)
  with c:
   c.execute('begin immediate')
   actual,last,served=c.execute('select actual,now,served from plant').fetchone()
   assert t>=Q(last)
   advance(t)
   actual,_,served=c.execute('select actual,now,served from plant').fetchone()
   c.execute('update plant set now=?',(str(t),))
   claims=tuple((e,Q(u)) for e,u in c.execute('select effect,finish from claim where not done'))
   if op=='admit':
    mode,rows=data
    assert not claims and not served
    f=tuple((e,Q(u)) for e,u in rows)
    assert len(f)==len({e for e,_ in f}) and all(u>t and e in caps[actual] for e,u in f)
    if any(release(mode,Q(catalog['book']),k,f,actual) is None for k in ends):
     log('refuse',t,mode);return False
    c.executemany('insert into claim values(?,?,0)',rows)
    log('admit',t,mode)
    return True
   if op=='request':
    (p,)=data
    assert p in ends and not served and t==Q(catalog['book'])
    assert not c.execute("select 1 from audit where op='plan'").fetchone()
    mode=c.execute("select arg from audit where op='admit'").fetchone()
    s=release(mode[0] if mode else 'direct',t,p,claims,actual)
    assert s is not None
    log('plan',s,p);advance(t)
    return str(s)
   if op=='effect':
    (e,)=data
    assert e in caps[actual]
    assert c.execute('update claim set done=1 where effect=? and finish=? and not done',(e,str(t))).rowcount==1
    log('effect',t,e)
    return actual
   if op=='read':return actual
   if op=='audit':return c.execute('select op,at,arg from audit order by rowid').fetchall()
   raise AssertionError(op)
 for line in sys.stdin:
  print(json.dumps(rpc(*json.loads(line))),flush=True)
