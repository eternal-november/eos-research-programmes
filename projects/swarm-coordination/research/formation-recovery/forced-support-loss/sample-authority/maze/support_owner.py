"""Each local owner observes only delivered input and its own clock."""
from contextlib import closing
from fractions import Fraction as Q
import sqlite3,json,sys,os
ROLE=sys.argv[1]
assert ROLE in ('host','spare','surveyor')
with closing(sqlite3.connect('role.sqlite')) as c:
    c.executescript("""create table if not exists recorded(k text primary key,value text not null);
       create table if not exists effects(k text primary key,time text not null);""")
    def remember(k,v):
        c.execute("insert or ignore into recorded values(?,?)",(k,v))
        assert read(k)==v
    def read(k):
        got=c.execute("select value from recorded where k=?",(k,)).fetchone()
        return got[0] if got else None
    def effect(k,t):
        c.execute("insert into effects values(?,?)",(k,str(t)))
    def last(k):
        got=c.execute("select time from effects where k=?",(k,)).fetchone()
        return Q(got[0]) if got else None
    def run(xs):
        op,*a=xs
        if op=='audit':
            return tuple(tuple(c.execute(f'select * from {t} order by k')) for t in ('recorded','effects'))
        if ROLE=='host':
            if op=='sample' and a==['Surface2','4402']:
                remember('sample','4402')
                return '4102'
            if op=='replay-sample':
                assert not a
                return '4102' if read('sample')=='4402' else None
            if op=='survey' and a==['P','4d02']:
                remember('survey','4d02')
                return True
            return None
        if ROLE=='spare':
            if op=='depart':
                now,u,msg=a
                if (u,msg)!=('B','4102') or last('start') is not None:
                    return False
                remember('host-confirmed','4102')
                effect('start',Q(now))
                return True
            if op=='dock':
                start=last('start')
                if start is None or Q(a[0])<start+1 or last('docked') is not None:
                    return None
                effect('docked',Q(a[0]))
                return '5202'
        if ROLE=='surveyor' and op=='ready':
            now,u,msg=a
            if (u,msg)==('Surface2','5202'):
                remember('current-bridge','5202')
                effect('qualified',Q(now))
                return True
            return False
        raise ValueError((ROLE,op))
    for line in sys.stdin:
        event=json.loads(line)
        if event==['crash']:
            assert ROLE=='host'
            os._exit(81)
        with c:
            ans=run(event)
        print(json.dumps(ans),flush=True)
