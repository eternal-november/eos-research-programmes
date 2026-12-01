"""Civil scoped replanning experiment: a one-shot contingent route offer."""
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
from local_rays import A,Z,R,SCENES,base,block,look,route,walls
from rebind import policy, Radio, wire

SHORT=(A,Z)
LONG=route((0,2))
assert len(LONG)-1==29

def register(c,can_defer):
    c.executescript("""
        CREATE TABLE authority(epoch INT NOT NULL, held INT NOT NULL, pending INT NOT NULL);
        INSERT INTO authority VALUES (1,0,0);
        CREATE TABLE prior_service(max_delay INT NOT NULL);
        CREATE TABLE rebind_effect(cut INT NOT NULL);
        CREATE TABLE decision(job TEXT PRIMARY KEY, epoch INT NOT NULL, path TEXT NOT NULL);
    """)
    with c:c.execute("INSERT INTO prior_service VALUES (?)",(int(can_defer),))

def rebind(c,t):
    with c:
        c.execute('BEGIN IMMEDIATE')
        epoch,held,pending=c.execute('SELECT * FROM authority').fetchone()
        assert epoch==1 and not pending
        if held:
            delay,=c.execute('SELECT max_delay FROM prior_service').fetchone()
            assert t==2 and t+delay>=3
            c.execute('UPDATE authority SET pending=?',(t,))
        else:
            c.execute('UPDATE authority SET epoch=2')
            c.execute('INSERT INTO rebind_effect VALUES (?)',(t,))

def choose(c,policy_name,scope,detour_allowed):
    """The effect owner consumes the offer once, not the caller's side knowledge."""
    with c:
        c.execute('BEGIN IMMEDIATE')
        epoch,held,pending=c.execute('SELECT * FROM authority').fetchone()
        assert held==pending==0
        delay,=c.execute('SELECT max_delay FROM prior_service').fetchone()
        hold_allowed=2+delay>=3
        if policy_name=='contingent':
            if epoch==scope and hold_allowed:p=SHORT
            elif detour_allowed:p=LONG
            else:return None
        else:
            # Matched ordinary direct rule, same conditional-action right
            # and current local epoch, no cross-actor or arrival oracle.
            by_epoch={scope:LONG,scope+1:LONG} if detour_allowed else {}
            if hold_allowed:by_epoch[scope]=SHORT
            p=by_epoch.get(epoch)
            if p is None:return None
        if p==SHORT:c.execute('UPDATE authority SET held=1')
        c.execute('INSERT INTO decision VALUES (?,?,?)',('survey',epoch,'fast' if p==SHORT else 'long'))
        return p

def clear(c):
    with c:
        c.execute('BEGIN IMMEDIATE')
        (held,queued)=c.execute('SELECT held,pending FROM authority').fetchone()
        assert held==1
        c.execute('UPDATE authority SET epoch=epoch+?, held=0,pending=0',(int(bool(queued)),))
        if queued:c.execute('INSERT INTO rebind_effect VALUES (3)')
        return bool(queued)

def run(db,timing,detour_allowed,hold_allowed,policy_name):
    with closing(sqlite3.connect(db)) as c, closing(sqlite3.connect(db)) as authority, policy() as actor, closing(Radio(6)) as radio:
        register(c,hold_allowed)
        start=wire(radio,'1.25','P','J',b'R')
        ans=actor('start',start,31,'sense')
        cuts=0
        while ans[0]=='read':
            d=ans[1]
            ans=actor('measured',d,look(0,d))
            cuts+=1
        assert cuts==2 and ans==['move',[list(A),list(Z)],1]
        if timing=='before':rebind(authority,2)
        # The preauthorized wrapper places only the scope and fixed contingent
        # detour offer at the effect owner; no reply from the rebind authority.
        p=choose(c,policy_name,ans[2],detour_allowed)
        if timing=='inside':rebind(authority,2)
        assert wire(radio,'4.5','Side','Far',b'D')=='44'
        arrival=None
        n=0
        if p:
            for u,v in zip(p,p[1:]):
                epoch,=c.execute('SELECT epoch FROM authority').fetchone()
                assert v in base[u] and not block(u,v,walls+SCENES[2 if epoch==2 else 0],R)
                n+=1
                if p==SHORT:assert clear(c)==(timing=='inside')
                if n==1 and timing=='after':rebind(authority,3)
            arrival=cuts+n
            assert arrival<=31 and wire(radio,str(8+arrival),'J','B',b'S')=='53'
        if timing=='after' and not p:rebind(authority,3)
        if not p:
            assert c.execute('SELECT COUNT(*) FROM decision').fetchone()==(0,)
        if timing!='never':assert c.execute('SELECT epoch,held,pending FROM authority').fetchone()==(2,0,0)
        active=tuple(c.execute('SELECT cut FROM rebind_effect'))
        expected=() if timing=='never' else ((3 if timing=='after' or (timing=='inside' and p==SHORT) else 2,),)
        assert active==expected
        return arrival,tuple(c.execute('SELECT * FROM decision')),active

def main():
    count=0
    for when,allow,hold in product(('never','before','inside','after'),(False,True),(False,True)):
        pair=[]
        for mode in ('contingent','direct'):
            with TemporaryDirectory() as d:pair.append(run(Path(d)/'local.sqlite',when,allow,hold,mode));count+=1
        assert pair[0]==pair[1]
        out=pair[0][0]
        assert out==(3 if hold and when!='before' else 31 if allow else None)
    print(count,'matched authority/decision executions: holding the affected footprint until local clearance makes a registered rebind safe during a fast branch')
    print('no remote rebind reply needed; prior local detour rights give (3,31), withdrawal leaves only the safety guard')
    print('no hold right means fast path not certified, even with a current read; same-interface direct control ties')
if __name__=='__main__':main()
