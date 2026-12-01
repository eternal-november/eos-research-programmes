"""Joined surface authority and receipt timing in a predeclared replay."""
from endpoint_authority import Port,g,ContextualPort,Duty,Outcome,Proof,export
from endpoint_authority import H,compile_image,play,Path,TemporaryDirectory,product,REFUGE,RELAY
from endpoint_authority import sqlite3, links, A

GRANTS=(183,185)  # ticks in eighths
RETURNS=(192,194)
NOTICE_DEADLINE=188
LIFE=10

def time(t):return str(t/8)

class Expiring(Port):
    def __init__(self,path,grant,case,competing=False):
        super().__init__(path,'split','fresh')
        self.grant,self.case,self.competing=grant,case,competing
        self.status=None
        with sqlite3.connect(path) as c:
            c.executescript("""
              drop trigger survey_guard;
              create table inst(k integer not null, lease_current integer);
              create table decision(k integer not null);
              create table installed_notice(b blob);
              create table old_message(b blob);
              create table relay_custody(b blob);
              create trigger survey_guard before insert on survey_close
              when not exists(select 1 from inst i, decision d, authority a, old_history h
                    where a.generation=i.lease_current and h.proof=new.proof and d.k between i.k and i.k+10)
              begin select raise(abort,'no live scope at effect');end;
            """)
    def context(self,cut):
        c=self.c
        gen,=c.execute('select generation from authority').fetchone()
        old=c.execute('select proof from old_history').fetchone()
        live=c.execute('select k from inst where lease_current=? and ? between k and k+10',(gen,cut)).fetchone()
        diag=c.execute('select ts from diagnostic').fetchone()
        duty=Duty('survey','new-surface-closure',194)
        p=Proof(duty.subject,duty.kind,(old[0],gen,cut)) if old and live else None
        table={'commit':{'qualified-local':Outcome(cut,True,int(8*diag[0]) if diag else None,p)}}
        return export((gen,old,live),duty,cut,32,('qualified-local',),table,g['Row'],
                      {'commit':('surface-authority',gen)})
    def halt(self,r,p,b,phase,cust,db,a):
        if not cust or p!=REFUGE:return False
        assert a=='M10' and self.copy in (b'\x11',b'\x12')
        es,groups=links(2,{'head':A,'issuer':(0,1),'p':RELAY,'j':p,'far':b,'g':(4,3)},cust)
        assert not any({'head','far'}<=items for items in groups)
        assert {('j','p'),('head','issuer'),('head','p')}<=set(es)
        copy=r.send(str(phase+4.1),'J','P',self.copy)[2]
        assert copy==self.copy
        with sqlite3.connect(self.actor) as c:
            c.execute("insert into relay_custody values (?)",(copy,))
        k=self.grant
        competing=None
        if self.competing:
            competing=r.send('22.5','J','P',b'D')[2];assert competing==b'D'
        inst=r.send(time(k),'C','A',b'2')[2]
        assert inst==b'2'
        with sqlite3.connect(self.actor) as c:
            c.execute("insert into inst values (?,2)",(k,))
            c.execute("insert into arm values (2,'C',?)",(k/8,))
            if competing:c.execute("insert into old_message values (?)",(competing,))
        if type(self.case)==int:
            at=self.case
        else:
            # A source-generated notice, not the original sender's delivery
            # attempt, and only after actual writer installation.
            n=k+1 if self.case!='late' else 189
            with sqlite3.connect(self.actor) as c:
                current,=c.execute('select k from inst').fetchone()
            evidence=r.send(time(n),'A','P',bytes([current-GRANTS[0]+64]),self.case=='lost')[2]
            seen=evidence if n<=NOTICE_DEADLINE else None
            if seen:
                with sqlite3.connect(self.actor) as c:
                    c.execute('insert into installed_notice values (?)',(seen,))
            at=(GRANTS[0]+seen[0]-64+9) if seen else RETURNS[0]
        arrival=r.send(time(at),'P','A',copy)[2]
        with sqlite3.connect(self.actor) as c:
            c.execute('insert into decision values (?)',(at,))
            if arrival:
                c.execute("insert into delivered values (?,'P')",(arrival[0],))
                c.execute('insert into old_history values (?)',(arrival[0],))
        result=ContextualPort(self,g['delta'],same_histories=lambda p,q:{'qualified-local'}).run(None,at)[:2]
        with sqlite3.connect(self.actor) as c:
            assert c.execute('select k from inst').fetchone()==(k,)
            assert c.execute('select b from relay_custody').fetchall()==[(copy,)]
            assert c.execute('select count(*) from diagnostic').fetchone()==(1,)
            assert c.execute('select b from old_message').fetchall()==([(b'D',)] if competing else [])
            assert c.execute('select proof from old_history').fetchall()==([(copy[0],)] if arrival else [])
            committed=bool(c.execute('select proof from survey_close').fetchone())
        gap=at-k
        assert bool(arrival)==(gap>8)
        assert committed==(8<gap<=LIFE)
        assert result==(('survey-closed','commit') if committed else ('pending',None))
        self.status=(k,at,bool(arrival),committed)
        return True


def main():
    names=(*RETURNS,191,193,'notice','late','lost')
    out={}
    with TemporaryDirectory() as w:
        img=compile_image(H,8,14,'paired-expiring-surface-scope')
        for i,(h,k,c,x) in enumerate(product(H,GRANTS,names,(False,True))):
            a=Expiring(Path(w)/f'{i}.sqlite',k,c,x)
            t,u,_,_=play(H,h,8,14,img,a)
            assert t<=8 and u<=14
            out[h,k,c,x]=a.status
    for h in H:
        for x in (False,True):
            assert all(out[h,k,a,x][3] for k,a in zip(GRANTS,RETURNS))
            assert not any(out[h,k,a,x][3] for k,a in zip(GRANTS,reversed(RETURNS)))
            assert not any(all(out[h,k,a,x][3] for k in GRANTS) for a in RETURNS)
        assert out[h,183,191,False][2:]==(False,False)
        assert out[h,183,193,False][2:]==(True,True)
        for k,a in zip(GRANTS,RETURNS):
            assert out[h,k,'notice',False]==(k,a,True,True)
        for c in ('late','lost'):
            assert all(out[h,k,c,False][1]==RETURNS[0] for k in GRANTS)
        assert all(out[h,k,'notice',True][1]==RETURNS[0] for k in GRANTS)
    print(len(out),'native cases; identical timing marginals, opposite settlement for paired schedules')
    print('inclusive radio lower edge rejects; inclusive lease upper edge admits')
    print('timely installation notice restores both schedules unless old work already holds its receive slot')
if __name__=='__main__':main()
