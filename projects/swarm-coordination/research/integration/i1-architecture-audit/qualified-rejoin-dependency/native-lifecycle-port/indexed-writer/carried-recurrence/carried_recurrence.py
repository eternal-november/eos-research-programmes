"""Paired no-reset replay: empty scope is not a permission or a debt receipt."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json,sqlite3
from audit import CachedAccount, Projection, flat_delta, account_keys
from compare import ModeBench
from recurrent_projection import BoundedProjection, BoundedCache

BANK='Bank1'
PART='Duty1:7'
ALPH='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_-'

def token(i):
    # 3 characters, including leading zeros. Never silently wrap epochs.
    assert 0<=i<64**3
    return ''.join(ALPH[(i//64**exp)%64] for exp in (2,1,0))

def code(epoch):
    return 'G'+token(epoch)

def old_payload(i):
    return 'R'+token(i)

class Engine:
    def __init__(self,n,mode,db):
        self.n,self.mode=n,mode
        self.native=ModeBench(n,indexed=mode!='stock')
        self.last=self.native.snap()
        self.stat=Counter(snapshot_seed=self.native.snapshot_rows)
        self.audit=True
        self.p=(Projection if mode=='stock' else BoundedProjection)(*self.last,seed=self.native.fence)
        self.cache=(CachedAccount if mode=='stock' else BoundedCache)(self.p)
        self.far=self.cache.value('Far')
        self.peak=0
        self.db=sqlite3.connect(db)
        self.db.executescript('create table pending (job int primary key, raw text not null);')
        self.history=[]  # evaluation transcript, NOT production state.
        self.peak_pending=0
        self.pending_limit=2
        self.index_seed=(0 if mode=='stock' else int(self.native.call('indexcost')[-1]))
    def op(self,cmd):
        step=self.native.op(cmd)
        affected=self.p.admit(step)
        self.cache.invalidate(self.p.affected)
        assert self.cache.value('Far') is self.far
        self.stat.update(rows=step.row_scans, clients=step.client_scans, mutations=len(step.events))
        if cmd.startswith(('bind ','on ','off ')):
            _,writes,keys,cells,size=self.native.call('indexcost')
            self.stat.update(index_writes=int(writes),index_cells=int(cells))
            if self.audit:
                assert int(size)==sum(map(len,self.p.rows.values()))
        if cmd.startswith('flush '):
            # Source iterates team to supply EVERY pose to the native frame.
            # This is the exact count for the loop, not measured CPU time.
            self.stat.update(full_pose_visits=len(self.p.active),
                             accepted_bytes=sum(len(body) for _,_,body in step.receipts))
        if self.audit:
            current=self.native.snap()
            assert current==(self.p.rows,self.p.active)
            changed=flat_delta(self.last,current)
            assert affected==changed
            affected_accounts=account_keys(self.last,current,changed)|{
              a for a in self.last[1].keys()|current[1].keys()
              if self.last[1].get(a)!=current[1].get(a)}
            assert self.p.affected==affected_accounts
            self.last=current
        assert not (step.wiped or step.queue_wiped)
        self.peak=max(self.peak,len(self.p.reversed))
        self.history.append((cmd,step.gen,step.events,step.receipts,tuple(sorted(affected))))
        return step.receipts
    def receive(self,t,source,endpoint,word,dst):
        self.op(f'queue {source} {endpoint} {word}')
        got=self.op(f'flush {t}')
        assert got==((dst,endpoint,word),)
        return got[0][2]
    def scope(self):
        d,=self.p.target(PART)
        assert self.cache.value(d[0])[0]==d[1]
        return d
    def qualified_grant(self,t,issuer='P'):
        owner,epoch=self.scope()
        return owner,self.receive(t,issuer,'Duty1',code(epoch),owner)
    def exact(self,i,t):
        # A real receipt of the old work, not merely a publication attempt.
        body=self.receive(t,'P','Duty1',old_payload(i),BANK)
        retained=self.receive(t+.0625,BANK,'Archive',body,'J')
        assert retained==old_payload(i)
        with self.db:
            self.db.execute('insert into pending values (?,?)',(i,retained))
        open_count=self.db.execute('select count(*) from pending').fetchone()[0]
        assert self.pending_limit is None or open_count<=self.pending_limit
        self.peak_pending=max(self.peak_pending,open_count)
    def resume(self,i,proof,t,block_ack=False):
        owner,epoch=self.scope()
        if proof!=(owner,code(epoch)):
            assert self.db.execute('select 1 from pending where job=?',(i,)).fetchone()
            self.stat.update(stale_withheld=1)
            return False
        (word,)=self.db.execute('select raw from pending where job=?',(i,)).fetchone()
        assert word==old_payload(i)
        if block_ack:
            assert self.receive(t-.0625,'P','Archive','SIDE','J')=='SIDE'
        recv=self.receive(t,'J','Duty1',word,owner)
        assert recv==word
        # Before pruning the exact old result, J consumes an actual
        # acknowledgement from the party that just received it.
        if block_ack:
            self.op(f'queue {owner} Archive K{word[1:]}')
            assert self.op(f'flush {t+.0625}')==()
            assert self.native.ledger(owner)[0]==4
            assert self.db.execute('select raw from pending where job=?',(i,)).fetchone()==(word,)
            self.stat.update(unconfirmed=1)
            return True
        ack=self.receive(t+.0625,owner,'Archive','K'+word[1:],'J')
        assert ack=='K'+word[1:]
        with self.db:
            self.db.execute('delete from pending where job=?',(i,))
        self.stat.update(settled=1)
        return True
    def close(self):
        self.db.close()
        self.native.close()

def exercise(n,N,mode,home):
    e=Engine(n,mode,Path(home)/f'{mode}.sqlite')
    e.audit = mode=='indexed-audit'
    try:
        for i in range(N):
            base=9*i
            current=f'Fresh{i}'
            e.exact(i,base+.0625)
            old=e.qualified_grant(base+1.25)
            assert old[0]==BANK
            e.op(f'off {BANK}')
            e.op(f'bind {current} Duty1')
            assert not e.p.target(PART)
            e.op(f'on {current}')
            middle=e.qualified_grant(base+1.375,'Q')
            assert middle[0]==current
            e.op(f'off {current}')
            e.op(f'on {BANK}')
            e.op(f'bind {BANK} Duty1')
            assert e.scope()[0]==BANK
            # Same address, different current incarnation. The intermediate
            # real qualification cannot survive later reassignment either.
            assert not e.resume(i,old,base+1.5)
            assert not e.resume(i,middle,base+1.5)
            if i%2:
                carry=(i,old)
            else:
                # A previous odd round can settle on the returned boat
                # with current permission, not with its old Bank1 token.
                fresh=e.qualified_grant(base+2.625)
                if i:
                    assert not e.resume(i-1,carry[1],base+3.75)
                    assert e.resume(i-1,fresh,base+3.75)
                    e.stat.update(late_carried=1)
                    fresh=e.qualified_grant(base+4.875)
                    assert e.resume(i,fresh,base+6.0)
                else:
                    assert e.resume(i,fresh,base+3.75)
            side=e.receive(base+4.87575,'Q','Independent','D','Far')
            assert side=='D'
            assert len(e.p.active)==n+5
            # Every old address is physically absent and all native rows
            # have original shape, but jobs are independent of the index.
            assert len(e.p.rows)==n+2
            if mode!='stock':assert len(e.p.reversed)==n+2
        if N%2==0:
            invite=e.qualified_grant(N*9+.0625)
            assert e.resume(N-1,invite,N*9+1.1875)
            e.stat.update(late_carried=1)
        assert not e.db.execute('select 1 from pending').fetchone()
        assert e.stat['settled']==N and e.stat['late_carried']==N//2
        return e.history,dict(e.stat,peak_reverse=e.peak,
            final_reverse=len(e.p.reversed),cache_rebuilds=e.cache.built,
            independent=N, snapshots=e.native.snapshot_rows,
            index_seed=e.index_seed, reverse_pruned=getattr(e.p,'pruned',0),
            observer_target_reads=e.p.read, observer_event_edits=e.p.edits,
            peak_pending=e.peak_pending, live_cache=len(e.cache.stored))
    finally:e.close()

def main():
    for n,N in ((8,16),(64,16),(256,16),(8,128),(256,128)):
        with TemporaryDirectory() as d:
            x={m:exercise(n,N,m,d) for m in ('stock','indexed','indexed-audit')}
        assert x['stock'][0]==x['indexed'][0]==x['indexed-audit'][0]
        a,b,c=(x[m][1] for m in ('stock','indexed','indexed-audit'))
        assert a['peak_reverse']>=N+n+2 and b['peak_reverse']==n+2
        assert a['full_pose_visits']==b['full_pose_visits']
        assert a['observer_target_reads']==b['observer_target_reads']
        assert a['peak_pending']==b['peak_pending']==2
        print(json.dumps({'endpoints':n,'rounds':N,'stock':a,'indexed':b,
                          'full_audit_rows':c['snapshots']},sort_keys=True),flush=True)
if __name__=='__main__':main()
