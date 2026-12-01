"""Recipient-local causal-cut process, with transaction-boundary crash probes."""
import json,os,sqlite3,sys
from pathlib import Path
from subprocess import Popen,PIPE
from incremental import Event, Index, whole

def event_raw(e):
    return [e.src,e.seq,e.key,e.old,e.new,e.deps]

class Cut:
    def __init__(self,location,base,owners,mode):
        self.location=Path(location).resolve()
        self.args=[sys.executable,str(Path(__file__).resolve()),str(self.location),
                   json.dumps(base),json.dumps(owners),mode]
        self.child=None
        self.go()
    def go(self):
        self.child=Popen(self.args,stdin=PIPE,stdout=PIPE,text=True)
        assert json.loads(self.child.stdout.readline())=='ready'
    def offer(self,events=(),value=None,phase='normal'):
        print(json.dumps([list(map(event_raw,events)),value,phase]),file=self.child.stdin,flush=True)
        line=self.child.stdout.readline()
        if phase!='normal':
            assert not line and self.child.wait(timeout=4)==(74 if phase=='before' else 75)
            self.child.stdin.close();self.child.stdout.close()
            self.go()
            return
        assert line
        return json.loads(line)
    def snapshot(self):
        return self.offer()
    def close(self):
        if self.child is None:return
        self.child.stdin.close()
        assert self.child.wait(timeout=4)==0
        self.child.stdout.close();self.child=None

def worker(db,base,owners,mode):
    c=sqlite3.connect(db)
    c.execute('pragma journal_mode=wal')
    c.execute('pragma synchronous=full')
    c.execute('create table if not exists inbox(seq integer primary key, records text not null, datum text)')
    state=Index(base,owners) if mode=='index' else None
    allrecords=[];datum=None
    def consume(raw,new):
        nonlocal datum
        rs=[Event.from_raw(x) for x in raw]
        if state is not None:
            for r in rs:state.add(r)
        else:
            allrecords.extend(rs)
        if new is not None:datum=new
    for raw,new in c.execute('select records,datum from inbox order by seq'):
        consume(json.loads(raw),new)
    print(json.dumps('ready'),flush=True)
    for line in sys.stdin:
        records,value,phase=json.loads(line)
        assert phase in ('normal','before','after')
        if records or value is not None:
            c.execute('begin immediate')
            c.execute('insert into inbox(records,datum) values (?,?)',(json.dumps(records),value))
            if phase=='before':os._exit(74)
            c.commit()
            if phase=='after':os._exit(75)
            consume(records,value)
        else:
            assert phase=='normal'
        if state is None:
            forward,closed,_=whole(allrecords,base)
        else:
            forward,closed=state.forward,set(state.records)-set(state.missing)
        print(json.dumps([forward,sorted(closed),datum]),flush=True)
    c.close()

if __name__=='__main__':
    w,b,o,m=sys.argv[1:]
    worker(w,json.loads(b),json.loads(o),m)
