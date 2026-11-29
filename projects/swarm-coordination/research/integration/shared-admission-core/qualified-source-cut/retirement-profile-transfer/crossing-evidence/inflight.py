"""What retirement can preserve depends where the stale wire attempt is stopped."""
from pathlib import Path
from subprocess import run
from itertools import product
import replay

def main():
    specs=[]
    for cap,where,block,order in product(range(6,11),('before_filter','after_filter','none'),
                                         (False,True),('work_first','stale_first')):
        events=[(0,1,'Q','xx')]  # exact old archive already produced, still owed
        if where=='after_filter':
            events.append((1 if order=='stale_first' else 3,1,'P','0v'))
        events.extend([(2,1,'Q','dd'),(3 if order=='stale_first' else 2,1,'P','1v' if block else '1m')])
        # Tie at a slot uses the declared enqueue ordering; preserve the
        # maintenance before the current optional evidence in that tie.
        events=sorted(events,key=lambda e:e[0])
        specs.append((cap,where,block,order,events))
    lines=''.join(f'{cap} {len(events)} '+' '.join(' '.join(map(str,e)) for e in events)+'\n'
                  for cap,_,_,_,events in specs)
    exe=Path(__file__).resolve().with_name('transport')
    out=run([str(exe)],input=lines,text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(out)==len(specs)
    counts=[0]*4
    for (cap,where,block,order,events),line in zip(specs,out):
        received=line.split()
        early='P:1v' in received
        assert not early or block
        assert replay.worker(block,16 if early else 17)
        assert 'Q:xx' in received and 'Q:dd' in received
        stale_spent='P:0v' in received
        # At cap 6 or 7, an obsolete frame already received at tick 1
        # leaves enough for both obligations but not the current evidence.
        predicted_early=block and not (where=='after_filter' and order=='stale_first' and cap<8)
        assert early==predicted_early
        if where=='after_filter' and order=='stale_first' and cap<8:
            assert stale_spent and 'P:1m' not in received and 'P:1v' not in received
            counts[0]+=1
        if where=='before_filter':counts[1]+=1
        if early:counts[2]+=1
        counts[3]+=1
    print('in-flight cases:',counts[3],'early service:',counts[2])
    print('stale debit blocked current evidence:',counts[0],'pre-filter cases:',counts[1])
    print('rejecting obsolete identity at callback did not refund its wire charge')
if __name__=='__main__':main()
