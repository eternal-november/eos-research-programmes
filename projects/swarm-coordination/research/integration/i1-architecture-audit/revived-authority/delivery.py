"""Native callbacks on the declared schedule, mapped to exact commands."""
from subprocess import run
from pathlib import Path
from functools import lru_cache

TOKENS={'P:a0':(10,0,0),'P:b1':(11,1,1),'Q:a2':(10,2,2)}
def query(events,cap=8):
    body=f'{cap} {len(events)} '+' '.join(f'{t} {link} {src} {msg}' for t,link,src,msg in events)+'\n'
    r=run([str(Path(__file__).resolve().with_name('wire'))],
          input=body,text=True,capture_output=True,check=True)
    replies=r.stdout.split()
    assert len(replies)==len(events)
    return dict(zip((e[0] for e in events),replies))

@lru_cache(None)
def dispatch(second,stale,cap=8):
    events=[(2,1,'Q','s0')]
    if second:events.append((3,0,'P','b1'))
    if stale:events.append((4,1,'P','a0'))
    who,token=('Q','a2') if second else ('P','b1')
    events.extend([(5,1,who,token),(6,1,who,token)])
    return query(events,cap)
