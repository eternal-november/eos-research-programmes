"""One checked post-send continuation for two supported clock/lag laws."""
from native_delayed_binding import *
from frozen_family import ep,serve
from dataclasses import dataclass,replace
import json

ALL=tuple((j,e,d,bind,drop) for j,s in enumerate(SUPPORTS)
          for e,d in s for bind,drop in product((False,True),repeat=2))

@dataclass(frozen=True)
class RState:
    world:tuple
    phase:int=0
    time:int=3
    heard:str=""
    grade:str=""
    stopped:bool=False
    @property
    def work(self):return 7 if self.grade else 0

class Source:
    CUT=4
    def view(self,s,mode):return s.time,s.heard,s.grade
    def menu(self,phase):return ("read6","read8","egress-old","settle-new","defer")
    def transitions(self,s,a,mode):
        j,e,d,bind,drop=s.world
        if a in ("read6","read8"):
            t=int(a[-1])
            if (s.time,t) not in ((3,6),(6,8)):return ()
            if s.time==6 and s.heard not in ("U","-"):return ()
            if bind and 3+e+d<t:raw="K"
            else:raw="N" if t>=cutoff(SHUT_AT,SUPPORTS[j]) else "U"
            seen="-" if t==6 and drop else raw
            return (replace(s,phase=s.phase+1,time=t,heard=seen),)
        if a=="egress-old" and s.heard=="K" and bind and 3+e+d<s.time:
            return (replace(s,phase=s.phase+1,time=s.time+3,grade="old"),)
        if a=="settle-new" and s.heard=="N" and not bind and s.time+4<=MAX_C and s.time+10<=MAX_E:
            return (replace(s,phase=s.phase+1,time=s.time+10,grade="replacement"),)
        if a=="defer" and s.time==8 and s.heard not in ("K",) and s.time+4>MAX_C:
            return (replace(s,phase=s.phase+1,grade="pending"),)
        return ()

def choice(s):
    if s.grade:return "done"
    if s.time==3:return "read6"
    if s.heard=="K":return "egress-old"
    if s.time==6:return "settle-new" if s.heard=="N" else "read8"
    assert s.time==8
    return "defer"

def image():
    k=Source();root=frozenset(RState(w) for w in ALL)
    front=ep.cells(k,root,"read6")
    def collect(s,override=False):
        tab={}
        def walk(H):
            if H in tab:return
            a={choice(x) for x in H};assert len(a)==1
            act,=a
            if override and next(iter(H)).heard=="U":act="settle-new"
            tab[H]=ep.Step(-1,act,())
            if act!="done":
                for v in ep.cells(k,H,act).values():walk(v)
        walk(s);return tab
    def validate(k,H,t):
        assert t==collect(H)
    books={s:collect(s) for s in front.values()}
    z=ep.close(k,root,{root:"read6"},1,books,validate,"cave-delayed-post-send:typed-watermark")
    u=next(s for s in front.values() if next(iter(s)).heard=="U")
    try:collect(u,True)
    except ep.Reject as err:assert str(err)=="action not total"
    else:raise AssertionError("current absence plus live queue permitted fallback")
    return z

class Client:
    def __init__(self,w,img,drop):
        self.worker=serve(w);self.p=0;self.drop=drop
        assert self.call([ep.serialized(img.scope,img.nodes).decode(),img.digest])==["ready"]
    def call(self,row):
        self.worker.stdin.write(json.dumps(row)+"\n");self.worker.stdin.flush()
        return json.loads(self.worker.stdout.readline())
    def take(self):
        tag,value=self.call(["select",self.p]);assert tag=="accepted",value
        return value
    def observe(self,value):
        self.p+=1;assert self.call(["observe",self.p,value])==["accepted",None]
    def query(self,read):
        a=self.take()
        while a in ("read6","read8"):
            t=int(a[-1]);got=read(t,t==6 and self.drop)
            self.observe((t,(got or b"-").decode(),""))
            a=self.take()
        self.a=a
        self.got=got
        assert a=="defer" or (a,got) in (("settle-new",b"N"),("egress-old",b"K"))
        return t,got if a!="defer" else None
    def finish(self,o,t):
        expected={"defer":"pending","settle-new":"replacement","egress-old":"old"}[self.a]
        assert o==expected
        self.observe((t,(self.got or b"-").decode(),o))
        assert self.take()=="done"
    def close(self):
        self.worker.stdin.close();assert self.worker.wait(timeout=4)==0;self.worker.stdout.close()

if __name__=="__main__":
    z=image()
    with TemporaryDirectory() as temp:
        for j,e,d,bind,drop in ALL:
            c=Client(temp,z,drop)
            try:
                o,t,_,facts=experiment(e,d,bind,"clock",SUPPORTS[j],installer=c)
                assert o==("old" if bind else "replacement" if j==0 and not drop else "pending")
                if o=="replacement":assert t==16 and facts==(("new-exact",10),)
                if o=="old":assert t<=11 and facts==(("old-exact",3+e+d),)
            finally:c.close()
    print(len(ALL),"native realizations on one unchanged image: late exact old, timely replacement, or pending")
    print("unknown current result cannot attach a replacement suffix")
