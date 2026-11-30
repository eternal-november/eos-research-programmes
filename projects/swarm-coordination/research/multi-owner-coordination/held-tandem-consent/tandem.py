"""Physically coupled stop with locally held readiness and actual RF."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
from radio_io import Radio
from consent import init

ROOT=Path(__file__).resolve().parent
AUTH=[sys.executable,"-B",str(ROOT/"consent.py")]
TWICE=(0,1,0,1)
PUBLIC=(1,1)
ONCE=(0,1)

class Local:
    def __init__(self,path,direct):
        self.direct=direct;self.seen=False;self.path=path
        self.p=None if direct else subprocess.Popen([*AUTH,"act-source",str(path)],text=True,
                              stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def get(self,cmd):
        if self.direct:
            from consent import query
            ready,held,pre=query(self.path)
            if cmd=="emit":return "R" if ready else "-"
            if cmd=="seen-R":self.seen=True;return "read"
            assert cmd=="act"
            return "brake" if ready and (self.seen or pre) else "coast"
        print(json.dumps([cmd]),file=self.p.stdin,flush=True)
        return json.loads(self.p.stdout.readline())
    def close(self):
        if self.p:
            self.p.stdin.close()
            assert self.p.wait(timeout=3)==0
            self.p.stdout.close()

def run(bits,schedule,erased,held=True,public=False,cut=None,capacity=2,direct=False,skew=0):
    with TemporaryDirectory() as t:
        paths=[Path(t)/str(i) for i in range(2)]
        if public:assert bits[0] and held
        for i,x in enumerate(paths):init(x,bits[i],int(held),int(public and i==1))
        radio=Radio(capacity)
        peers=[Local(x,direct) for x in paths]
        seen=[0,0]
        try:
            for j,i in enumerate(schedule):
                command=peers[i].get("emit")
                if command=="-":continue
                assert command=="R"
                tag=radio.send(str((j+1)/8),"AB"[i],"AB"[1-i],command.encode(),j==erased)
                if tag[2] is not None:
                    assert tag[2]==b"R"
                    assert peers[1-i].get("seen-R")=="read"
                    seen[1-i]+=1
            s=radio.send("0.625","Side","Far",b"G")
            assert s[:3]==(1,1,b"G")
            old=tuple(radio.tape)
            w=None
            if cut is not None:
                w=subprocess.check_output([*AUTH,"withdraw",str(paths[cut])],text=True).strip()
            actions=tuple(p.get("act") for p in peers)
            line=subprocess.check_output([str(ROOT/"plant"),*actions,str(skew)],text=True)
            lo,hi,v,u=map(float,line.split())
            gap=(lo>=1.5-1/16 and hi<=1.5+1/16)
            stop=(u==v==0)
            assert skew==0 or actions==("brake","brake")
            ideal=((min(1.5,1.5+skew/4096),max(1.5,1.5+skew/4096))
                  if actions[0]==actions[1] else (
                  (1.5,1.6251220703125) if actions[0]=="brake" else (1.3748779296875,1.5)))
            assert max(abs(a-b) for a,b in zip((lo,hi),ideal))<1e-9
            assert stop==all(a=="brake" for a in actions)
            return actions,gap,stop,w,old
        finally:
            radio.close()
            for p in peers:p.close()

def main():
    n=0
    for bits,e in product(product((0,1),repeat=2),range(-1,4)):
        a=run(bits,TWICE,e)
        assert a==run(bits,TWICE,e,direct=True)
        assert a[1] and a[2]==all(bits)
        n+=2
    for bit,e in product((0,1),range(-1,2)):
        a=run((1,bit),PUBLIC,e,public=True)
        assert a==run((1,bit),PUBLIC,e,public=True,direct=True)
        assert a[1] and a[2]==bool(bit)
        n+=2
    # Across the cut, revocation can be too late to change what the peer
    # saw. A legitimate earlier hold changes what the owner can still do.
    for role in (0,1):
        normal=run((1,1),TWICE,1,held=False)
        cancel=run((1,1),TWICE,1,held=False,cut=role)
        leased=run((1,1),TWICE,1,held=True,cut=role)
        assert normal[-1]==cancel[-1]==leased[-1]
        assert normal[1:4]==(True,True,None)
        assert cancel[1:4]==(False,False,"withdrawn")
        assert leased[1:4]==(True,True,"held")
        n+=3
    b=run((1,1),ONCE,0)
    assert b[1:3]==(False,False)
    c=run((1,1),TWICE,0,capacity=1)
    assert c[1:3]==(False,False)
    n+=2
    for direction,offset in product((-1,1),(255,256,257,288)):
        a=run((1,1),TWICE,0,skew=direction*offset)
        assert a[1:3]==(offset<=256,True)
        n+=1
    print(n,"physical trials incl direct, precommitted scope, late withdrawal, and capacity controls")
    print("two directed opportunities per unknown owner; one loss is tolerated only with real transmit capacity")
    print("same timely receipts: late revocation breaks clearance unless the prior grant is held")
    print("same held authority: exact stop-offset clearance boundary is 256 source steps")
if __name__=="__main__":main()
