"""Two separately executed services: observation-only cursor and native broker."""
import json,subprocess
from pathlib import Path
from planning import *
from episode import close,serialized

HERE=Path(__file__).resolve().parent
DIAGNOSTIC=b'G'
class Pipe:
    def __init__(self,args):
        self.p=subprocess.Popen(args,cwd=HERE,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def ask(self,line):
        print(line,file=self.p.stdin,flush=True)
        answer=self.p.stdout.readline()
        assert answer,("no service reply",line,self.p.poll())
        return answer
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=6)==0;self.p.stdout.close()
    def __enter__(self):return self
    def __exit__(self,*_):self.close()

def freeze():
    k=Kernel()
    B=frozenset(State(i,s,v) for i,s,v in product(range(2),(False,True),("direct","relay")))
    a,b=singleton_policy(k,B)
    return close(k,B,a,6,b,validate,"I2-public-SDF-controlled-route")

def perform(im,i,second,via,full=False,cue_provider=None):
    p=Plant(i,second)
    gauge=received=None;via_read=None
    with Pipe([str(HERE/"native"),"6"]) as radio,Pipe(["python3","-B","serve_image.py"]) as run:
        def send(t,u,v,body,off=False):
            a,b,c,d,e=radio.ask(f"{t} {u} {v} {body.hex()} {int(off)}").split()
            row=(int(a),int(b),None if c=="-" else bytes.fromhex(c),int(d),int(e))
            p.ledger.append(("radio",t,u,v,body.hex(),off,*row[:2],None if row[2] is None else row[2].hex(),*row[3:]))
            return row
        def rpc(a):return json.loads(run.ask(json.dumps(a)))
        assert rpc([serialized(im.scope,im.nodes).decode(),im.digest])==["ready"]
        cut=0
        while True:
            status,a=rpc(["select",cut])
            assert status=="accepted"
            if a=="done":
                assert gauge==DIAGNOSTIC and received==p.inspection and p.a==A_HOME and p.b==SURFACE
                return "complete",p,via_read
            if a==CHECK:
                av,bv=p.first_views()
                assert av==(None,None) and sorted(bv)==[False,True]
                wire=bytes((0x30+bv.index(True),))
                if cue_provider is None:
                    direct=send("1.125","B","A",wire,via!="direct")
                    hop=send("1.25","B","J",wire,via=="lost")
                    assert direct[0]==hop[0]==1
                    final=direct[2]
                    if not final and hop[2] is not None:
                        final=send("1.375","J","A",hop[2])[2]
                else:
                    final=cue_provider(p,send,wire)
                    assert final in (None,wire)
                via_read=(av,None if final is None else final[0]-0x30)
                gauge=send("1.5","Side","Far",DIAGNOSTIC)[2];assert gauge==DIAGNOSTIC
                receipt=("cue",via_read[1])
            elif a==WAIT:
                assert p.can_carry() and p.inspection
                received_by_b=send("4.125","A","B",p.inspection)[2]
                assert received_by_b==p.inspection
                p.marked_custody=True
                ack=send("4.25","B","A",b'K')[2]
                assert ack==b'K'
                assert received is None and gauge==DIAGNOSTIC
                receipt=("custody-and-auxiliary",received_by_b.hex())
            elif a==REPORT:
                assert gauge==DIAGNOSTIC and p.a==A_HOME and p.b==SURFACE
                if full:
                    assert send(f"{p.t}.0625","Private","Surface2",b"OLD")[2]==b"OLD"
                effect=send(f"{p.t}.125","B","Surface2",received_by_b)
                assert effect[0]==1 and effect[1]==int(not full)
                received=effect[2]
                receipt=("surface-arrival",None if received is None else received.hex())
            else:
                old=p.checked_cut
                p.move(*decode(a))
                if cut==0:receipt=("inspected",p.inspection.hex())
                elif p.checked_cut and not old:receipt=("local-at-new-cut",p.second_view())
                else:receipt=("step",p.a,p.b)
            cut+=1
            result=rpc(["observe",cut,receipt])
            if result[0]=="refused":
                assert "unqualified observation" in result[1] and (receipt==("cue",None) or full)
                if receipt==("cue",None):
                    assert not p.marked_custody and not p.checked_cut and received is None and cut==2
                    # Local safe exits use no new information: A did not see
                    # a panel, but both A staging edges survive; B knows both.
                    path=bfs((p.a,p.b),lambda z:z==(A_HOME,CUT2),
                             lambda z:[v for v in pairs(*z,frozenset(p.installed))
                                       if (z[0]==A_HOME and v[0]==A_HOME) or
                                          (z[0]==INSPECTION and v[0]==START_A) or
                                          (z[0]==START_A and v[0]==A_HOME)])
                    assert path
                    for x,y in path:p.move(x,y)
                    assert p.a==A_HOME and p.b==CUT2
                    return "no-cue, no custody; safe fallback",p,via_read
                assert p.a==A_HOME and p.b==SURFACE and gauge==DIAGNOSTIC
                return "no surface receipt; safe fallback",p,via_read

def main():
    im=freeze();print("exact installed image:",len(im.nodes),im.digest)
    got=[]
    for f,d in product(range(2),(False,True)):
        for via,full in [("direct",False),("relay",False),("lost",False),("relay",True)]:
            k,p,seen=perform(im,f,d,via,full)
            got.append([f,d,via,full,k,p.t,p.a,p.b,len(p.ledger)])
            print(f,d,via,full,k,p.t,p.a,p.b,len(p.ledger))
            if "complete"==k:
                order=[row[0] for row in p.ledger]
                assert order.count("installed")==1+int(d)
                assert p.marked_custody and p.checked_cut
    from collections import Counter
    print(Counter(x[4] for x in got))
if __name__=="__main__":main()
