"""Use the actual public-maze prefix and compare the only substituted decision."""
from collections import Counter
from itertools import product
from pathlib import Path
from types import ModuleType
from hashlib import sha1
import replay as original
from suffix import solve,policy
from source import CUT2,A_HOME,SURFACE
from planning import REPORT

ROOT=Path(__file__).resolve().parent.parent

def replace(s,needle,by):
    assert s.count(needle)==1,needle
    return s.replace(needle,by)

def overlay():
    # Ordinary common port and independent native pipeline are exact
    # audited source. Replace only traffic-free movement after the
    # observation-selected bifurcation. All publication effects remain
    # the original branch text, not reimplemented "successful" outputs.
    p=ROOT/"maze"/"replay.py"
    s=p.read_text()
    start=s.index('            elif a==REPORT:\n')
    end=s.index('            else:\n',start)
    close=s[start:end].split("\n")[1:]
    close="\n".join(x for x in close if x)
    # This is the actual publication body (with same indents as injected
    # continuation). The normal path continues to complete its cursor.
    s=replace(s,'            result=rpc(["observe",cut,receipt])\n',
'''            result=rpc(["observe",cut,receipt])
            if receipt[0]=="local-at-new-cut":
                assert result==["accepted",None] and p.marked_custody and p.a==A_HOME and p.b==CUT2
                for v in suffix_consumer(via_read[1],receipt[1]):
                    p.move(A_HOME,v)
''' +close+'''
                if received is None:
                    return "no surface receipt; safe fallback",p,via_read
                return "complete",p,via_read
''')
    m=ModuleType("post_custody_cops")
    m.__file__=str(p)
    m.__dict__["suffix_consumer"]=policy
    exec(compile(s,str(p),"exec"),m.__dict__)
    return m

def comparison():
    m=overlay()
    certified=original.freeze()
    assert certified.digest==m.freeze().digest
    totals=Counter()
    for i,second in product((0,1),(False,True)):
        for via,full in (("direct",False),("relay",False),("lost",False),("relay",True)):
            a,p,c=original.perform(certified,i,second,via,full)
            b,q,d=m.perform(certified,i,second,via,full)
            # Egress, preserved old record and visible independent work
            # must be compared separately from native upload success.
            assert (a,p.t,p.a,p.b,c)==(b,q.t,q.a,q.b,d)
            assert p.marked_custody==q.marked_custody and p.checked_cut==q.checked_cut
            assert p.ledger==q.ledger
            radio=[r for r in q.ledger if r[0]=="radio"]
            assert len([r for r in radio if r[2]=="Side" and r[8]=="47"])==1
            surface=[r for r in radio if r[3]=="Surface2" and r[2]=="B"]
            if via=="lost":
                assert not surface and not q.marked_custody and q.b==CUT2 and q.a==A_HOME
            else:
                assert len(surface)==1 and q.marked_custody and q.b==SURFACE and q.a==A_HOME
                r,=surface
                assert r[6]==1 and r[7]==int(not full)
                assert r[8]==(None if full else q.inspection.hex())
                assert [t for t in radio if t[2:4]==("A","B") and t[8]==q.inspection.hex()]
                assert [t for t in radio if t[2:4]==("B","A") and t[8]=="4b"]
            totals[b]+=1
    for k,v in sorted(totals.items()):print(k,v)
    assert sum(totals.values())==16
    print("identical actual motion, custody and charged native ledger on the matched suffix seam")
if __name__=="__main__":comparison()
