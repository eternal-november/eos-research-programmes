from dataclasses import dataclass
from fractions import Fraction as F
from subprocess import run
from frontier import sharpen
from source import Scope,Q,cert,direct
from roster import Owner,ceiling
import sys

U=frozenset(range(16))
LOCAL=frozenset((0,1,14))

@dataclass(frozen=True)
class Registry:
    custodian:str
    epoch:int
    binding:tuple

@dataclass(frozen=True)
class Header:
    custodian:str
    epoch:int
    epoch_binding:tuple
    cohort:frozenset
    quota:int

def certify_owner(audit, board, registry):
    # This authority-local supplier is only given its own native
    # admission state and enrolled candidates. Its exported Header
    # contains no result or named affected membership.
    raw=frozenset(i for i,b in enumerate(cert(audit,board)) if b)
    assert raw<=LOCAL and len(raw)<=2
    cohort=frozenset(registry.binding[j] for j in LOCAL)
    return Header(registry.custodian,registry.epoch,registry.binding,cohort,2)

def consumer(headers,regs):
    coarse=[]
    for h,r in zip(headers,regs,strict=True):
        if len(r.binding)!=len(U) or set(r.binding)!=U:
            return None
        if h.custodian!=r.custodian or h.epoch!=r.epoch or h.epoch_binding!=r.binding:
            return None
        coarse.append(Owner(h.cohort,((h.cohort,h.quota),)))
    dep=F(ceiling(U,coarse),16)
    low,high=sharpen(F(1,4),F(1,4),F(1,4),F(1,4),F(1,8),F(1,8),F(1,8),dep)
    return dep,(F(1,2)-high,F(1,2)-low)

def consume_allowed(result):
    return result is not None and result[1][1]<=F(15,32)

def board(which,flip):
    # Upstream accepted states, not already-solved endpoint outcomes.
    # A queued ticket can move B's acceptance across the two cut times.
    good=Scope(-1,(-1,),-1);busy=Scope(10,(-1,),-1)
    switches={False:Scope(9,(-1,),-1),True:Scope(-1,(12,),12)}
    rows=[]
    for i,v in enumerate(Q):
        rows.append(switches[bool(v[which])] if i in flip else (busy if v[which] else good))
    return rows

def place(data,reg):
    assert set(reg.binding)==U
    return {j:data[i] for i,j in enumerate(reg.binding)}

def main(audit,wire):
    xref=Registry("X",1,tuple(range(16)))
    old=Registry("Y",1,tuple(range(16)))
    new=Registry("Y",2,tuple(list(range(14))+[15,14]))
    x=board(0,{0,14});y=board(1,{1,14})
    hx=certify_owner(audit,x,xref)
    ho=certify_owner(audit,y,old);hn=certify_owner(audit,y,new)
    assert ho.quota==hn.quota and hx.cohort==ho.cohort
    got1=consumer((hx,ho),(xref,old))
    got2=consumer((hx,hn),(xref,new))
    assert got1==(F(3,16),(F(9,32),F(15,32))) and got2==(F(1,4),(F(1,4),F(1,2)))
    assert consume_allowed(got1) and not consume_allowed(got2)
    assert consumer((hx,ho),(xref,new)) is None
    assert consumer((ho,ho),(xref,old)) is None
    dx=direct(wire,x);dy=direct(wire,y)
    for reg,risk in ((old,F(7,16)),(new,F(1,2))):
        A=place(dx,xref); B=place(dy,reg)
        p=[(A[i][0],B[i][0]) for i in range(16)]
        q=[(A[i][1],B[i][1]) for i in range(16)]
        assert q==Q and [sum(row[i] for row in p) for i in (0,1)]==[4,4]
        assert F(sum(any(row) for row in p),16)==risk
        print("binding",reg.epoch,"actual original risk",risk,"same paired 3/8; old native diagnostic retained")
    # Reserved path really dispatches the X report, costing one
    # independently receivable byte per episode. It was not borrowed
    # from either enrolled receiver budget.
    echo=run([wire],input="1 1 10 1 Q R\n"*16,text=True,capture_output=True,check=True).stdout.splitlines()
    assert echo==["Q:R"]*16
    assert F(sum(y0 for _,(y0,_y1) in place(dy,new).items()),16)==F(1,4)
    print("one extra native transmission per episode on the reserved path restores risk to 1/4")
    print("scoped cap 15/32 permits old roster; changed binding needs reserve; stale evidence refused")
if __name__=="__main__":main(*sys.argv[1:])
