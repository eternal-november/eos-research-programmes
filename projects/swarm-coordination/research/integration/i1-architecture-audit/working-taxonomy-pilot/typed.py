from dataclasses import dataclass,replace
from csv import DictReader
from pathlib import Path
from itertools import product

HERE=Path(__file__).resolve().parent
def read(path):
    with open(path,newline="") as f:return tuple(DictReader(f,delimiter="\t"))

PORT_ARITY={x["port"]:len(x["scope"].split(",")) for x in read(HERE/"NOUNS.tsv")}

def compile_index(inventory):
    orig={r["id"]:r for r in read(inventory)}
    ports={x["port"]:x for x in read(HERE/"NOUNS.tsv")}
    links=read(HERE/"LINKS.tsv")
    needs={x["claim"]:tuple(x["port_list"].split(";")) for x in read(HERE/"NEEDS.tsv")}
    assert len(orig)==110 and all(x["architecture_status"]=="open" for x in orig.values())
    assert len({(x["id"],x["port"]) for x in links})==len(links)
    assert all(x["id"] in orig and x["port"] in ports for x in links)
    assert all(k in ports for pp in needs.values() for k in pp)
    return orig,ports,links,needs

@dataclass(frozen=True)
class Fact:
    port:str
    scope:tuple
    witness:str

def evidence(needs,claim,indices,facts):
    # The obligation supplies required scope terms. Producers provide actual
    # witnesses. Truth is checked by each source adapter, not this matching gate.
    want=needs[claim]
    assert all(len(indices[p])==PORT_ARITY[p] for p in want)
    assert all(f.port in PORT_ARITY and len(f.scope)==PORT_ARITY[f.port] for f in facts)
    have={p:[f for f in facts if f.port==p and f.scope==indices[p]]
          for p in want}
    # Keep all supported witnesses, not only the first. Alternatives retained
    # here must have the same checked semantics at the consumer.
    return (tuple(p for p in want if not have[p]),
            tuple(tuple(x.witness for x in have[p]) for p in want if have[p]))

def fresh_kind(needs,idx,fs):
    yes=not evidence(needs,"return-exact",idx,fs)[0]
    no=not evidence(needs,"assert-unpaid",idx,fs)[0]
    settled=not evidence(needs,"confirm-settlement",idx,fs)[0]
    if (yes or settled) and no:return "inconsistent"
    if yes:return "historical"
    if settled:return "settled-no-result"
    if no:return "pending"
    return "unknown"

def abstract_checks(needs):
    rel=needs["perform-fresh"]
    I={"result":("run","O","archiveA",1,"local"),
       "coverage":("run","O","storeA",1),
       "negative":("run","O","storeA",1),
       "readpower":("run","O","local",5),
       "historical-effect":("run","O","storeA",1),
       "exclusive":("run","O","cell5",5),
       "power":("run","actorB","body1",2,5),
       "footprint":("run","cell5",(4,6)),
       "work":("run","O","forward",5),
       "delivery":("run","radio","Base",3),
       "released":("run","Q",0,"cell5"),
       "debit":("run","rx0",3,(3,4)),
       "causal":("run","grant","act",(3,5))}
    allf=[Fact(p,t,p+"-evidence") for p,t in I.items()]
    n=0
    for mask in range(1<<len(allf)):
        have=tuple(f for i,f in enumerate(allf) if mask>>i&1)
        # Different typed output projections over each exact same context.
        direct={f.port for f in have}
        for claim,ps in needs.items():
            want=tuple(p for p in ps if p not in direct)
            assert evidence(needs,claim,I,have)[0]==want
            for p in ps:
                if p not in direct: continue
                f=next(f for f in have if f.port==p)
                for j in range(len(f.scope)):
                    idx=list(f.scope);idx[j]=("other",j)
                    changed=tuple(x if x!=f else replace(f,scope=tuple(idx)) for x in have)
                    assert p in evidence(needs,claim,I,changed)[0]
                    n+=1
    assert not evidence(needs,"return-exact",I,allf)[0]
    J=dict(I,power=("run","actorC","body2",3,5))
    assert not evidence(needs,"return-exact",J,allf)[0]
    assert evidence(needs,"perform-fresh",J,allf)[0]==("power",)
    assert evidence(needs,"count-completed",I,[next(f for f in allf if f.port=="delivery")])[0]==("work",)
    return n
