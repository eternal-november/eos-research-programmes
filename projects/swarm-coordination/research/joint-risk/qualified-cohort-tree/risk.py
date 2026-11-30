from math import sqrt
from itertools import combinations
from fractions import Fraction
from pathlib import Path
from subprocess import Popen,PIPE
from radio_io import Radio

ROOT=Path(__file__).resolve().parent

def summaries(events,measure):
    p=[measure(e) for e in events]
    w=[(measure(a&b),i,j) for (i,a),(j,b) in combinations(enumerate(events),2)]
    return p,w

def hunter(p,w):
    parent=list(range(len(p)))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    overlap=0
    for cost,i,j in sorted(w,reverse=True):
        a,b=root(i),root(j)
        if a!=b:parent[a]=b;overlap+=cost
    return sum(p)-overlap

def source(cuts):
    events=sorted({512,*cuts})
    p=Popen([ROOT/"plant","9999",*map(str,events)],text=True,stdin=PIPE,stdout=PIPE)
    seen={}
    for i in events:
        k,a,b,_=map(float,p.stdout.readline().split())
        assert i==k
        seen[i]=a*b/(a+b)>.3
        print(int(i==512),file=p.stdin,flush=True)
    final=tuple(map(float,p.stdout.readline().split()))
    assert final[:2]==(512,1310)
    p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close()
    return seen

def main():
    offsets=tuple(range(0,1025,64));nom=(1000,1400,1800,2200,2600)
    observed=source({b+x for b in nom for x in offsets})
    events=[set() for _ in nom]
    for j,x in enumerate(offsets):
        r=Radio(5)
        try:
            for i,who in enumerate(("A","B","C","Surface2","Private")):
                erased=observed[nom[i]+x]
                q=r.send(str((nom[i]+x)*sqrt(2)/4096),who,"J",b"R",erased)
                assert q[:3]==(1,int(not erased),None if erased else b"R")
                if q[2] is None:events[i].add(j)
            assert r.send("2","Side","Far",b"G")[:3]==(1,1,b"G")
        finally:r.close()
    for e in events:assert not e or e==set(range(min(e),max(e)+1))
    measure=lambda s:Fraction(sum(i+1 for i in s),sum(range(1,len(offsets)+1)))
    audit=summaries(events,measure)
    assert hunter(*audit)==measure(set().union(*events))
    def build(rows):return [{k for k,q in enumerate(rows) if q[i]=="1"} for i in range(3)]
    low=build(("000","011","101","110"))
    high=build(("001","010","100","111"))
    M=lambda s:Fraction(len(s),4)
    assert summaries(low,M)==summaries(high,M)
    assert M(set().union(*low))==Fraction(3,4) and M(set().union(*high))==1
    print(len(offsets)*len(nom),"paid native packet opportunities under one weighted common offset")
    print("shared interval source: pairwise risk summaries are exact")
    print("once interval eligibility is lost, identical pairwise records allow union 3/4 or 1")
if __name__=="__main__":main()
