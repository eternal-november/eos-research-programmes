"""Transport a handedness certificate along common, not resampled, paths."""
from collections import defaultdict,deque
from itertools import product
from pathlib import Path
import sys,subprocess
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'source'))
from radio_io import Radio

def eps(edges, states):
    q=list(states); S=set(q)
    while q:
        u,p=q.pop()
        for x,l,s,v in edges:
            if x==u and l=='' and (v,p^s) not in S:
                q.append((v,p^s));S.add((v,p^s))
    return S

def image(letter, edges, states):
    return eps(edges,{(v,p^s) for u,l,s,v in edges if l==letter for x,p in states if u==x})

def summary(word,edges,accept=None):
    S=eps(edges,{(0,0)})
    for z in word:S=image(z,edges,S)
    return {p for v,p in S if accept is None or v in accept}

def paired(edges,accept=None):
    """Reachability in the synchronized twin graph, storing a witness."""
    index=defaultdict(list)
    for u,l,s,v in edges:index[(u,l)].append((s,v))
    q=deque([(0,0,0)]);tapes={(0,0,0):()}
    while q:
        x,y,p=q.popleft()
        if p and (accept is None or x in accept and y in accept):return tapes[x,y,p]
        arcs=[(a,v,w,s^t) for a in ('E','F')
              for (s,v),(t,w) in product(index[x,a],index[y,a])]
        arcs += [('',v,y,s) for s,v in index[x,'']]
        arcs += [('',x,w,t) for t,w in index[y,'']]
        for a,v,w,s in arcs:
            k=(v,w,p^s)
            if k not in tapes:tapes[k]=tapes[x,y,p]+((a,) if a else ());q.append(k)
    return None

def word_law(sums):
    return [(0,'E',a,i+1) for i,(a,b) in enumerate(sums)]+[(i+1,'F',b,3) for i,(a,b) in enumerate(sums)]

laws=(((0,0),(1,1)),((0,1),(1,0)),((0,0),(1,0)))
class Plant:
    def __init__(self,k,f):
        self.p=subprocess.Popen([ROOT/'plant'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        print(k,f,file=self.p.stdin,flush=True)
    def op(self,*a):
        print(*a,file=self.p.stdin,flush=True);return self.p.stdout.readline().strip()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=2)==0;self.p.stdout.close()

def run(which,path,k,f,held,deliver,local):
    P=Plant(k,f);r=Radio(4); old_pair=()
    try:
        old_pair=tuple(map(int,P.op('capture').split()))
        assert old_pair[0]==k and (old_pair[1]-old_pair[0])%4==(3 if f else 1)
        # The observation includes the initial capture, not actual orientations.
        a,b=laws[which][path]
        for j,s in enumerate((a,b)):
            assert P.op('edit',(k+j+1)%4,s)=='applied'
        assert P.op('held',held)==f'held {held}'
        # All schedules have the same receive limit. Old two-byte payload
        # and one-byte unrelated diagnostic leave just one receipt byte.
        old=r.send('.125','A','B',bytes(old_pair))
        assert old[2]==bytes(old_pair)
        wake=r.send('.250','C','B',bytes([a^b]),not deliver)
        assert (wake[2] is not None)==bool(deliver)
        early=(old[2][1]-old[2][0])%4==3
        possible=summary(('E','F'),word_law(laws[which]))
        if wake[2] is not None:possible&={wake[2][0]}
        full={a^b for a,b in laws[which] if wake[2] is None or (a^b)==wake[2][0]}
        assert possible==full
        branches={int(early)^d for d in possible}
        pick=next(iter(branches)) if len(branches)==1 else None
        if pick is None and local:
            rt=P.op('probe')
            if rt!='reserved':pick=int(rt)
        if pick is not None:assert P.op('inspect',pick)=='complete'
        else:assert not (deliver or len(set(a^b for a,b in laws[which]))==1 or (local and not held))
        assert P.op('side')=='sampled'
        assert r.send('.375','Side','B',b'G')[:3]==(1,1,b'G')
        assert r.rx_local('B')==3+deliver
        return pick is not None
    finally:P.close();r.close()

def rings(p,q):
    E=[(0,'E',0,2),(0,'E',1,p+2)]
    for off,n in [(1,p),(p+1,q)]:
        E += [(off+i,'E',0,off+(i+1)%n) for i in range(n)]
    return E,{1,p+1}

def late_native(k,f,silent,hold,bad_control=False):
    P=Plant(k,f);r=Radio(4)
    try:
        old=tuple(map(int,P.op('capture').split()))
        assert P.op('edit',0,1)==P.op('edit',2,1)=='applied'
        assert r.send('.125','A','B',bytes(old))[2]==bytes(old)
        assert r.send('.250','C','B',b'0')[2]==b'0' # complete for the first two edits
        if silent: assert P.op('late',1,1)=='applied'
        assert P.op('held',hold)==f'held {hold}'
        early=int((old[1]-old[0])%4==3)
        if bad_control:
            result=P.op('inspect',early)
            assert result==('blocked' if silent else 'complete')
        elif hold:
            assert P.op('probe')=='reserved'
            result='owed'
        else:
            current=int(P.op('probe'));assert current==f^silent
            result=P.op('inspect',current);assert result=='complete'
        assert P.op('side')=='sampled' and r.send('.375','Side','B',b'G')[:3]==(1,1,b'G')
        return old,result
    finally:P.close();r.close()

def main():
    assert [summary(('E','F'),word_law(h)) for h in laws]==[{0},{1},{0,1}]
    assert [{x[i] for x in rules} for i in range(2) for rules in laws[:2]]==[{0,1}]*4
    # Exact unbounded-word test vs independently enumerate both signed
    # histories on every word through the product graph's state bound,
    # short-circuiting if a word's state relation is recurrent.
    checked=0
    edges=tuple(product(range(2),('E','F'),range(2),range(2)))
    for stride in range(0,1<<16,61):
        es=[e for i,e in enumerate(edges) if (stride>>i)&1]
        witness=paired(es); todo=deque([(frozenset({(0,0)}),())]);seen={todo[0][0]}; actual=None
        while todo:
            X,w=todo.popleft()
            if len({s for v,s in X})>1:actual=w;break
            for l in ('E','F'):
                q=frozenset((dst,sign^p) for (at,p),(src,tag,sign,dst) in product(X,es)
                            if at==src and l==tag)
                if q not in seen:seen.add(q);todo.append((q,w+(l,)))
        assert (witness is None)==(actual is None)
        if witness is not None:assert summary(witness,es)=={0,1}
        checked+=1
    even=word_law(laws[0]); odd=word_law(laws[1])
    assert paired(even)==('E',) and paired(even,{3}) is None
    assert paired(odd,{3}) is None and summary(('E','F'),odd,{3})=={1}
    # A qualified cut can still admit a silently performed intervening edit.
    # A visible E,F then matches two runs with different effect-side parity.
    silent=even+[(3,'',1,3)]
    assert paired(silent,{3})==('E','F') and summary(('E','F'),silent,{3})=={0,1}
    print('A terminal-cut qualification is necessary; a silent late edit can still destroy it')
    from math import lcm
    for p,q in [(2,3),(3,5),(8,9),(13,17),(11,22)]:
        ee,last=rings(p,q); m=lcm(p,q)
        assert paired(ee,last)==('E',)*m
        X={(0,0)}
        for j in range(1,m+1):
            # Each branch visits its designated effect cut at its own modulus.
            X=image('E',ee,X)
            actual={z for v,z in X if v in last}
            predicted=({0} if j%p==0 else set())|({1} if j%q==0 else set())
            assert actual==predicted and (len(actual)==2)==(j==m)
    print('Two hidden edit cycles delay the first conflicting completed cut until lcm(p,q)')
    count=ok=restore=0
    for mode,path,k,flip,hold,wire in product(range(3),range(2),range(4),range(2),range(2),range(2)):
        q=run(mode,path,k,flip,hold,wire,False);v=run(mode,path,k,flip,hold,wire,True)
        assert q==bool(mode!=2 or wire)
        assert v==bool(mode!=2 or wire or not hold)
        ok+=v;count+=2;restore+=v and not q
    print(checked,'signed-transition laws match exact belief graph for unbounded words')
    print(count,'native joined runs; local contact restores',restore,'additional missing-certificate cases')
    print('Even and odd paired changes share individual marginals; correct transport keeps actual shared paths')
    print('Reserved contact port preserves the old duties but cannot rescue a missing joint certificate')
    for k,f,silent,held in product(range(2),range(2),range(2),range(2)):
        x,u=late_native(k,f,silent,held)
        y,v=late_native(k,f,silent,held,True)
        assert x==y and u==('owed' if held else 'complete')
        assert v==('blocked' if silent else 'complete')
    print('32 native late-edit runs: the old delivered receipt stays true but cannot certify the later branch')
if __name__=='__main__':main()
