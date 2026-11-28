from itertools import combinations
from pathlib import Path
import subprocess

def bits(w):
    return [(w>>j)&1 for j in range(3)]

def due(w,slot,age):
    a=[(8 if age=='edge' else 7,'Warm','Base')]
    a.extend((24 if b else 56+j*32,'ABC'[j],
              'Spill' if j==2 and slot=='spill' else 'Base')
             for j,b in enumerate(bits(w)))
    return sorted(a+[(152,'D','Base')])

def direct(w,slot,age):
    # Physical receiver debit, only delivered items increment it.
    d={'Base':[], 'Spill':[]}
    out=[]
    for t,s,r in due(w,slot,age):
        live=[u for u in d[r] if t-u<=16]
        if len(live)<3:
            d[r]=live+[t]
            out.append(f'{s}@{r}:{t}')
        else:
            out.extend((s,'missed:'+str(t)))
    return out

def forbidden(support,age):
    # Given trusted inherited warm consumption and fixed obligation times,
    # detect minimal subsets of candidate main uses causing an overload.
    result=set()
    for mask in sorted(range(1,8),key=int.bit_count):
        if any(m&mask==m for m in result):continue
        for w in support:
            rr=[t for t,s,d in due(w,'main',age)
                if s in ('Warm','D') or mask&(1<<'ABC'.index(s))]
            if any(sum(0<=v-u<=16 for u in rr)>3 for v in rr):
                result.add(mask)
                break
    return result

def main():
    law=[[w for w in range(8) if w.bit_count()%2==p] for p in (0,1)]
    for i,j in combinations(range(3),2):
        assert [{(bits(w)[i],bits(w)[j]) for w in s} for s in law]==[{(0,0),(0,1),(1,0),(1,1)}]*2
    assert forbidden(law[0],'edge')==set()
    assert forbidden(law[1],'edge')=={7}
    assert forbidden(law[1],'old')==set()
    choices={}
    for age in ('edge','old'):
        for p,s in enumerate(law):
            choices[(age,p)]=next(m for m in ('main','spill') if all(
                not any(t.startswith('missed:') for t in direct(w,m,age)) for w in s))
    assert choices=={('edge',0):'main',('edge',1):'spill',('old',0):'main',('old',1):'main'}
    misses=[]
    native=str(Path(__file__).with_name('overload'))
    for w in range(8):
        for slot in ('main','spill'):
            for age in ('edge','old'):
                args=(w,slot,age)
                res=subprocess.run([native,*map(str,args)],check=True,capture_output=True,text=True)
                got=res.stdout.split()
                assert got==direct(*args),(args,got,direct(*args))
                assert 'D@Base:152' in got
                if any(t.startswith('missed:') for t in got):misses.append((args,got))
    assert len(misses)==1 and misses[0][0]==(7,'main','edge') and 'missed:24' in misses[0][1]
    print('32 exact native traces; late same-receiver duty delivered in all 32')
    print('even law retains main; odd law needs spill at live inherited debit')
    print('the only miss is C in odd/all-hot/main with a one-second-old debit')
    print('one sixteenth later relative to that debit makes both laws main-safe')

if __name__=='__main__':main()
