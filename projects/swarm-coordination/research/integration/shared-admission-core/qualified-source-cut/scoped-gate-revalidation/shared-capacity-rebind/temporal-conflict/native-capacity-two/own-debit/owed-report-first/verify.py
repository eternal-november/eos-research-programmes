from itertools import product
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import shutil,sqlite3
ROOT=Path(__file__).resolve().parent

def reference(d,e,T,primary,mode,feedback,sink):
    tx=0
    rx={'Base':T if primary=='full' else T-d if primary=='clear' else d,'Spill':T-d,'Late':0}
    limit={r:T for r in rx}
    places=[]
    def send(destination,count):
        nonlocal tx
        if tx+count>T:return False
        tx+=count
        if rx[destination]+count>limit[destination]:return False
        rx[destination]+=count
        return True
    first=mode in ('first','stop') or mode=='preflight' and rx['Base']+d<=T
    if first and send('Base',d):places.append('Base')
    vis=bool(places) and feedback=='visible'
    if not first or mode=='first' and not vis:
        if send('Spill',d):places.append('Spill')
    E=send('Late',e)
    U=rx['Spill']+d<=T
    effects=places[:1] if sink=='shared' else places
    return (len(places),int(E),int(U),int(vis),tx,rx['Base']),effects

def checked(d,e,T,primary,mode,feedback,sink):
    args=(d,e,T,primary,mode,feedback,sink)
    expected,effects=reference(*args)
    with TemporaryDirectory() as tmp:
        shutil.copy(ROOT/'sink.py',tmp)
        result=tuple(map(int,check_output([ROOT/'first',*map(str,args)],cwd=tmp,text=True).split()))
        actual=[]
        for p in Path(tmp).glob('*.db'):
            with sqlite3.connect(p) as c:
                actual.extend(r for r, in c.execute("SELECT receiver FROM effect WHERE q='owed-Q'"))
        assert result==expected and sorted(actual)==sorted(effects),(args,expected,result,effects,actual)
        return result,actual
n=0
for d,e in ((1,1),(2,1),(2,3),(3,2)):
    for T,primary,mode,feedback,sink in product(sorted({d+e,2*d+e-1,2*d+e}),
                ('clear','full'),('spill','first','preflight','stop'),
                ('visible','muted'),('separate','shared')):
        result,actual=checked(d,e,T,primary,mode,feedback,sink)
        q,E,U,seen,tx,rx=result
        if feedback=='visible' and mode=='first':
            assert (q==1 and E==1)==(primary=='clear' or T>=2*d+e)
        if mode=='spill' or mode=='preflight':
            assert q==1 and E==1 and len(actual)==1
            assert U==int(mode=='preflight' and primary=='clear')
        n+=1
a=(1,1,3)
for w,effect_count in [('clear',2),('full',1)]:
    result,sinks=checked(*a,w,'first','muted','separate')
    assert result[3]==0 and len(sinks)==effect_count
    result,sinks=checked(*a,w,'first','muted','shared')
    assert result[3]==0 and len(sinks)==1 and result[4]==3 and result[2]==0
    result,sinks=checked(*a,w,'stop','muted','separate')
    assert result[3]==0 and len(sinks)==int(w=='clear')
for T in (3,4):
    result,actual=checked(2,1,T,'nominal','first','visible','separate')
    assert ('Base' in actual)==(T>=4), (T,result,actual)
    n += 1
print(n, "exact native/direct traces with durable simulated settlement")
print("the incoming attempt uses the TX configuration for the RX inequality; receiver setting alone does not fix the cut")
print("first-then-spill needs 2d+e transmitter credit; same-cut preflight or immediate spill need d+e")
print("muted retry duplicates independent settlement; shared key prevents duplicate effect but not duplicate wire debit")
