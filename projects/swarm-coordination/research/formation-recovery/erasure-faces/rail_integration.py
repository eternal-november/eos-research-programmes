"""Authored exact rail, plus pinned incurred-delivery source."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import subprocess,sys
from erasure_faces import witness
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

def planned_y(a,b,k,h):
    if b==1:return (2*a-1)*2*k
    if k<=4:return 2*k
    return 8+(h-8)*(k-4)//12

def replay(hard,a,b,erase,force=False):
    floor=4 if hard and (a,b)==(0,0) else -32
    p=subprocess.Popen([str(ROOT/'rail'),str(floor)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    r=Radio(1)
    try:
        # Compile the full domain on the actual installed scope before
        # any run. Without a scope-qualified notice accept only fallback.
        exact=witness(Q(1,4) if hard else -1,erase) is not None
        declared=exact or force
        if b==1:
            got=r.send("1","C","J",bytes([a]))[2]
            assert got==bytes([a])
        else:got=None
        for k in range(1,17):
            if b==0 and k>4:
                h=(8 if got==b"\x00" else 0) if got else (0 if declared else 8)
            else:h=8
            if b==1:
                assert got is not None
                y=planned_y(got[0],b,k,h)
            else:
                y=planned_y(0,b,k,h) # no use of latent a
            print((2*a-1)*k,y,file=p.stdin,flush=True)
            if k==4:
                tag,_,y0=p.stdout.readline().split()
                assert tag=="cut" and (b==1 or int(y0)==8)
                if b==0:
                    got=r.send("1.25","C","J",bytes([a]),erase)[2]
                    assert got==(None if erase else bytes([a]))
        tag,x,y,refused=p.stdout.readline().split();assert tag=="done"
        gap=80+int(y)-int(x)
        good=gap>=96 if a==b else gap<=64
        if declared and not force:assert good and int(refused)==0
        # Earlier unrelated duty is actually delivered, not inferred from
        # rejection or completion status of geometric recovery.
        assert r.send("2.04","B","Far",b"G")[2]==b"G"
        return exact,good,int(refused)
    finally:
        r.close()
        p.stdin.close()
        assert p.wait(timeout=4)==0

if __name__=="__main__":
    for h,a,b,e in product((False,True),range(2),range(2),(False,True)):
        accepted,good,n=replay(h,a,b,e)
        assert accepted==(not(h and e)) and n==0
    assert replay(True,0,0,True,True)[2]>0
    print("16 joined rail/broker runs plus one stale replay: old scalar export is genuine but misses the new stop")
