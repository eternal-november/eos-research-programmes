"""A safe-to-release sample need not cover an older scheduled excursion."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess
from joint import Radio,HERE,P,Q,image,act,complete,diagnostic

CUT=(F(3,2),F(7,4),F(2),F(5,2),F(3))
def owed_path(at,early):
    if at<=F(3,2):return F(13,2)+(at-1)
    if at==F(7,4) and early:return F(27,4)
    return min(F(8),F(27,4)+(at-F(7,4))) if early else min(F(8),F(7)+(at-F(3,2)))

def run(old,policy,due,latewire,direct):
    # Check local scope/profile and the shared suitability independently.
    im=image();rf=Radio(4)
    g=subprocess.Popen([HERE/'cap_plant','minus','6.5'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    w=subprocess.Popen([P/'berth'/'berth'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    pos=[];events=[]
    def cmd(p,word):
        print(word,file=p.stdin,flush=True);ans=p.stdout.readline().strip()
        events.append((p==g,word,ans));return ans
    def drive(t,x,b):
        s=tuple(map(float,cmd(g,f"p {float(t)} {float(x)} {float(b)}").split()))
        assert s[:3]==tuple(map(float,(t,x,b)))
        l=F(s[5]).limit_denominator(8192)
        assert abs(float(l)-s[5])<1e-8
        pos.append((t,x,b,l));return l
    try:
        assert cmd(w,'o')=='old'
        assert rf.send('.025','Side','Far',b'OLD')[:3]==(1,1,b'OLD')
        assert cmd(w,'p')=='prepared'
        # The additional survey is actually booked and delivered before
        # the new berth request; neither method may erase this receipt.
        if old:assert rf.send('.05','Private','B',b'H')[:3]==(1,1,b'H')
        drive(F(1,4),F(1,4),F(23,4))
        drive(Q,Q,F(25,4))
        drive(F(1),F(1),F(13,2))
        ctl,pick=act(im,direct,True,None);site,land=act(im,direct,False,0)
        assert (pick,land)==('delegate','take0')
        applied=None;met=not old;cap=F(13,2)
        for t in CUT:
            duepos=owed_path(t,old)
            # The negative control still cannot command unsafe cable
            # motion. When an older appointment becomes impossible, its
            # failure is recorded rather than counted as success.
            b=max(duepos,13-cap)
            length=drive(t,F(1),b)
            if t==F(7,4) and old:met=(b==F(27,4))
            if applied is not None or t>due:continue
            observed=rf.send(str(float(t)+.00390625),'P','J',b'V',latewire and t==F(2))
            if not observed[2]:continue
            if policy=='whole' and old and t<F(7,4):
                # Equivalent to bounding the pending waypoint length by
                # explicit plan enumeration, before narrowing the limit.
                qual=max(length,F(25,4))<=6 if not direct else length<=6 and F(27,4)>=7
            else:qual=length<=6
            if qual:
                assert cmd(g,'l 6')=='applied'
                assert cmd(w,'c')=='c'
                cap=F(6);applied=t
        for a in (ctl,site):complete(a,0 if applied is not None else None)
        assert rf.send('3.25','A','Far',b'G')[:3]==(1,1,b'G')
        for a in (ctl,site):diagnostic(a)
        assert pos[-1][1:3]==(1,8)
        return applied,met,tuple(rf.tape),tuple(events)
    finally:
        for p in (g,w):p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close()
        rf.close()

def main():
    n=0
    for old,method,due,loss in product((False,True),('instant','whole'),(F(3,2),F(2),F(5,2)),(False,True)):
        a=run(old,method,due,loss,False);b=run(old,method,due,loss,True)
        assert a==b
        planned=F(3,2) if not old or method=='instant' else F(2) if not loss else F(5,2)
        assert a[0]==(planned if planned<=due else None)
        assert a[1]==(not old or method=='whole')
        n+=2
    print(n,'matched native traces; sample-only release can miss the older appointment')
    print('through-use qualification moves earliest legal release from 3/2 to 2 without giving up either dock or old appointment')
    print('an erased release qualification can move the actual effect later again; paid earlier work remains')
if __name__=='__main__':main()
