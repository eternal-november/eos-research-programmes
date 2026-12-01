"""Earn and pay for a horizon-certified transcript, then drive actual preparation."""
from collections import Counter
from fractions import Fraction as Q
from random import Random
from finite_gate_calibration import NULL,TARGET,ALPHA,masses,test_at
from mixture_forecast import encounter,WORLDS
from radio_io import Radio

# Source signature obtained from both actual readings and the old report.
# The positive and negative groups correspond to the same support classes
# in the exact native law; check all 16 below rather than presuppose them.
def project(obs):
    bits,act,old=obs
    assert len(bits)==2 and act==1
    if bits[0]!=bits[1] and old:return 1
    if bits[0]==bits[1] and not old:return 0
    return 2

N=21
P,Q1=masses(NULL),masses(TARGET)
POWER,THRESHOLD,RANDOM_BOUNDARY=test_at(N,P,Q1)

def admit(symbols,draw):
    # A missing ending is not selected out. Treat it as least favorable
    # for release; this is a subset of the registered full-cohort test.
    c=Counter(2 if x is None else x for x in symbols)
    assert sum(c.values())==N
    r=(Q1[0]/P[0])**c[0]*(Q1[1]/P[1])**c[1]*(Q1[2]/P[2])**c[2]
    return r>THRESHOLD or r==THRESHOLD and draw<RANDOM_BOUNDARY

def calibration(theta,cap,erase,seed):
    rng=Random(seed)
    got=[];complete=[]
    R=Radio(cap)
    try:
        for k in range(N):
            phase=rng.randrange(theta.denominator)<theta.numerator
            row=rng.randrange(8)
            point=project(encounter(phase,row,1,3,(1,1))[0])
            complete.append(point)
            t=4*k+1
            # Old diagnostic into the same receiver always succeeds.
            assert R.send(str(t),'Side','B',b'prev')[:3]==(1,1,b'prev')
            emitted=R.send(str(t+.25),'Surface2','B',bytes([point]),erase and point==0)[2]
            got.append(emitted[0] if emitted is not None else None)
        draw=Q(rng.randrange(RANDOM_BOUNDARY.denominator),RANDOM_BOUNDARY.denominator)
        qualified=admit(got,draw)
        assert not qualified or admit(complete,draw)
        # A distinct actual deployment uses only the qualification decision
        # and native early bit, never the future or private calibration rows.
        outcomes=tuple(encounter(p,k,1,3,(0,int(qualified)),True)[1]
                       for p,k in WORLDS)
        return qualified,tuple(got),outcomes
    finally:R.close()

def main():
    for p in (0,1):
        c=Counter(project(encounter(p,k,1,3,(1,1))[0]) for k in range(8))
        assert tuple(Q(c[k],8) for k in range(3))==masses(Q(p))
    cohort=[(TARGET,5,False,19),(TARGET,5,True,19),(TARGET,4,False,19),
            (Q(1,4),5,False,7)]
    a=[]
    for args in cohort:
        q,z,deploy=calibration(*args)
        print(args,q,sum(k is not None for k in z),sum(x[1] for x in deploy))
        assert sum(x[1] for x in deploy)==8*q
        a.append(q)
    assert not a[2]
    assert not a[1] or a[0]
    print('5 percent false qualification at the registered null boundary, not a hard mission bound')
    print('selective erasure never makes this fixed-cohort release rule more permissive')
if __name__=='__main__':main()
