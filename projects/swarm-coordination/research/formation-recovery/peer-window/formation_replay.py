"""Native receive window and physical exact cut in two local processes."""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import Popen,PIPE
from itertools import product
import json,sys
from radio_io import Radio

HERE=Path(__file__).resolve().parent

def ask(proc,req):
    print(json.dumps(req),file=proc.stdin,flush=True)
    return json.loads(proc.stdout.readline())

def run(a,b,old,arrive,lost):
    radio=Radio(6)
    left,right=(Popen([sys.executable,'-I',str(HERE/'formation_role.py'),name],
                    stdin=PIPE,stdout=PIPE,text=True) for name in ('left','right'))
    try:
        b0,move=ask(left,[a])
        assert Q(move)==0
        assert radio.send(str(float(old)),'P','J',b'MAINT!')[2]==b'MAINT!'
        tx,rx,body,*_=radio.send(str(float(arrive)),'C','J',bytes.fromhex(b0),off=lost)
        assert tx==1
        expected=not lost and arrive-old>1
        assert bool(rx)==expected
        assert body==(bytes([a]) if expected else None)
        command=ask(right,[b,body.hex() if body is not None else None,str(arrive)])
        if command is None:
            # Declared safe hold, no false receipt for missed formation.
            final=Q(5)
        else:
            delta,start=map(Q,command)
            assert 1<=start<=Q(3,2) and abs(delta)<=2*(2-start)
            final=5+delta
            assert final==(6 if a==b else 4)
        assert 1<=final<=9  # affine piece stays inside the convex gap band
        assert radio.send('2.8','B','Far',b'D')[2]==b'D'
        return command,final
    finally:
        for p in (left,right):
            p.stdin.close()
            assert p.wait(timeout=2)==0
            p.stdout.close()
        radio.close()

def main():
    # Earlier owed receive and peer disclosure must both actually arrive,
    # and release speed requires the exact inclusive physical deadline.
    n=success=0
    for a,b,old,at,lost in product(range(2),range(2),(Q(3,8),Q(1,2),Q(9,8)),
                                  (Q(11,8),Q(3,2),Q(13,8)),(False,True)):
        d,g=run(a,b,old,at,lost)
        expected=not lost and at-old>1 and at<=Q(3,2)
        assert bool(d)==expected
        assert g==(6 if a==b else 4) if expected else g==5
        n+=1;success+=expected
    assert n==72 and success==4
    print('72 native peer schedules, four positive common-policy worlds at the exact usable cut')
    print('earlier required receive can consume the one usable byte; a later truthful bit does not restore deadline')
    print('separate policies, retained old report and diagnostic; authored formation dynamics and clock')

if __name__=='__main__':main()
