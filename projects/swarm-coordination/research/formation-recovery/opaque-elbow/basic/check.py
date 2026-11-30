from pathlib import Path
from subprocess import check_output
from math import sqrt
from radio_io import Radio
HERE=Path(__file__).resolve().parent

def check(adapt,cut):
    lines=check_output([HERE/'plant',str(adapt),str(cut)],text=True).splitlines()
    records=[list(map(float,l.split())) for l in lines]
    minD,maxD,maxH,lateH,v=records[-1]
    assert v<=1.001 and maxD<=1.000001
    assert abs(minD-(1 if adapt else 1/sqrt(2)))<1e-6
    assert abs(maxH-(1/(2*sqrt(2)) if adapt else .25))<1e-6
    r=Radio(5)
    try:
        outcomes=[]
        for j,(i,a,b,h,reported) in enumerate(records[:-1],1):
            assert h==h and (a*b/(a+b) <= (.3 if i>=cut else .375))==bool(reported)
            z=r.send(str(j/8),"A","B",b"R",not bool(reported))
            assert z[:3]==(1,int(reported),b"R" if reported else None)
            outcomes.append(z[1])
        assert r.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
        return outcomes,lateH
    finally:r.close()

def main():
    assert check(0,512)[0]==[1,1,1]  # but collision clearance does not hold
    early,eh=check(1,512);late,lh=check(1,3584)
    assert early==[1,0,1] and late==[1,1,1] and eh>.3>lh
    print("three native elbows; adaptive clearance, early versus late sight loss, separate G")
if __name__=="__main__":main()
