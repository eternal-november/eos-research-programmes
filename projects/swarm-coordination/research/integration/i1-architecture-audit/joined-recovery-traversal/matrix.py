"""Predeclared joined workload envelope; no held-out cases are selected here."""
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
from joined import first,continue_after

def prefix_opens(old,mode,cut):
    return (mode=='success' or (mode=='revoked' and old)) and cut=='separate'

def registered():
    for old,peer,mode,cut in product((False,True),(False,True),first.MODES,('tight','separate')):
        tail=product(('before','inside','after','never'),(False,True),(False,True),
                     ('stale','charged','erased','valid')) if prefix_opens(old,mode,cut) else (
                         ('never',True,True,'valid'),)
        for args in tail:
            yield old,peer,mode,cut,*args

def main():
    n=counter=locally=opened=armed=short=long=0
    for old,peer,mode,cut,when,hold,alternate,permit in registered():
        with TemporaryDirectory() as where:
            outcomes=[]
            for name in ('checked','direct'):
                root=Path(where)/name;root.mkdir()
                outcomes.append(first.trial(root,old,peer,mode,cut,name,
                    continue_after(root,when,hold,alternate,permit)))
            assert outcomes[0]==outcomes[1],(old,peer,mode,cut,when,hold,alternate,permit)
        x=outcomes[0]
        assert x[0][1],x
        assert x[1]==prefix_opens(old,mode,cut)
        start,tail=x[-1]
        assert start==(x[1] and permit=='valid')
        arrival=tail[0] if tail else None
        expected=(3 if hold and when!='before' else 31 if alternate else None) if start else None
        assert arrival==expected
        n+=1;locally+=x[0][0];opened+=x[1];armed+=start;short+=arrival==3;long+=arrival==31
        if permit=='charged':
            assert any(row.startswith('11.875 P J 44') and out[2]==b'D' for row,out in x[5])
            assert any(row.startswith('12.875 P J 56') and out[2] is None for row,out in x[5])
    assert (n,locally,opened,armed,short,long)==(426,390,384,96,36,30)
    print('426 paired joined histories: 36 short completions, 30 authorized detours, 360 no completed traverse')
    print('right local service always; left local 390; shared route acceptance 384; new permit consumption 96')
    print('every prefix rejection has a reachable run; every permitted continuation combination is paired')
if __name__=='__main__':main()
