from itertools import product
from stack import Duty, Proof, Outcome, select, reference
def main():
    d=Duty('owed','exact',6)
    q=Proof('owed','exact',('original result',))
    old=Proof('retired','exact',('original result',))
    terminal=Proof('owed','terminal',('both stopped',))
    scenarios=[Outcome(t,s,u,p) for t,s,u,p in product(range(4,8),(False,True),(None,1,2),(None,q,old,terminal))]
    count=0
    for a,b in product(scenarios,repeat=2):
        offers={'one':(a,b),'two':(b,a)}
        assert select(d,5,1,offers)==reference(d,5,1,offers)
        count+=1
    assert select(d,5,1,{'one':(Outcome(5,True,1,terminal),)}) is None
    try:select(d,5,1,{'one':(scenarios[0],),'two':()})
    except ValueError:pass
    else:raise AssertionError('missing history admitted')
    print('typed selector:',count,'direct comparisons; wrong kind, wrong identity, late/unsafe effect and missing support tested')
if __name__=='__main__':main()
