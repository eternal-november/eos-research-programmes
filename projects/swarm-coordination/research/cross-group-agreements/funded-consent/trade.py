"""Small private-type governance contract, exact thresholds plus LP."""
from itertools import product,combinations
from fractions import Fraction as F
CELLS=((0,0),(0,1),(1,0),(1,1))

def lp(cost,value,K=None,allocation=None):
    from scipy.optimize import linprog
    # x0..x3 = probability; b0..b3 = expected charge;
    # s0..s3 = expected compensation; all settlements zero on no trade.
    # Payment per actual trade is constant within each report pair.
    A=[];D=[]
    def row(items,upper=0):
        z=[0]*12
        for i,w in items:z[i]+=w
        A.append(z);D.append(upper)
    for i,(c,v) in enumerate(CELLS):
        # Per-completion IR/affordability and nonnegative subsidy.
        row(((i,-value[v]),(4+i,1)))
        row(((i,cost[c]),(8+i,-1)))
        row(((4+i,1),(8+i,-1)))
        if K is not None:row(((8+i,1),(4+i,-1),(i,-K)))
        # DSIC tested at both values and both costs with the
        # other report held fixed.
        j=CELLS.index((c,1-v));l=CELLS.index((1-c,v))
        row(((4+i,1),(4+j,-1),(i,-value[v]),(j,value[v])))
        row(((8+l,1),(8+i,-1),(l,-cost[c]),(i,cost[c])))
    w=[-(value[v]-cost[c]) for c,v in CELLS]+[0]*8
    # The admission envelope rules out transfers that destroy joint value.
    bounds=([(0,1),(0,1),(0,0),(0,1)] if allocation is None else [(i,i) for i in allocation])+[(0,None)]*8
    if K is None:w=[0]*4+[-1]*4+[1]*4
    return linprog(w,A_ub=A,b_ub=D,bounds=bounds,method='highs')

def terms(c,v,K,coin,mode='lottery'):
    assert c in (0,2) and v in (1,3) and 0<=coin<8
    if mode=='posted':
        return (F(1),F(1)) if c<=1<=v else None
    if c==2 and v==1:return None
    if c==0 and v==3:return (F(3-K,2),F(3+K,2))
    if F(coin,8)>=(3+K)/4:return None
    return (F(v-1 if c==2 else 1),F(v-1 if c==2 else 1))

def expected_utility(cost,value,c,v,K,mine,side):
    u=F(0)
    for coin in range(8):
        t=terms(mine if side=='S' else c,v if side=='S' else mine,K,coin)
        if t:u+=t[1]-cost if side=='S' else value-t[0]
    return u/8

def main():
    n=0
    for c0,v0,c1,v1 in combinations(range(9),4):
        cost=(c0,c1);value=(v0,v1)
        p=lp(cost,value,None,(1,1,0,1))
        assert p.success and abs(p.fun-(c1-v0))<1e-8
        n+=1
    best=0
    for a,b,d in product((0,1),repeat=3):
        rr=lp((0,2),(1,3),0,(a,b,0,d))
        if rr.success:best=max(best,-rr.fun)
    assert best==4
    for k in range(9):
        K=F(k,8);r=lp((0,2),(1,3),float(K))
        assert r.success and abs(-r.fun/4-float((9+K)/8))<1e-8
    for c,v,K in product((0,2),(1,3),(F(0),F(1,2),F(1))):
        assert expected_utility(c,v,c,v,K,c,'S')>=expected_utility(c,v,c,v,K,2-c,'S')
        assert expected_utility(c,v,c,v,K,v,'B')>=expected_utility(c,v,c,v,K,4-v,'B')
        for coin in range(8):
            t=terms(c,v,K,coin)
            if t:assert 0<=t[1]-t[0]<=K and c<=t[1] and t[0]<=v
    print(n,'strictly interlaced type grids match the minimum central escrow')
    print('The exact lottery frontier is (9+K)/8 expected gains; the deterministic balanced benchmark is 1')
    print('The eight-point lotteries pass expected dominant incentive, realized participation and hard escrow caps')
if __name__=='__main__':main()
