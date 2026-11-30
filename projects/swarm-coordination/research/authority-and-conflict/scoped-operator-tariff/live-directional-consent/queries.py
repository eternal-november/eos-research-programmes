"""Local permission queries, not a pricing or truthfulness protocol."""
from itertools import product

def typed(N,lower,upper):
    lo,hi=1,N
    log=[]
    while lo<=hi:
        test=(lo+hi)//2
        left=(lower<=test)
        right=(test<=upper)
        log.append((test,left,right))
        if left and right:return test,log
        if not left and not right:return None,log
        if not left:lo=test+1
        else:hi=test-1
    return None,log

def joint(N,l,u):
    for p in range(1,N+1):
        if l<=p<=u:return p,p
    return None,N

def main():
    cases=0
    for N in range(1,65):
        worst=worstjoint=0
        for L,U in product(range(1,N+2),range(N+1)):
            a,path=typed(N,L,U)
            b,c=joint(N,L,U)
            assert (a is None)==(b is None)
            assert a is None or (L<=a<=U and path[-1][1:]==(True,True))
            worst=max(worst,len(path));worstjoint=max(worstjoint,c)
            cases+=1
        assert worst==N.bit_length() and worstjoint==N
    print(f"{cases} exact legal-interval queries with empty and singleton cases")
    print("31 prices: 5 worst-case directional rounds vs 31 combined-denial rounds with lawful witness required")
    for cap in (4,5,6):
        room=cap-4
        print(f"first modeled window at cap {cap}: one private AND response {'fits' if room>=1 else 'does not fit'}; two direction-bearing responses {'fit' if room>=2 else 'do not both fit'}")
if __name__=="__main__":main()
