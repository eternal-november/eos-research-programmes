from fractions import Fraction as F

def sin(t):return 2*t/(1+t*t)
def residual2(t,c,A):return 4*A*A*(1-(t-c)**2/((1+t*t)*(1+c*c)))
def witness(L,n):
    assert 0<L<=F(1,10) and n>=1
    a=L/2;h=a/n;s=h*h
    A=(1+s/4)/2
    eta=s*s/(3*128**2)
    # A rational strengthening of the antecedent cover margins.
    assert (1+s/4)**2*(1-25*s/64)>(1+s/64)**2
    assert (1+s/4)**2*(1-s/F(10201,10000))<1
    assert s/128 < sin(a)-sin(a-h/8)
    assert 3*eta==(s/128)**2
    centers=[a+(i+F(1,2))*h for i in range(n)]
    assert all(residual2(0,c,A)<1 for c in centers)
    for i,t in enumerate(centers):
        assert sin(t)>sin(a)
        for j,c in enumerate(centers):
            assert (residual2(t,c,A)>1)==(i==j)
    return n*n

if __name__=="__main__":
    print(sum(witness(L,n) for L in [F(1,10),F(1,50),F(1,1000)]
              for n in range(1,65)),"exact center checks across 3 yaw widths and n=1..64")
