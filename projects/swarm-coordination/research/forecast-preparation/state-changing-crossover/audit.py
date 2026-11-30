"""Audit retention without assuming its selection is independent of the mode."""
from assay import HERE,Radio,X,pop,F,Counter,subprocess,product,run

def execute(old,new,i,persist,cap,third=False):
    p=subprocess.Popen([HERE/'audit_gate',*map(str,old+new)],stdin=subprocess.PIPE,
                       stdout=subprocess.PIPE,text=True)
    n=Radio(cap)
    def plant(action):
        print(action,file=p.stdin,flush=True)
        return p.stdout.readline().strip()
    def send(t,s,r,payload):
        a=n.send(t,s,r,payload)
        assert a[0]==1
        return a[2]
    try:
        assert send('.01','P','C',b'KK')==b'KK'
        assert send('.10','A','C',bytes([i]))==bytes([i])
        a=int(plant('p '+str(i)))
        assert send('.20','J','Far',bytes([a]))==bytes([a])
        # Actual homing drive captures no extra result and occurs before reset.
        # Prior separately owed four-byte report leaves the audit's only legal
        # owner/receiver pair at cap five. Failed offers do not run the actuator.
        assert send('.205','B','Private',b'HHHH')==b'HHHH'
        admitted=send('.21','A','Private',b'T')
        if admitted:
            assert plant('t')=='home'
            assert send('.29','Side','Surface2',b'R')==b'R'
            assert plant('r' if persist else 's')=='reset'
            assert send('.37','B','C',bytes([i]))==bytes([i])
            b=int(plant('p '+str(i)))
            assert send('.45','J','Far',bytes([b]))==bytes([b])
            if third:
                # Only B owns a later assay request. Its four paid H bytes
                # and its second probe occupy its sender account already.
                extra=n.send('.55','B','C',bytes([1-i]))
                assert extra[:3]==(0,0,None)
        else:b=None
        assert send('.90','Side','B',b'GG')==b'GG'
        return a,b,tuple(n.tape)
    finally:
        p.stdin.close();assert p.wait(timeout=3)==0;p.stdout.close();n.close()

def model(cache,q,first,retention):
    t=Counter()
    for a,b in product(X,repeat=2):
        p=retention(a) if callable(retention) else retention
        for pers,w in ((True,p),(False,1-p)):
            if w:t[cache[a,b,first,pers]]+=pop(q)[a]*F(1,4)*w
    return dict(t)

def main():
    same={};cross={};tapes={};total=0
    for a,b,i,keep in product(X,X,range(2),(False,True)):
        u,v,t=execute(a,b,i,keep,5);total+=1
        assert (u,v)==(a[i],(a if keep else b)[i])
        k=i,u,v
        if k in tapes:assert t==tapes[k]
        tapes[k]=t
        same[a,b,i,keep]=(u,v)
        v=run(a,b,i,'separate',not keep)[0]
        assert v==(a[i],(a if keep else b)[1-i])
        cross[a,b,i,keep]=v;total+=1
    for a,i in product(X,range(2)):
        assert execute(a,a,i,True,4)[:2]==(a[i],None);total+=1
    for a,i in product(X,range(2)):
        assert execute(a,a,i,True,5,True)[:2]==(a[i],a[i]);total+=1
    lo,hi=F(3,20),F(13,20)
    qobs,lam=F(2,5),F(1,2)
    def selection(q):
        matched=qobs-(1-lam)/2
        return lambda x:matched/q if x[0]==x[1] else (lam-matched)/(1-q)
    for i in range(2):
        al,ah=(model(same,q,i,selection(q)) for q in (lo,hi))
        assert al==ah
        cl,ch=(model(cross,q,i,selection(q)) for q in (lo,hi))
        assert cl==ch
        assert 2*(al[(0,0)]+al[(1,1)])-1==lam
        assert cl[(0,0)]+cl[(1,1)]==qobs
    print(total,'native trials: repeat-lane audit identifies persistence but does not identify initial pairing')
    print('both fixed audit and crossover orders equate the two complete transcript laws')
    print('a third probe cannot be issued by the authorized sender after its paid workload')
    print('repeat drive uses one extra native receive byte and a measured simulated homing operation')
if __name__=='__main__':main()
