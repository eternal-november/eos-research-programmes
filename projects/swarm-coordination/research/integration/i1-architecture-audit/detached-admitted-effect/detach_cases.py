
def main():
    count=Counter()
    with TemporaryDirectory() as t:
        root=Path(t)
        wcases=product(("history","pending-ok","pending-loss"),(0,1),(0,1),(4,5),("after","before"))
        for j,(a,shared,lost,cap,crash) in enumerate(wcases):
            w=Config(a,3,shared,lost,cap,3)
            for detach in (False,True):
                q=root/f"{j}-{int(detach)}";q.mkdir()
                A,S,Rcut,arrival=trial(q,w,True,1,crash,2,detach)
                expected=detach and a!="pending-loss" and not lost and 4+int(a=="pending-ok")<=cap
                assert bool(S)==expected and bool(arrival)==expected and Rcut==2
                assert A==(a!="pending-loss")
                if S:assert S==2+(crash=="before")
                count[detach]+=bool(S)
        q=root/"expiry";q.mkdir()
        assert trial(q,Config("history",2,0,0,4,3),True,1,"before",2,True)==(True,0,2,0)
    assert count[False]==0 and count[True]==12
    print("A compulsory early rebind formerly incompatible with the full floor now coexists in 12 of 48 matched profiles.")
    print("Rebind closes fresh intake. Only the one durable old effect may still finish across a pre-commit loss.")
    print("Expired or absent authority does not detach an unsettled effect. The earlier duties and native rebind remain preserved.")
if __name__=="__main__":main()
