from live import BASE,partition,adequate

def supports_first(banned):
    return {i: {a:[(h,j) for h in range(4) if h not in banned for j in range(4)
                            if adequate(W,h,j)] for a,W in partition(BASE,i,"id").items()}
            for i in range(4)}

def winning(banned):
    return {k:{a:p[0] for a,p in v.items()}
            for k,v in supports_first(banned).items() if all(v.values())}

if __name__=="__main__":
    a,b=winning({0}),winning({1})
    assert set(a)=={1} and set(b)=={0}
    assert not (set(a)&set(b))
    print("Side duty occupies hold-domain 0: only first read 1 works",a)
    print("Side duty occupies hold-domain 1: only first read 0 works",b)
    print("Fresh side-mode receipt after the first read is too late; deferral may help only if deadline permits")
