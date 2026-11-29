"""Same-deadline observation test. Reachability is over shared case histories."""
from itertools import product

def family(retry,loss):
    crash = (0,1,2) if retry=="unbounded" else (0,1) if retry=="one-retry" else (0,)
    for old,c,x in product((False,True),crash,(False,True) if loss else (False,)):
        tested=c<(2 if retry!="single" else 1)
        delivered=tested and not old and not x
        yield old,delivered,(c,x)

def conclude(rows,tag):
    values=frozenset(old for old,v,_ in rows if v==tag)
    return next(iter(values)) if len(values)==1 else None

def direct(retry,loss,tag):
    if tag:return False
    if retry in ("single","one-retry") and not loss:return True
    return None

def main():
    for retry,loss,tag in product(("single","one-retry","unbounded"),(False,True),(False,True)):
        r=list(family(retry,loss))
        assert conclude(r,tag)==direct(retry,loss,tag),(retry,loss,tag,r)
    print("exact shared source supports and direct absence rule match at 12 contexts")
if __name__=="__main__":main()
