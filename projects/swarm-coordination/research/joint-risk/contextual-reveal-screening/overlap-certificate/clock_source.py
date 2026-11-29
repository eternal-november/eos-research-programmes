"""Private proof-side compiler for the pinned #939 discrete clock scorer."""
from fractions import Fraction as Q
from itertools import product
from risk_port import Receipt,Unqualified
import inherited as src

class Scope:
    """A trusted in-process source, not a signature scheme.

    Scope owns the actual event semantics and one fixed registered prior
    family. No phase, per-occurrence event flags or hidden bank are returned
    by the risk consumer interface. Certificate production itself sees the
    whole finite source and is not established for separate raw-data owners.
    """
    def __init__(self,portal,n,old,cell_mode,d):
        self._root=object()
        worlds=set(range(n))
        event=src.requests(portal,n)
        A=set().union(*(event(j,i) for i,j in enumerate(old)))
        x,y,*_=sorted(worlds-A)
        first=({x,*sorted(worlds-{x,y})[:n//2-1]} if cell_mode=='good'
            else {x,y,*sorted(worlds-{x,y})[:n//2-2]})
        self.cap=src.rho(n,A)
        self.reference=src.exact(n,A,event(d,n+1),(first,worlds-first),
                                 ((event(x,n),event(y,n)),)*2)
        self._scored={}
        self._issued={}
        self._reports={}
        for p in product(range(2),repeat=2):
            cells=(first,worlds-first)
            options=(event(x,n),event(y,n))
            B=event(d,n+1)|set().union(*(c&options[i] for c,i in zip(cells,p)))
            margins=[]
            excess=[]
            for omitted in range(n):
                main=worlds-{omitted}
                margins.append(tuple((Q(len(main&c),n-1),
                                      Q(len(main&c&A),n-1),
                                      Q(len(main&c&B),n-1)) for c in cells))
                excess.append(Q(len(main&(B-A)),n-1))
            self._reports[p]=tuple(margins)
            self._scored[p]=(tuple(excess),B<=A)
            self._issued[p,'new-outside-old']=Receipt(self._root,p,'new-outside-old',tuple(excess))
            if B<=A:
                self._issued[p,'covered-by-old']=Receipt(self._root,p,'covered-by-old',())
    def policies(self):
        return tuple(self._reports)
    def margins(self,p):
        return self._reports[p]
    def exact(self,p):
        return self._issued[p,'new-outside-old']
    def covered(self,p):
        return self._issued.get((p,'covered-by-old'))
    def accept_margins(self,p,m):
        return p in self._reports and self._reports[p] is m
    def accept_receipt(self,p,r):
        return r.root is self._root and r.policy==p and self._issued.get((p,r.grade)) is r
