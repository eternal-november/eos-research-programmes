"""Calendar source adapter for the unchanged contextual effect port."""
import ast
from hashlib import sha1
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent/'prior'
sys.path.insert(0,str(ROOT))
from runtime import ContextualPort, export
from source_qualification import qualify,QualificationError
from stack import Duty,Outcome,Proof
from compose import compare,tail_on_supplier_clock
from writers import txn, SOURCE
from verify import physical

def pinned_delta():
    # Identical definition bodies from old audit, without executing its
    # fixture imports or entrypoint. AST nodes compile without rewriting.
    path=ROOT/'live_amendment.py'
    raw=path.read_bytes()
    assert sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()=='367da7dd90ec969a1ff740ecfe467effd574e20c'
    names={'Row','obstruction','delta'}
    tree=ast.parse(raw)
    keep=[n for n in tree.body if getattr(n,'name','') in names]
    assert {n.name for n in keep}==names
    from dataclasses import dataclass
    g={'dataclass':dataclass}
    exec(compile(ast.Module(body=keep,type_ignores=[]),str(path),'exec'),g)
    return g['Row'],g['delta']
Row,delta=pinned_delta()

def reflected(entries,offsets,slots):
    raw={}
    output={}
    for n in slots:
        for e in entries:
            for o in offsets:
                endpoint,got=physical(e,o,n)
                raw[n,e,o]=(endpoint,got==8,n)
                expected=tail_on_supplier_clock(e,o,n)
                output[n,e,o]=(expected,expected<=8,n)
    tests={k:((lambda r,i=i:r[i]),(lambda r,i=i:r[i]))
           for i,k in enumerate(('clear-endpoint','rebind-by-8','side-slot'))}
    qualify('pinned-1114-native','calendar',raw,output,{i:i for i in raw},tests)
    return output

DUTY=Duty('release-dependency','certified hold endpoint',8)
class Supplier:
    def __init__(self,s,menu,offsets=(0,1,2),arrival=None):
        self.db=s
        self.menu=tuple(sorted(menu,reverse=True))
        self.offsets=offsets
        self.arrival=arrival
    def effect_boundary(self):
        return txn(self.db)
    def context(self,cut):
        old,cur,rev=self.db.execute('select * from supplier').fetchone()
        entries=(3,4) if old else (3,)
        # Complete declared cover is generated independently from the
        # supplied candidates. A hard case cannot disappear from a row.
        hs=tuple((e,o) for e in entries for o in self.offsets
                 if self.arrival is None or e+o==self.arrival)
        table=reflected(entries,self.offsets,self.menu)
        outcomes={}
        for n in self.menu:
            worlds={}
            for h in hs:
                endpoint,success,side=table[n,*h]
                worlds[h]=Outcome(8,success,side,
                  Proof(DUTY.subject,DUTY.kind,(endpoint,h)) if success else None)
            outcomes[n]=worlds
        return export((rev,cur),DUTY,cut,7,hs,outcomes,Row,
                      {n:('move-reservation',n,'map-generation-8') for n in self.menu})
    def independent(self,ctx,cut):
        # No amendment was made; this is the writer's existing reservation.
        return self.db.execute('select slot from supplier').fetchone()[0]
    def execute(self,ctx,action,cut):
        (rev,cur)=ctx.revision
        assert self.db.in_transaction
        q=self.db.execute('update supplier set slot=?,revision=revision+1 where slot=? and revision=?',
                          (action,cur,rev))
        assert q.rowcount==1
        return action

def port(s,menu,offsets=(0,1,2),arrival=None):
    return ContextualPort(Supplier(s,menu,offsets,arrival),delta,
                         same_histories=lambda a,b:
                         set(next(iter(a.rows.values()))) & set(next(iter(b.rows.values()))))

class Portal(Supplier):
    def __init__(self,s,event):
        super().__init__(s,(7,))
        self.event=event
    def context(self,cut):
        old,slot,_=self.db.execute('select * from supplier').fetchone()
        p=self.event
        # Source-side gate. It neither supplies action advice nor grants
        # permission to bypass a previously consumed slot.
        if p is None or tuple(p[:3])!=SOURCE or len(p)!=4:
            raise QualificationError('unqualified')
        if cut!=5 or slot!=6 or type(p[3]) is not int or p[3]>cut:
            raise QualificationError('past or unsupported decision cut')
        if not any(e+o==p[3] for e in ((3,4) if old else (3,)) for o in self.offsets):
            raise QualificationError('incompatible')
        self.arrival=p[3]
        return super().context(cut)

def live_using_port(s,event,cut):
    x=ContextualPort(Portal(s,event),delta,same_histories=lambda *_:set())
    try:
        _,action,_=x.run(None,cut)
    except QualificationError as e:
        return str(e)
    return 'changed' if action is not None else 'would miss'
