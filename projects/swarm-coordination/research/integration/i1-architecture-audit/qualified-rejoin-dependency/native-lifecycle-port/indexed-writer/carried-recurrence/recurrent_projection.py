"""Drop only empty routing incidences, not incarnation or obligations."""
from audit import Projection, CachedAccount

class BoundedProjection(Projection):
    pruned=0
    def admit(self,batch):
        impacted=super().admit(batch)
        # The incoming writer events name every address for which the
        # inherited projection touched the reverse map. Empty keys are
        # representational only; the forward row and allocation remain.
        for name in {address for op,_,address in batch.events
                     if op in ('birth','retire','add','remove')}:
            if name in self.reversed and not self.reversed[name]:
                del self.reversed[name]
                self.pruned+=1
        return impacted

class BoundedCache(CachedAccount):
    def value(self,b):
        p=self.projection
        if not p.healthy:raise ValueError("no qualified source head")
        if b not in self.stored:
            assert b in p.active
            self.stored[b]=(p.active[b],tuple(sorted(
                  (e,p.target(e)) for e in p.reversed.get(b,()))))
            self.built+=1
        return self.stored[b]

if __name__=='__main__':
    from compare import ModeBench
    x=ModeBench(8,True)
    try:
        a=Projection(*x.snap());b=BoundedProjection(*x.snap())
        expected=len(b.reversed)
        changes=0
        for i in range(128):
            who=f'Current{i}'
            for op in (f'bind {who} Duty0',f'on {who}',f'off {who}'):
                batch=x.op(op)
                assert a.admit(batch)==b.admit(batch)
                assert a.affected==b.affected
                assert a.active==b.active and a.rows==b.rows
                changes+=1
            assert len(b.reversed)==expected
        assert len(a.reversed)==expected+128
        assert b.rows==x.snap()[0]
        print(changes,'actual native changes; shared results, keys',len(a.reversed),len(b.reversed))
    finally:x.close()
