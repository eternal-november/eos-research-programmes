"""A uniform effect-port adapter for releasing a time-bounded dependency."""
import ast
from json import dumps
import sys
from dataclasses import dataclass
from pathlib import Path
from hashlib import sha1

COMMON=Path(__file__).resolve().parent/'common'
sys.path.insert(0,str(COMMON))
from runtime import ContextualPort,export
from stack import Duty,Outcome,Proof
p=COMMON/'live_amendment.py'
data=p.read_bytes()
assert sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()=='367da7dd90ec969a1ff740ecfe467effd574e20c'
names={'Row','obstruction','delta'}
g={'dataclass':dataclass}
exec(compile(ast.Module(body=[n for n in ast.parse(data).body if getattr(n,'name','') in names],
                        type_ignores=[]),str(p),'exec'),g)

@dataclass(frozen=True)
class Residual:
    # Identity is a source/history identifier; end=None means a live
    # dependency with unknown last use. exact is separately auditable.
    identity: tuple
    end: int|None
    exact: object=None
    def clear(self,cut,after_exit):
        return self.end is not None and (self.end<cut or self.end==cut and after_exit)

class Source:
    def __init__(self,scope,residuals,side_cut,after_exit,boundary,apply,hold):
        self.scope=scope
        self.residuals=tuple(residuals)
        if not self.residuals or len({r.identity for r in self.residuals})!=len(self.residuals):
            raise ValueError('requires complete nonempty distinct source rows')
        self.after_exit=after_exit
        self.side_cut=side_cut
        self.effect_boundary=boundary
        self.apply=apply
        self.hold=hold
    def context(self,cut):
        duty=Duty(dumps(self.scope,separators=(',',':')),'release-clearance',cut)
        table={}
        for r in self.residuals:
            safe=r.clear(cut,self.after_exit)
            # This typed proof is about release only. It never returns
            # the optional historical reply or proves old work settled.
            witness=Proof(duty.subject,duty.kind,(r.identity,cut)) if safe else None
            table[r.identity]=Outcome(cut,safe,self.side_cut,witness)
        return export(self.scope,duty,cut,cut,tuple(table),{'release':table},g['Row'],
                      {'release':('release',self.scope,self.after_exit)})
    def execute(self,ctx,action,cut):
        assert action=='release' and ctx.revision==self.scope
        return self.apply()
    def independent(self,ctx,cut):
        return self.hold()

def use(src,cut):
    return ContextualPort(src,g['delta'],same_histories=lambda a,b:set(a.rows['release'])&set(b.rows['release'])).run(None,cut)

def exact_reply(rows):
    # Type never coerces timed clearance or the absence of a receipt to
    # either success or failure of the earlier action.
    vals={r.exact for r in rows}
    return next(iter(vals)) if len(vals)==1 else None
