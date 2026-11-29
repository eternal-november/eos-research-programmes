"""The reported outcome of a qualified local effect, not a planned branch."""
from dataclasses import replace
from brake import step
from causal_port import CausalPort
from checked_source import certified_default,INTERFACE
from native import start,CAP
from physical import Actuator
from qualified_receipts import SourceReceipts,Unqualified

def condition(model,states,seen):
    return frozenset((x,mark) for x,mark in states
                     if model.observe(x,seen.schema)==seen.view)

def idle_successors(states,side,idle):
    # An information-grade receipt is not source-side authorization for a
    # different object or generation. This grammar has exactly one slot pair.
    if (side.claimant,side.slot,side.generation,side.action)!=(('independent-stop'),0,0,1):
        raise Unqualified('wrong independent result')
    if (idle.slot,idle.generation)!=(1,2) or not states:
        raise Unqualified('wrong idle or no captured precursor')
    cut=idle.slot+1
    out=set()
    for x,tag in states:
        if x.phase!=cut or x.side:raise Unqualified('wrong pre-event state')
        # Keep complete paired possible histories. First the independent
        # result, then the already committed main idle relation.
        q=replace(x,side=True)
        y=step(q.speeds,0,False,True)
        out.add((replace(q,phase=cut+1,speeds=y),tag or abs(y[2])>CAP))
    return frozenset(out)

class HistoryPort(CausalPort):
    def __init__(self,s):
        model=certified_default()
        super().__init__(s,(INTERFACE,),{INTERFACE:model},model,start(False),4)
        self.marked=frozenset((x,False) for x in self.frontier)
        self.receipts=SourceReceipts(s)
        self.last_read=None

    def current_context(self,cut):
        seen=self.source.context(cut)
        marks=condition(self.model,self.marked,seen)
        # Any unresolved bad possibility blocks the intact prefix guarantee.
        # Never delete possible worlds merely because the certificate fails.
        okay=marks and all(not bad and x in self.model.complete_states for x,bad in marks)
        return replace(seen,belief=frozenset(x for x,_ in marks) if okay else frozenset())

    def commit(self,ctx,policy,cut):
        out=super().commit(ctx,policy,cut)
        if out is not None:
            self.marked=frozenset((y,old or abs(y.speeds[2])>CAP)
                                 for x,old in self.marked if x in ctx.belief
                                 for y in self.model.successor(x,out.action))
            assert self.frontier=={y for y,_ in self.marked}
        return out

    def replay_idle(self):
        with self.source.effect_boundary():
            return self._replay_idle()

    def _replay_idle(self):
        stamp,view=self.receipts.read_before()
        evidence=self.receipts.read_idle(stamp)
        # Reconstruct the bound prefix from the registered complete initial
        # carrier and native root receipt. Do not let a caller choose worlds.
        states=frozenset((y,False) for x in start(False)
                          for y in self.model.successor(x,1)
                          if self.model.observe(y,'late')==view)
        product=idle_successors(states,*evidence)
        if self.last_read is not None and self.last_read!=(view,evidence):
            raise Unqualified('cannot replay a different observer predecessor')
        self.last_read=(view,evidence)
        self.marked=product
        self.frontier=frozenset(x for x,_ in product)
        return product


class ObservedActuator(Actuator):
    def independent(self,ctx,cut):
        if cut!=2 or ctx.schema!='late' or ctx.view[3] or not ctx.belief:
            return super().independent(ctx,cut)
        # ContextualPort.run already holds the physical effect boundary. The
        # old branch is unchanged up to its two component effects (in order);
        # it no longer treats the refused main candidate as an empty history.
        port=self.history
        receipts=port.receipts
        stamp=ctx.effect_stamp
        receipts.capture_late(stamp,ctx.view[1])
        super().independent(ctx,cut)
        receipts.offer_idle(stamp)
        self.step(cut,0,False,stamp)
        port._replay_idle()
        return None
