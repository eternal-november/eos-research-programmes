"""Same risk interface at an existing effect port, without relaxing its guard."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from qualify_effect import observers
from reveal_source_cut import replay,follow
from consumer_port import installed_contract
from risk_port import Receipt,Port

class LocalRisk:
    def __init__(self,references,trial,deadline,p,old_field,new_field):
        self._root=object()
        self._policy=(old_field,new_field)
        cond=defaultdict(list)
        pairs=[]
        for r,t,w in zip(references,trial,(1-p,p)):
            q,v=observers(r,deadline),observers(t,deadline)
            a,b=q[old_field]!=v[old_field],q[new_field]!=v[new_field]
            row=(w,a,b)
            cond[t.visible].append(row)
            pairs.append(row)
        self.actual=sum(w for w,a,b in pairs if a or b)
        self.visible=frozenset(cond)
        self.worst_visible=max(sum(w for w,a,b in cell if a or b)/sum(w for w,_,_ in cell)
                               for cell in cond.values() if sum(w for w,_,_ in cell))
        self.m=(tuple((sum(w for w,_,_ in b),sum(w for w,x,_ in b if x),
                       sum(w for w,_,y in b if y)) for b in cond.values()),)
        self.extra=Receipt(self._root,self._policy,'new-outside-old',
                           (sum(w for w,a,b in pairs if b and not a),))
        self.cover=all(a or not b for _,a,b in pairs) # all raw rows, even zeros
        if self.cover:self.inclusion=Receipt(self._root,self._policy,'covered-by-old',())
    def accept_margins(self,p,m):
        return p==self._policy and m is self.m
    def accept_receipt(self,p,r):
        return (p==self._policy and r.root is self._root and r.policy==p and
                (r is self.extra or (self.cover and r is self.inclusion)))
    def evaluate(self):
        port=Port(self,Q(1,2))
        exact=port.check(self._policy,self.m,self.extra)
        assert exact[1]==self.actual
        upper=port.check(self._policy,self.m)
        assert upper[1]>=self.actual
        if self.cover:
            assert port.check(self._policy,self.m,self.inclusion)==exact
        return exact,upper

def check():
    rows=replay()
    portals={g['gate']:g for g in map(json.loads,Path('PORTAL.jsonl').read_text().splitlines())}
    guards=installed_contract(rows,portals)
    fields=['old exact receipt','continued effect and timing']
    seen={}
    checked=0
    positives={}
    for gate,death,mode,p,f in product((0,1),('before','after'),
            ('wide','narrow','cumulative'),(Q(0),Q(1,7),Q(1,2),Q(6,7),Q(1)),fields):
        refs=[rows[gate,s,'wide','effect',death] for s in (0,1)]
        acted=[rows[gate,s,mode,'bounded',death] for s in (0,1)]
        d=portals[gate]['hulls'][1][1]+75000
        audit=LocalRisk(refs,acted,d,p,'on-time gate service',f)
        exact,upper=audit.evaluate()
        checked+=1
        if p==Q(1,2):
            key=(mode,f)
            expected=(str(exact[1]),str(upper[1]),audit.cover,str(audit.worst_visible))
            if key in seen:assert seen[key]==expected
            else:seen[key]=expected
            if f=='old exact receipt':positives[gate,death,mode]=audit
    assert seen[('wide','old exact receipt')]==('1/2','1',True,'1/2')
    assert seen[('narrow','old exact receipt')]==('0','0',True,'0')
    assert seen[('narrow','continued effect and timing')]==('1/2','1/2',False,'1')
    assert seen[('cumulative','continued effect and timing')]==('0','0',True,'0')

    # Keep existing action authorization: the risk certificate cannot turn
    # a sometimes-invalid old exact receipt into a universally exact one.
    tested=0
    with TemporaryDirectory() as tmp:
        for g,phase,mode,death in product(portals,(0,1),('wide','narrow','cumulative'),
                                          ('before','after')):
            audit=positives[g,death,mode]
            def authorize(request,holds,observed):
                assert observed in audit.visible
                exact,upper=audit.evaluate()
                allowed='old exact receipt' in guards[request,holds,observed]
                # Evaluate the scoped ex ante audit at the actual callback.
                # It is not an authority to relax the hard receipt guard.
                if mode=='wide':assert exact[0] and not upper[0] and not allowed
                return allowed
            row=follow(Path(tmp)/str(tested),portals[g],phase,mode,'bounded',death,
                       authorize=authorize)
            assert (row is None)==(mode=='wide')
            if row:
                ref=rows[g,phase,'wide','effect',death]
                assert row.original==ref.original
            tested+=1
    return {'ownership cases':checked,'actuator guards unchanged':tested,
            'at half: exact, marginal, covered, worst conditioned cue':[
              [list(k),list(v)] for k,v in sorted(seen.items())]}
if __name__=='__main__':print(json.dumps(check(),sort_keys=True))
