"""Executable boundary of the candidate's actual one-cut core, not a new plant."""
import argparse
import importlib.util
from pathlib import Path
import sys

parser=argparse.ArgumentParser()
parser.add_argument('inputs',type=Path)
a=parser.parse_args()
# audit.py separately checks every hash in INPUTS.tsv.
assert (a.inputs/'core.py').is_file()
spec=importlib.util.spec_from_file_location('frozen_i1_core',a.inputs/'core.py')
c=importlib.util.module_from_spec(spec); sys.modules[spec.name]=c; spec.loader.exec_module(c)
E,R,F,U=c.Event,c.Row,c.Fragment,c.Use

# Two local certificates each preserve its own paid effect, but share
# one quota. Same timestamped state, distinct serialized events.
cap=('receiver','R')
old=E(2,0,uses=(U(cap,1,1,8),),paid=('old',))
new=E(2,1,uses=(U(cap,1,1,8),),paid=('new',))
late=E(11,0,uses=(U(cap,1,1,8),),paid=('new',))
row=lambda base,opts:R((),frozenset(),base,opts)
assert c.check(row((),{'a':(old,)}),'a',0,{'old':2})
assert c.check(row((),{'a':(new,)}),'a',0,{'new':2})
r=row((old,),{'now':(new,),'later':(late,)})
assert c.admitted([r],'successor',0,{'old':2,'new':11},('now','later'))=={():('later',)}
print('Actual core rejects separately admissible joint debit; it preserves both paid effects via deferred action')

# A real receipt does not itself license a claimed terminal effect.
claim=R(((0,'successor','completed'),),frozenset({'accepted'}),
        (),{'reuse':()})
done=R(claim.receipts,claim.facts,(E(1,0,paid=('old',)),),claim.options)
assert c.view(claim,'successor',0)==c.view(done,'successor',0)
assert c.check(done,'reuse',0,{'old':2}) and not c.check(claim,'reuse',0,{'old':2})
assert c.admitted([done,claim],'successor',0,{'old':2},('reuse',))=={((0,'completed'),):()}
print('Actual core can separate paid effect from received completion; producer must supply occurrence histories')

# Two compatible history branches, each with a different sufficient delivery cut.
# An option synthesized in the visible information cell cannot peek at hidden supplier.
b0=row((),{'set-a':(E(2,0,paid=('old',)),)})
b1=row((),{'set-b':(E(2,0,paid=('old',)),)})
assert all(c.check(w,n,0,{'old':2}) for w,n in ((b0,'set-a'),(b1,'set-b')))
assert c.admitted([b0,b1],'successor',0,{'old':2},('set-a','set-b'))=={():()}
print('Historical support passes a pair of omniscient choices but fails the local cut')

# The join API enforces set agreement of supplied tags, not source-valid
# pairing. A coarse same-name binding introduces cross histories even
# when each genuine branch is executable. Fix is to certify the pairing,
# not to reveal the tag to the controller or silently eliminate rows.
def fragments(binding_a,binding_b):
    left=[F((binding_a,),(),frozenset({'grant-a'}),()),
          F((binding_b,),(),frozenset({'grant-b'}),())]
    right=[F((binding_a,),(),frozenset(),(E(2,0,need=frozenset({'grant-a'}),paid=('old',)),)),
           F((binding_b,),(),frozenset(),(E(2,0,need=frozenset({'grant-b'}),paid=('old',)),))]
    return left,right
jo=lambda a,b:c.join(*fragments(a,b),{'keep':()})
assert c.admitted(jo('a','b'),'successor',0,{'old':2},('keep',))=={():('keep',)}
assert c.admitted(jo('coarse','coarse'),'successor',0,{'old':2},('keep',))=={():()}
print('Source-valid binding admits useful service; set agreement on coarse tags is not a pairing proof')
