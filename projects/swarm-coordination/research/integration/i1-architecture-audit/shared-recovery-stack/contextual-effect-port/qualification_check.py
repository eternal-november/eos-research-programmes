"""Check the narrow import, including its exact coverage and trust boundary."""
from dataclasses import replace
from catalogue import Context,Catalogue
from native import start,transitions,view
from checked_source import certified_default,INTERFACE,SOURCE,tables
from source_qualification import qualify,QualificationError,RegisteredCover,QualifiedCatalogue
from causal_port import CausalPort
from dataclasses import dataclass

tests={key:(lambda s,k=key:s[k],lambda s,k=key:s[k])
       for key in ('event','charged','receiver')}
old={'a':{'event':'refused','charged':1,'receiver':'r'}}
small={'q':old['a']}
r={'a':'q'}
assert qualify('native','export',old,small|{'private-duplicate':old['a']},r,tests)

for target,relation,want in (
    (small,{},'undefined-native-comparison'),
    ({'q':old['a']|{'charged':0}},r,'primitive-test-not-reflected'),
    (small|{'phantom':old['a']|{'event':'settled'}},r,'unattained-target-profile')):
    try:qualify('native','export',old,target,relation,tests)
    except QualificationError as e:assert e.args[0][0]==want
    else:raise AssertionError('unwarranted export accepted')

proof=certified_default()
ctx=Context(SOURCE,'timely','declared',4)
gate=RegisteredCover((INTERFACE,),{INTERFACE:proof},4)
assert not gate.assemble({INTERFACE:Catalogue(ctx)},'timely').joined(start())
assert not gate.assemble({INTERFACE:QualifiedCatalogue(replace(proof),INTERFACE,ctx)},'timely').joined(start())
assert not gate.assemble({INTERFACE:QualifiedCatalogue(proof,INTERFACE,ctx)},'late').joined(start())
assert not gate.assemble({INTERFACE:QualifiedCatalogue(proof,INTERFACE,replace(ctx,deadline=3))},'timely').joined(start())
assert gate.assemble({INTERFACE:QualifiedCatalogue(proof,INTERFACE,ctx)},'timely').joined(start())
# A source may emit the authentic same public view but try to attach a
# prefiltered set. The port derives the whole local information class.
ambiguous=frozenset(n for s in start() for n in transitions(s,1,'declared'))
one=next(iter(ambiguous))
assert len(ambiguous)==2 and all(view(z,'late')==view(one,'late') for z in ambiguous)
@dataclass(frozen=True)
class Seen:
    schema: str='late'
    view: tuple=view(one,'late')
    belief: frozenset=frozenset((one,))

class Sender:
    def context(self,cut):
        assert cut==2
        return Seen()

gate=CausalPort(Sender(),(INTERFACE,),{INTERFACE:proof},proof,ambiguous,4)
assert gate.current_context(2).belief==ambiguous
_,raw,_=tables()
assert {row.kind for row in raw.values()}=={'denied','applied','exceeded-gap'}
print('native rows',proof.raw_count,'states',len(proof.complete_states),
      'primitive tests',','.join(proof.reflection.tested),
      'all refusal/unsafe/actual rows preserved; unqualified exports fail closed')
