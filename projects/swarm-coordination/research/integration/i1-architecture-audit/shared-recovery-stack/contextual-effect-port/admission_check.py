from warehouse import Row
from runtime import export,ContextualPort
from stack import Duty,Outcome,Proof

duty=Duty('named','exact',3)
good=Outcome(3,True,2,Proof('named','exact',(1,)))
bad=Outcome(3,True,2,None)
support=('old-pending','old-paid')
args=(1,duty,3,2,support)
binding={'settle':('owner',1)}
for rows in ({'old-paid':good},{},
             {'old-paid':good,'old-pending':bad}):
    try:
        export(*args,{'settle':rows},Row,binding)
    except ValueError:
        pass
    else:raise AssertionError('coverage erasure accepted')
missing=export(*args,{'settle':{'old-pending':bad,'old-paid':good}},Row,binding)
assert ContextualPort.plan(missing,3) is None
valid=export(*args,{'settle':{'old-pending':good,'old-paid':good}},Row,binding)
assert ContextualPort.plan(valid,3).action=='settle'
print('declared-history erasures rejected; explicit negative branches prevent admission')
