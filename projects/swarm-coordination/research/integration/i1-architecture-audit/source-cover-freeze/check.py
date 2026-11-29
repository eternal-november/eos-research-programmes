from native import initial
from search import direct,make
from itertools import product
b=frozenset({initial})
for grade,mode in product(("loss_omitted","both_effects","early_terminal","deadlock"),
                         ("masked","distinguished")):
    result=make(mode,grade)(b)
    assert result==direct(b,grade,mode)
    assert result==(("issue",) if grade=="loss_omitted" else ())
    print(grade,mode,result)
