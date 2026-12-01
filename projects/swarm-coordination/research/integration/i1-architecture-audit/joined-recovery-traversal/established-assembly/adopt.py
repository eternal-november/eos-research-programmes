"""Exact sites only; native index sees no input absent from an original actor."""
from pathlib import Path

def build(name,recheck):
    p=Path('held')/f'{name}.py'
    s=p.read_text()
    def change(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    first='waiting=False\n' if recheck else 'history=None\n'
    new=first+"""index=None
if role=='new' and kind=='native-rifl':
    from native_index import ScopedIndex
    index=ScopedIndex(key)
"""
    # waiting=False also occurs after a reply. Anchor in top-level lines.
    change('\n'+first, '\n'+new)
    if recheck:
        change('    return action\n',"""    if index:index.enter(action,note)
    return action
""")
        old="        body=note if action=='replay-receipt' else exact if action=='apply-live' and terminal(exact) else None"
    else:
        old="        history=note if action=='replay-receipt' else None"
        change(old,old+"\n        if index:index.enter(action,history)")
        old="        body=history if action=='replay-receipt' else exact if action=='apply-live' and terminal(exact) else None"
    change(old,old+"\n        if index:body=index.consume(action,body)")
    p.write_text(s)

if __name__=='__main__':
    build('actor',False)
    build('recheck_actor',True)
