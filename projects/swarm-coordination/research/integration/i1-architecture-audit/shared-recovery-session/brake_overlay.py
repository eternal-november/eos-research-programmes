from pathlib import Path
s=Path("test_restart.py").read_text()
def patch(x,y):
    global s
    assert s.count(x)==1
    s=s.replace(x,y)
patch("from bridge_only import compile_check,dispatch","from bridge_only import compile_check,dispatch\nfrom brake_hooks import Durable")
patch('''        with Replaceable(arm,ordinary if binding=="direct" else dispatch) as c:''','''        kind=Replaceable if binding=="direct" else Durable
        with kind(arm,ordinary if binding=="direct" else dispatch) as c:''')
patch('''                outstanding(root/"sent",db,claim,erased,point)''','''                if isinstance(c,Durable):c.prepare(claim)
                outstanding(root/"sent",db,claim,erased,point)''')
patch('''                assert kind==("fresh recovery" if point=="before" else "read original")''','''                assert kind==("fresh recovery" if point=="before" else "read original")
                if isinstance(c,Durable):c.settled(restored,y)''')
Path("test_joined_restart.py").write_text(s)
