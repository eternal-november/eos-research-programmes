from pathlib import Path
p=Path(__file__).with_name('ray_actor.py')
s=p.read_text()
a='    else:\n        d,obs=vals'
b='''    elif op in ('changed-scope','writer-denial'):
        assert seen and vals[0] in ('45','4e',None)
        if op=='writer-denial':t+=1
        if vals[0] is None:
            print(json.dumps(('hold',None)),flush=True)
            continue
        B=H
        left=()
    else:
        d,obs=vals'''
assert s.count(a)==1
s=s.replace(a,b).replace("        notice,D=vals;seen=True",'''        notice,D,first=vals;seen=True
        if first=='detour':
            assert D>=29
            print(json.dumps(('move',route(H),epoch)),flush=True)
            continue
        assert first=='sense'
''').replace('chosen,split','chosen,split,route').replace('t=0\n','t=0\nepoch=1\n').replace('        B=H\n','        epoch=2\n        B=H\n')
s=s.replace("json.dumps(('hold',None))", "json.dumps(('hold',None,epoch))")
s=s.replace('json.dumps(chosen(B,left,t,D))','json.dumps((*chosen(B,left,t,D),epoch))')
p.with_name('_revise_actor.py').write_text(s)
