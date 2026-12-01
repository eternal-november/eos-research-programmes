from pathlib import Path
p=Path('replay.py');s=p.read_text()
a='def run(root,source,prior,mode,which,lost,kind):'
b='def run(root,source,prior,mode,which,lost,kind,extension=None):'
assert s.count(a)==1
a2="            return (captured,grant),action,heard,term,phy,effects,tuple(r.tape),route('read')"
b2="""            initial=(captured,grant),action,heard,term,phy,effects,tuple(r.tape),route('read')
            suffix=extension(root,source,r,route,w,c,term) if extension else None
            assert w('audit')==[phy,effects]
            return initial,suffix
"""
assert s.count(a2)==1
Path('joined_replay.py').write_text(s.replace(a,b).replace(a2,b2))
