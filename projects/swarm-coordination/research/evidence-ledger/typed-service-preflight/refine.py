from pathlib import Path

def exactly(s,a,b):
    assert s.count(a)==1
    return s.replace(a,b)

def generate():
    p=Path('check.py')
    s=p.read_text()
    start=s.index('        diag=')
    stop=s.index('        if prior:',start)
    side=s[start:stop].replace('"2.04"','"6.75"')
    s=s[:start]+s[stop:]
    # A real owed stop and an independent diagnostic execute after the
    # new role notification or its loss, with old connector still held.
    mark='        if mode=="revoked":m.recognize(False)\n'
    s=exactly(s,mark,mark+side)
    s=s.replace('return tuple(r.tape),early,physical,effects,bound,expect,bool(term)',
        'return tuple(r.tape),early,physical,effects,bound,expect,bool(term),'
        'actual.op(str(side),"evaluate",[])[1]')
    Path('native_service.py').write_text(s)

if __name__=='__main__':generate()
