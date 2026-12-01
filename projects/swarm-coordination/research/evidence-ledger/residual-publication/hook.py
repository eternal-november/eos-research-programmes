from pathlib import Path

def main():
    p=Path('native_service.py')
    s=p.read_text()
    a='def run_native(p,source,prior,mode,which,lost_final,direct,img):'
    b='def run_native(p,source,prior,mode,which,lost_final,direct,img,extension):'
    assert s.count(a)==1
    a2='        return tuple(r.tape),early,physical,effects,bound,expect,bool(term)'
    b2='''        residual=extension(p,r,read,m,term,which)
        assert m.read()==(physical,effects)
        return residual,tuple(r.tape),early,physical,effects,bound,expect,bool(term)'''
    assert s.count(a2)==1
    Path('hooked.py').write_text(s.replace(a,b).replace(a2,b2))

if __name__=='__main__':main()
