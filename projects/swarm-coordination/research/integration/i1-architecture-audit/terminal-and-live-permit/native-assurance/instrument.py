"""Guard exact noninvasive observation cuts in the frozen replay."""
from pathlib import Path
from hashlib import sha1
import sys

def source(path,manifest,i):
    b=path.read_bytes(); got=sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
    assert got==manifest[i].split("\t")[-1]
    return b.decode()

def substitute(s,a,b):
    assert s.count(a)==1,(a,s.count(a))
    return s.replace(a,b)

def main():
    supplied,out=map(Path,sys.argv[1:3])
    pins=(Path(__file__).resolve().with_name("ORIGINAL.tsv")).read_text().splitlines()
    s=source(supplied/"run.py",pins,0)
    def add(a,b):
        nonlocal s
        s=substitute(s,a,b)
    add("from coordinator import plant","from coordinator import plant\nfrom monitor import snapshot,export")
    add("    one=close_left(l,True)","    one=close_left(l,True)\n    snapshot(root,'L-fence',l)")
    add('    pipe=Popen([radio,str(cap)],stdin=PIPE,stdout=PIPE,text=True,bufsize=1)',
        '    capture=(root/"wirelog.txt").open("w")\n'
        '    pipe=Popen([radio,str(cap)],stdin=PIPE,stdout=PIPE,stderr=capture,text=True,bufsize=1)')
    add('    if learned=="N2":','    snapshot(root,"R-custody",r)\n    if learned=="N2":')
    add('        got=close_left(r,True)','        got=close_left(r,True)\n        snapshot(root,"R-fence",r)')
    add('        second="F0"','        second="F0"\n        snapshot(root,"R-fence",r)')
    add('    send0="-" if compact else one','    snapshot(root,"R-publish",r)\n    send0="-" if compact else one')
    add('        assert renew(r,1,1,"Q",2)','        assert renew(r,1,1,"Q",2)\n        snapshot(root,"R-renew",r)')
    add('    assert plant(s,"apply",0,0,1,0,"direct")==[0,0,-1,1]',
         '    assert plant(s,"apply",0,0,1,0,"direct")==[0,0,-1,1]\n    snapshot(root,"D-cut",s)')
    add('    stamp=f"K{reference(1)-local(1)}"',
        '    (root/"capture.json").write_text(json.dumps([1,reference(1),local(1),local(cut)]))\n'
        '    stamp=f"K{reference(1)-local(1)}"')
    add('    assert pipe.returncode==0','    capture.close()\n    assert pipe.returncode==0')
    add('    assert plant(s,"observe")[2:]==[0,0]',
        '    for k,p in (("L-final",l),("R-final",r),("C-final",c),("D-final",s)):\n'
        '        snapshot(root,k,p)\n'
        '    export(root,Path(os.environ["AUDIT_LOG"]),[initial,cap,cut,condition,arm])\n'
        '    assert plant(s,"observe")[2:]==[0,0]')
    (out/"run.py").write_text(s)
    w=source(supplied/"wire.cpp",pins,1)
    w=substitute(w,'   got[v[0]]=v;', '   std::cerr<<"seen "<<std::llround(now*4)<<" "<<s<<" Base "<<v<<"\\n";\n   got[v[0]]=v;')
    w=substitute(w,'assert(s=="P");held=v;',
                'assert(s=="P");std::cerr<<"seen "<<std::llround(now*4)<<" "<<s<<" R "<<v<<"\\n";held=v;')
    w=substitute(w,'   auto e=d.send', '   std::cerr<<"try "<<std::llround(now*4)<<" "<<s<<" "<<dst<<" "<<body<<" "<<good<<"\\n";\n   auto e=d.send')
    (out/"wire.cpp").write_text(w)
if __name__=="__main__":main()
