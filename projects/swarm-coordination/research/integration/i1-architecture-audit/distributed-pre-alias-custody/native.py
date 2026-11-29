from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
from itertools import product
import sys,subprocess,sqlite3
from custody import LOCAL,PARITY,CONSTANT,choose,C
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"inputs"))
from coordinator import plant,open_db

def pipe(P,t):
    P.stdin.write(t+"\n");P.stdin.flush()
    return P.stdout.readline().strip()

def arm(root,cls):
    root.mkdir()
    p,c,side=(root/x for x in ("p","journal","side"))
    assert plant(p,"start")==plant(side,"start","side")=="ready"
    for t,cmd in enumerate((1,-1,1,-1,1,-1)):
        if t in (2,4):assert plant(p,"replace",t//2,3)=="replaced"
        if t in (0,2,4):
            a=subprocess.Popen([sys.executable,"-B",str(ROOT/"result/writer.py"),str(p),str(root/f"w{t//2}"),str(t),str(t//2)],
                               text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
            assert pipe(a,"pre")=="ready"
        k=subprocess.run([sys.executable,"-B",str(ROOT/"inputs/coordinator.py"),str(c),str(p),str(t),str(t//2),
                        str(cmd),str(int(t<2*cls)),"direct","1"],capture_output=True,text=True)
        assert k.returncode==73,k.stderr
        if t in (0,2,4):
            assert pipe(a,"commit")=="written"
            a.stdin.close();assert a.wait()==0
        if t==1:assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    # The mediator checks all states only after independent writers committed.
    truth,ledger=plant(p,"evaluate")
    assert truth==[0,0,2,6,2,3]
    assert plant(side,"observe")[2:]==[0,0]
    with closing(open_db(c)) as j:
        assert list(j.execute("select * from replies"))==[]
        sent=list(j.execute("select * from sent order by slot"))
    assert len(sent)==6
    bits=[]
    for t in (0,2,4):
        with closing(sqlite3.connect(root/f"w{t//2}")) as j:
            P,K,s,g,b=j.execute("select * from w").fetchone()
        assert (P,K,s,g)==("A.0","leading-effect",t,t//2)
        bits.append(b)
    assert tuple(bits)==LOCAL[cls]
    return tuple(bits),sent,ledger

def wire(exe,code,missing,cap):
    addr=("P","Q","R")
    req=["0 P 1 D\n"]
    for k in range(len(code)):
        req.append(f"{6+k} {addr[k]} {int(k not in missing)} {code[k]}\n")
    raw=subprocess.run([exe,str(cap)],input="".join(req),text=True,capture_output=True,check=True).stdout.splitlines()
    assert raw[0]=="P:D 1 1"
    received={}
    for i,x in enumerate(raw[1:]):
        v,tx,rx=x.split()
        assert int(tx)==(2 if i==0 else 1)
        if v!="-":
            reader,b=v.split(":");assert reader==addr[i];received[i]=int(b)
    return received

def main(exe):
    with TemporaryDirectory() as tmp:
        d=Path(tmp);rows=[arm(d/f"{i}",i) for i in range(3)]
        assert rows[0][1]==rows[1][1]==rows[2][1]
        assert len({str(x[2]) for x in rows})==3
        for code in (LOCAL,PARITY):
            for ctx,lost in product(C,range(3)):
                for i in ctx:
                    bits=rows[i][0]
                    # Conditional global gather reads the same three source writes.
                    g=bits.index(1)
                    ab=(g//2,g%2)
                    word=bits if code==LOCAL else (*ab,ab[0]^ab[1])
                    assert word==code[i]
                    view=wire(exe,word,{lost},3)
                    assert len(view)==2
                    assert choose(ctx,view,code)==i
        for i,lost in product(range(3),range(2)):
            g=rows[i][0].index(1)
            got=wire(exe,(g,g),{lost},2)
            assert set(got.values())=={i}
    # Explicit acquisition and capacity countermodels.
    assert choose((0,2),wire(exe,CONSTANT[0],{0},3),CONSTANT) is None
    assert choose((0,2),wire(exe,LOCAL[0],{0,2},3),LOCAL) is None
    assert choose((1,2),wire(exe,LOCAL[1],{1},2),LOCAL) is None
    print("3 actual physical histories converge with equal motion journal view; local indicators are preserved")
    print("36 native relay trials: local and ordinary gathered parity both recover after one loss, old D retained")
    print("fixed schedule uses 3 attempted bit payload bytes, 2 survive plus 1 old mandatory byte")
    print("gathered whole-result replication fits 2 attempted bytes and cap 2, despite using more logical bits")
    print("missing qualified capture, 2 losses and an undersized receiver have explicit ambiguous outcomes")
if __name__=="__main__":main(sys.argv[1])
