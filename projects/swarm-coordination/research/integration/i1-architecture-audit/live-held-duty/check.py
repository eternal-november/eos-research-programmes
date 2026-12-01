"""Calibrate cross-source handoff with actual charged proof and route effects."""
from itertools import product
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
from pathlib import Path
import sqlite3,sys
from machine import Frame,Resource,Cave,Brake,TERMINAL,LIVE,GRANT,OLD,NEW,ROOT,actual
sys.path.insert(0,str(ROOT/"input"))
from radio_io import Radio
from image import MODES,episode,compile_image

def run_native(p,source,prior,mode,which,lost_final,direct,img):
    r=Radio(6)
    proc=Popen([str(ROOT/"vda/accepted_extension"),"serve"],stdin=PIPE,stdout=PIPE,text=True)
    def read(cmd):
        print(cmd,file=proc.stdin,flush=True)
        row=proc.stdout.readline()
        assert row
        return tuple(map(int,row.split()))
    m=Resource(p/"effect",source)
    try:
        assert read("grant")==(1,3,3)
        diag=r.send("2.04","B","Far",b"G")[2]
        assert diag==b"G"
        side=p/"survey-stop"
        assert actual.op(str(side),"start",["side"])=="ready"
        assert actual.op(str(side),"apply",["0","0","1","0","direct"])==[0,0,-1,1]
        if prior:
            first=m.issue(40,OLD)
            assert first.kind==TERMINAL
        else:first=None
        offer=m.transfer()
        assert offer.kind==(TERMINAL if prior else LIVE)
        assert offer==m.transfer()
        assert m.issue(61,OLD) is None
        # Before the hold moves, a disjoint real base can be admitted.
        # The live token must not make the overlap reservation disappear.
        early=read(which)
        assert early==(0,3) if which=="overlap" else early==(1,4)
        worker=episode.Cursor(img,img.digest) if not direct else None
        if worker:assert worker.action(0)=="read-local"
        supplied=offer if mode!="wrong" else Frame(offer.kind,offer.source,11,1,offer.who,offer.value)
        captured=Frame.from_wire(r.send("5.125","C","J",supplied.wire(),off=mode=="missed-state")[2])
        g=Frame(GRANT,*m.key,NEW,1)
        m.recognize(True)
        arrived=Frame.from_wire(r.send("5.5" if mode=="occupied" else "6.375","P","J",g.wire(),off=mode=="missed-grant")[2])
        if mode=="revoked":m.recognize(False)
        if direct:
            # Independent same-view, explicit conventional cases; never
            # reclassifies transfer as a receipt or requests fresh work on K.
            if captured is None or captured.job!=12:result=None
            elif captured.kind==TERMINAL:result=captured
            elif arrived==g:result=m.issue(78,NEW,captured,arrived)
            else:result=None
        else:
            tag={TERMINAL:"old",LIVE:"live"}[captured.kind] if captured and captured.key()==m.key else "unknown"
            worker.cross(1,(tag,arrived==g))
            act=worker.action(1)
            if act=="apply-live":result=m.issue(78,NEW,captured,arrived)
            elif act=="replay-receipt":result=captured
            else:
                assert act=="hold";result=None
            worker.cross(2,("settled" if result else "pending",))
            assert worker.action(2)==("tell-route" if result else "hold-route")
        if result is not None:
            assert result.kind==TERMINAL and result.key()==m.key
            assert read("read")[0]==1  # protection still held before receipt
            term=Frame.from_wire(r.send("8.125","J","C",result.wire(),off=lost_final)[2])
        else:term=None
        if worker:
            worker.cross(3,("done",bool(term)))
            assert worker.action(3)=="done"
        if term:
            assert term.key()==m.key and term==result
            assert read("release")==(1,)
        if which=="overlap":
            assert read("overlap")==((1,4) if term else (0,3))
        physical,effects=m.read()
        assert len(effects)<=1 and len(effects)==int(result is not None or prior)
        if result:assert m.transfer()==result # repeat the read, never effect
        if effects:
            at,owner,raw,actual_receipt=effects[0]
            assert at==(40 if prior else 78) and owner==(OLD if prior else NEW)
            assert result is None or result.wire()==raw
            assert physical==((1,0) if source.source==7 else (0,0,-1,1))
        else:
            assert physical==((0,0) if source.source==7 else (1,0,0,0))
        # Read back the independent actual effect instead of counting a
        # dispatched frame as service.
        assert actual.op(str(side),"evaluate",[])[1]==[(0,0,1,0)]
        bound=read("read")
        expect=bool(captured and captured.key()==m.key and
                    (prior or arrived and mode!="revoked"))
        assert bool(result)==expect
        assert bool(term)==(expect and not lost_final)
        return tuple(r.tape),early,physical,effects,bound,expect,bool(term)
    finally:
        proc.stdin.close()
        assert proc.wait(timeout=4)==0
        proc.stdout.close()
        r.close()

if __name__=="__main__":
    img=compile_image()
    rows=[]
    for src,prior,mode,which,lost_final in product((Cave(),Brake()),(False,True),MODES,("overlap","disjoint"),(False,True)):
        with TemporaryDirectory() as d:
            a=Path(d)/"a";b=Path(d)/"b";a.mkdir();b.mkdir()
            x=run_native(a,src,prior,mode,which,lost_final,False,img)
            assert x==run_native(b,src,prior,mode,which,lost_final,True,img)
            rows.append((src.source,prior,mode,which,lost_final,x[-2],x[-1]))
    assert all(r[-2] and r[-1] for r in rows if r[2]=="serial" and not r[4])
    assert not any(r[-2] for r in rows if not r[1] and r[2]=="occupied")
    print(len(rows),"paired native executions across two actual effect mechanisms")
    print("A received live handoff retains the route claim; only exact settled receipt releases it")
    print("Separate role/proof windows permit positive completion; identical access direct control ties")
    print("Both independent duties survive holds; a lost terminal can withhold a conflicting route")
    known=sum(x[-2] for x in rows)
    cleared=sum(x[-1] for x in rows)
    assert (known,cleared)==(40,20)
    print(known,"known exact receipts;",cleared,"delivered route discharges across the fault roster")
    print(img.digest)
