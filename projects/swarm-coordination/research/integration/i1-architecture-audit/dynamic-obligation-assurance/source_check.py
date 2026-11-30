from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
from sys import executable
from itertools import product
from collections import Counter
from copy import deepcopy
import sqlite3
from activation_check import capture,packet,transport,decode
from activation import op,init
from audit import audit,review,Contract,digest
from dataclasses import replace
R=Path(__file__).resolve().parent
C=Contract('crossing-17','independent report','map-8',8,8,7,8)

def make(root,value,activate,crash,contact,settle_at=7):
    fn=root/'owner';init(fn,8)
    if activate:
        m=run([executable,'-B',str(R/'activation.py'),str(fn),'8',crash],capture_output=True)
        assert m.returncode=={'normal':0,'before':72,'after':73}[crash]
    proof=op(fn,'seal')
    with sqlite3.connect(fn) as s:
        # Read the registered source directly, not the controller's tape.
        seq=s.execute('select name,epoch from audit').fetchall()
        seal=s.execute('select name from sealed').fetchall()
    assert len(seq)<=1 and seal==[(C.old,)] and all(name==C.old for name,e in seq)
    side,msg,rx,_=transport(5,contact,False,True,(*packet(proof,value,'bundle'),'-'))
    observed,reply=decode(msg,'bundle')
    # The application has its own durable commit following actual callback.
    bank=root/'receiver'
    with sqlite3.connect(bank) as d:
        d.execute('create table settled (name text primary key, value int, cut int)')
        if reply is not None:d.execute('insert into settled values (?,?,?)',(C.old,reply,settle_at))
    with sqlite3.connect(bank) as d:res=d.execute('select value,cut from settled').fetchone()
    def event(kind,subject,cut,**rest):
        return {'kind':kind,'subject':subject,'cut':cut,'scope':C.scope,**rest}
    rr=([event('separate',C.side,7)] if side else [])+(
            [event('callback',C.old,7,value=reply)] if reply is not None else [])
    if res:rr.append(event('settle',C.old,res[1],value=res[0],evidence='history/1',callback='receiver/2'))
    aa=([event('activate',C.old,5,grant=seq[0][1])] if seq else [])+[event('seal',C.old,6)]
    raw={'authority':aa,'history':[event('effect',C.old,4,value=value)],'receiver':rr}
    for actor,rows in raw.items():
        for i,r in enumerate(rows,1):r.update(actor=actor,n=i)
    want='late settlement' if res and res[1]>C.due else 'accepted' if not seq or res else 'old owed'
    return raw, ('paid' if seq else 'not owed'),want,(side,msg,rx)

def anchors(raw):
    return {a:(C.terminal,len(rows),digest(rows)) for a,rows in raw.items()}

def main():
    vals=[capture(o) for o in range(3)]
    assert vals==[0,1,2]
    stat=Counter()
    for value,on,crash,link in product(vals,(False,True),('normal','before','after'),(False,True)):
        with TemporaryDirectory() as t:
            raw,claim,want,wire=make(Path(t),value,on,crash,link)
        h=anchors(raw)
        assert audit(raw,h,C,claim)==want
        assert review(raw,h,C,claim,replace(C,side='none'))=='changed requirements'
        stat[want]+=1
        # Attack the evidence interface, not the plant: missing whole
        # activation looks just like a never activated trace to row-only scoring.
        if raw['authority'][0]['kind']=='activate':
            lost=deepcopy(raw);lost['authority'].pop(0)
            lost['authority'][0]['n']=1
            assert audit(lost,h,C,'not owed')=='source open'
            stat['dropped activation caught']+=1
        if any(r['kind']=='settle' for r in raw['receiver']):
            miss=deepcopy(raw);miss['receiver'].pop()
            assert audit(miss,anchors(miss),C,claim)=='old owed'
            wrong=deepcopy(raw);wrong['history'][0]['subject']='other'
            assert audit(wrong,anchors(wrong),C,claim)=='wrong receipt'
            late=deepcopy(raw);late['receiver'][-1]['cut']=8
            assert audit(late,anchors(late),C,claim)=='late settlement'
            stat['equal-value or wrong-cut controls']+=2
    with TemporaryDirectory() as a,TemporaryDirectory() as b:
        ra,ca,wa,wire_a=make(Path(a),2,True,'after',False)
        rb,cb,wb,wire_b=make(Path(b),2,False,'normal',False)
        assert wire_a==wire_b and wa=='old owed' and wb=='accepted'
        assert audit(ra,anchors(ra),C,'not owed')=='old owed'
        assert audit(rb,anchors(rb),C,'not owed')=='accepted'
    with TemporaryDirectory() as a,TemporaryDirectory() as b:
        ra,ca,wa,wire_a=make(Path(a),2,True,'after',True)
        rb,cb,wb,wire_b=make(Path(b),2,True,'after',True,settle_at=8)
        assert wire_a==wire_b and wa=='accepted' and wb=='late settlement'
        assert review(ra,anchors(ra),C,ca,C)=='accepted'
        assert review(rb,anchors(rb),C,cb,C)=='late settlement'
        assert review(rb,anchors(rb),C,cb,replace(C,due=8))=='changed requirements'
    print(dict(sorted(stat.items())))
    print('Identical receiver tape, different source-owned debts. A missing prefix is not a negative result.')
if __name__=='__main__':main()
