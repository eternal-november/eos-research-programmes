"""Cross-owner authority is consumed only after an actual metered callback."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from unittest.mock import patch
from contextlib import closing
from functools import lru_cache
from itertools import product
import sqlite3
import common_cause as cc
import two_relays as rr
import handoff
import route
R=Path(__file__).resolve().parent

def native(cap,q,mode,value,issuance):
    _,y,_=q[0]
    blocked=any(x[:2]==(3,y) for x in q[1:])
    assert not mode.fallback or not blocked
    link=0 if y!=1 else 4 if mode.fallback else 6 if blocked else 5
    v=check_output([str(R/'radio/charged'),str(cap),str(mode.copies),str(link),
                str(int(issuance)),str(value),str(int(mode.witnessed))],
                text=True).split()
    diag,who,result,early,tx,rx,g_sent,g_arrive=v
    assert diag=="1" and int(rx)==4+int(result!='-')<=cap
    assert int(early)==mode.copies.bit_count()
    assert int(g_sent)==issuance and int(g_arrive)==(issuance and mode.witnessed)
    assert int(tx)==4+(mode.copies&3).bit_count()+int(bool(mode.copies&4) and g_arrive=="1")
    if result!='-':assert result==str(value)
    return {'P':'1','J':'0','Far':'1','-':'-'}[who],result,int(early),int(tx),int(rx)

@lru_cache(None)
def forecast(cap,q,mode):
    turn,result,*_=native(cap,q,mode,0,mode.fallback)
    return turn,result!='-'

def trial(root,w,worlds,v):
    def at_cut(cap,q,mode,value):
        assert mode==w.link
        # Grant issuer knows its own appointment; the new sender does
        # not read this DB. It can act only after the actual callback.
        with closing(sqlite3.connect(root/'grant')) as d:
            d.execute("create table issued(duty text,grantee text,revision integer)")
            if mode.fallback:
                d.execute("insert into issued values('pre-detour/1/1','Far',1)")
            d.commit()
            grant=d.execute("select revision from issued where duty='pre-detour/1/1' and grantee='Far'").fetchone()
        return native(cap,q,mode,value,grant==(1,))
    with patch.object(rr,'offer',at_cut):
        return rr.trial(root,w,worlds,5,False,v)

def main():
    good=handoff.family()
    lost=handoff.family(witnessed=False)
    with patch.object(route,'readout',forecast):
        assert cc.scope(5,False,good)==("LEFT",)
        assert not cc.scope(5,False,lost) and not cc.scope(5,True,lost)
        q=handoff.staged("left")
        assert native(5,q,good[2].link,0,True)[1]=='0'
        assert native(5,q,lost[2].link,0,True)[1]=='-'
        with TemporaryDirectory() as tmp:
            for i,(w,v) in enumerate(product(good,(False,True))):
                p=Path(tmp)/str(i);p.mkdir()
                assert trial(p,w,good,v)==4
    print("Reserve authority travels over a real counted one-byte delivery to the reserve.")
    print("Final five-byte receiver window still protects the diagnostic and exact old result.")
    print("A stored copy with a lost grant cannot satisfy the old duty merely because egress is live.")
if __name__=="__main__":main()
