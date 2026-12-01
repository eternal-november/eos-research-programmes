"""Timed commitment to one audience before a later appointment."""
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from composed_audience import tx,value, X,Y,S,Z, B,C
from quotient import private_release
from radio_io import Radio

D="Surface2"
FUTURES=((B,X^Z^S),(C,Y^Z^S))
OLD={B:(X,), C:(Y,), D:()}

def compose_private(rows):
    if not rows:
        return True
    return private_release((rows[:-1],),rows[-1],S)

def all_worlds_private(rows):
    hist=[Counter(),Counter()]
    for w in range(16):
        hist[value(S,w)][tuple(value(r,w) for r in rows)]+=1
    return hist[0]==hist[1]

def choose(menu,futures,private):
    def after(early):
        return {person: rows+((Z,) if person==early else ()) for person,rows in OLD.items()}
    continuations={}
    for candidate in menu:
        rows=after(candidate)
        if not private(rows[candidate]):
            continue
        continuations[candidate]={f for f in futures if private(rows[f[0]]+(f[1],))}
    if not continuations:
        return None,False
    best=max(continuations,key=lambda k:len(continuations[k]))
    return best,len(continuations[best])==len(futures)

def native(path, world, third, revealed, future, implementation):
    radio=Radio(3)
    private=compose_private if implementation=="quotient" else all_worlds_private
    try:
        present={k:[] for k in OLD}
        received={k:[] for k in OLD}
        def send(t,s,r,symbol,word):
            b=bytes((symbol+value(word,world),))
            receipt=radio.send(t,s,r,b)[2]
            assert receipt==b
            present[r].append(word)
            received[r].append(receipt)
        send("0.125","Side",B,16,X)
        send("0.25","Private",C,18,Y)
        assert tuple(present[B])==OLD[B] and tuple(present[C])==OLD[C]
        first=radio.send("0.625","A","Private",b"M")[2];assert first==b"M"
        with tx(path) as conn:
            conn.execute("create table work(duty text primary key, done text)")
            conn.executemany("insert into work values (?,null)",[("early",),("late",),("maintenance",)])
        menu=radio.send("1.25","P","A",bytes((2+third,)))[2]
        permitted={b"\x02":(B,C),b"\x03":(B,C,D)}[menu]
        targets=FUTURES
        if revealed:
            a=radio.send("1.375","P","A",bytes((32+future,)))[2]
            assert a in (b" ",b"!")
            targets=(FUTURES[a[0]-32],)
        early,uniform=choose(permitted,targets,private)
        assert early in permitted
        send("1.5","A",early,96,Z)
        with tx(path) as conn:
            conn.execute("update work set done=? where duty='early'",(early,))
        final=radio.send("1.625","P","A",bytes((48+future,)))[2]
        person,row=FUTURES[final[0]-48]
        assert (person,row) in targets
        # Recheck against the closed, actually delivered earlier record.
        late=private(tuple(present[person])+(row,))
        if late:
            send("1.75","A",person,112,row)
            with tx(path) as conn:
                conn.execute("update work set done=? where duty='late'",(person,))
        second=radio.send("1.875","A","Private",b"D")[2];assert second==b"D"
        with tx(path) as conn:
            conn.execute("update work set done=? where duty='maintenance'",((first+second).decode(),))
        with tx(path) as conn:
            assert conn.execute("select done from work order by duty").fetchall()==[(early,),(person if late else None,),("MD",)]
        shapes=tuple(((u,v,t,len(bytes.fromhex(m))),f[:2]) for call,f in radio.tape
                     for t,u,v,m,_,_ in (call.split(),))
        return tuple(tuple(received[r]) for r in OLD),(early,uniform,late), shapes,tuple(radio.tape)
    finally:
        radio.close()

def main():
    cases=0
    for third,revealed,future in product((False,True),(False,True),(0,1)):
        views=[(Counter(),Counter(),Counter()),(Counter(),Counter(),Counter())]
        for w in range(16):
            with TemporaryDirectory() as d:
                a=native(Path(d)/"a.db",w,third,revealed,future,"quotient")
                b=native(Path(d)/"b.db",w,third,revealed,future,"direct")
                assert a==b
                visible,(early,uniform,late),shapes,_=a
                assert uniform==(third or revealed)
                assert late==(third or revealed or future==1)
                if third and not revealed: assert early==D
                if revealed: assert early!=FUTURES[future][0]
                s=value(S,w)
                for i,packets in enumerate(visible):
                    views[s][i][(shapes,packets)]+=1
                cases+=1
        assert views[0]==views[1]
    print(cases, "paired native runs; both existing outputs and maintenance retained")
    print("Each known future works with two authorized recipients.")
    print("Unknown future needs the reserved fresh recipient for uniform service.")
if __name__=="__main__":main()
