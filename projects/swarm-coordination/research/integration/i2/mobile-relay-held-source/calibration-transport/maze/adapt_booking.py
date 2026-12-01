from pathlib import Path

def change(s,base,new):
    assert s.count(base)==1
    return s.replace(base,new)

def main():
    p=Path(__file__).with_name('paired_gate_response.py')
    s=p.read_text()
    s=change(s,'charged_earlier=None):','charged_earlier=None,booking=None):')
    s=change(s,'    path=ordered(G[berth],want,ALL)\n    if len(path)-1>D:return None\n    radio=Radio(5)','    radio=Radio(5)')
    s=change(s,"            c.executemany('insert into pose values (?,?)',((0,basebit),(1,basebit)))",'''            enrolled=False
            if booking is not None:
                enrolled=booking(radio,c)
                berth,want=(1,3) if enrolled else (0,2)
            path=ordered(G[berth],want,ALL)
            if len(path)-1>D:return None
            c.executemany('insert into pose values (?,?)',((0,basebit),(1,basebit)))''')
    s=change(s,'            return base if second_report is None else (*base,older)','''            if booking is not None:
                assert second_report is not None
                return enrolled,tuple(b for _,b,_ in bits),prefired,older
            return base if second_report is None else (*base,older)''')
    p.with_name('_booked_gate.py').write_text(s)

if __name__=='__main__':main()
