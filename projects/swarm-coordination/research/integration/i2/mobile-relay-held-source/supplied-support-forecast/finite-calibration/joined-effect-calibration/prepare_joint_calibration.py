"""Install receive ports around exact pinned gate geometry, roles, and effects."""
from pathlib import Path
p=Path("maze/paired_gate_response.py")
s=p.read_text()
def once(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
once("charged_earlier=None):","charged_earlier=None, channel=None, delivery=None):")
once("    radio=Radio(5)","    radio=Radio(5) if channel is None else channel")
once("""            assert moved==len(path)-1 and path[-1]==G[berth]""", """                if delivery is not None and delivery.busy and cut==5:
                    assert radio.send('5.75','Q','A',b'LOAD!')[:3]==(1,1,b'LOAD!')
                if delivery is not None and delivery.early and cut==6:
                    both=c.execute('select site,bit from recorder order by site').fetchall()
                    assert tuple(i for i,_ in both)==(0,1)
                    raw=bytes([sum(1<<i for i,bit in both if bit)])
                    delivery.scanned=radio.send(delivery.early,'J','A',raw,delivery.raw_erased)[2]
            assert moved==len(path)-1 and path[-1]==G[berth]""")
once("""            o=radio.send('7.25','J','A',packet)[2] if packet is not None else None
            assert o==packet""", """            if delivery is None:
                o=radio.send('7.25','J','A',packet)[2] if packet is not None else None
                assert o==packet
            else:
                assert want==3 and second_report is not None and not deploy
                dest='Surface2' if delivery.joined else 'A'
                o=delivery.scanned if delivery.early else radio.send('7.25','J',dest,packet,delivery.raw_erased)[2]""")
once("""                if older:c.execute("insert into settlement values('earlier carried report',x'4b')")
            if deploy:""", """                if older:c.execute("insert into settlement values('earlier carried report',x'4b')")
            if delivery is not None:
                delivery.finish(radio,o,older)
            if deploy:""")
once("    finally:radio.close()","    finally:\n        if channel is None:radio.close()")
p.with_name("gate_calibration_mount.py").write_text(s)
