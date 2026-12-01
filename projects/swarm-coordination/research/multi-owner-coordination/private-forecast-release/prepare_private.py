"""Mount a second actual receipt owner without giving its status to the forecast."""
from pathlib import Path
p=Path('maze/gate_calibration_mount.py')
s=p.read_text()
def once(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
once("""                got=radio.send('7.5','C','Surface2',b'K',not second_report)[2]""", """                owner=getattr(delivery,'receipt_owner','Surface2')
                got=radio.send('7.5','C',owner,b'K',not second_report)[2]""")
once("""                delivery.finish(radio,o,older)""", """                if getattr(delivery,'private',False):
                    delivery.record_owner(older)
                    delivery.receive_raw(o) # old status stays at receipt owner
                else:
                    delivery.finish(radio,o,older)""")
p.write_text(s)
