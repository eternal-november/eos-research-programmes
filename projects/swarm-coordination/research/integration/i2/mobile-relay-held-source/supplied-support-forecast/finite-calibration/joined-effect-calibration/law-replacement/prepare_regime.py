"""Mount checked deployed-model scope at the pinned single-writer effect."""
from pathlib import Path
p=Path('maze/gate_calibration_mount.py')
s=p.read_text()
def once(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
once("delivery=None):","delivery=None,forecast=None):")
once("""                if cut==2:
                    if expired:""", """                if cut==2:
                    if forecast is not None:
                        forecast.install(radio,c)
                    if expired:""")
once("""                                with c:
                                    c.execute('insert into effects values (?,2,?)',(local_epoch,observed))""", """                                with c:
                                    if forecast is not None and observed in (b'I',b'II'):
                                        forecast.guard(c)
                                    c.execute('insert into effects values (?,2,?)',(local_epoch,observed))""")
once("""                            except sqlite3.IntegrityError:
                                assert expired and not renewed""", """                            except sqlite3.IntegrityError as err:
                                if str(err)=='foreign calibration law':
                                    assert forecast is not None
                                else:
                                    assert expired and not renewed""")
p.with_name("gate_regime_mount.py").write_text(s)
