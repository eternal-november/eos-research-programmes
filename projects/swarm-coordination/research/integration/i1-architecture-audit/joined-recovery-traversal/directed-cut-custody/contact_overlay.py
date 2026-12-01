"""Keep joined effect and footprint logic; change only the permit/report channel."""
from pathlib import Path
s=Path('run_bypass.py').read_text()
def one(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
one('from world import ','from survey_world import ')
one('def local(root,h,loss,may):','def local(root,h,loss,may,permits,report):')
one("raw=joined.first.radio_send(r,'12.875','P','J','56070c010201',loss)",'raw=permits(r,loss)')
one("diag=joined.first.radio_send(r,'13.125','B','Far','58')",
    "diag=joined.first.radio_send(r,'14.25','B','Far','58')")
one("""            assert joined.first.radio_send(r,str(21+cuts),'J','B','53')=='53'
        return admitted,cuts""","""            report_result=report(r,cuts,root)
        else:report_result=None
        return admitted,cuts,report_result""")
s=s[:s.index('\ndef main():')]
Path('_contact_base.py').write_text(s)
