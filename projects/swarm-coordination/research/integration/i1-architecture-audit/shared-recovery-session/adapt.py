"""Minimal generated hooks in the pinned cave player, not the dispatcher."""
from pathlib import Path
import hashlib,sys
p=Path(sys.argv[1])
orig=(p/"maze/frozen_family.py").read_bytes()
assert hashlib.sha1(b"blob "+str(len(orig)).encode()+b"\0"+orig).hexdigest()=="f144db6a6c7c8186b435c9852870a016b899aa0c"
s=orig.decode()
def patch(before,after):
    global s
    assert s.count(before)==1
    s=s.replace(before,after)
patch("        worker=serve(work)", "        worker=None if ports is not None and hasattr(ports,'install_session') else serve(work)")
patch('''        try:
            assert r.send(".125","A","J",b"Q")[2]==b"Q"''','''        session=None
        if ports is not None and hasattr(ports,"install_session"):
            session=ports.install_session(work,pic,serve)
            rpc=session.rpc
        try:
            assert r.send(".125","A","J",b"Q")[2]==b"Q"''')
patch('''                    yes=visible(actual[0],p,b,True)
                    packet=''','''                    if session is not None:ports.before_attempt(db,pic,phase,attempt)
                    yes=visible(actual[0],p,b,True)
                    packet=''')
patch('''                        cust=True;due=phase;assert due<=C
                else:''','''                        cust=True;due=phase;assert due<=C
                    if session is not None:ports.after_attempt(r,db,pic,phase,attempt,cust)
                else:''')
patch('''            worker.stdin.close();assert worker.wait(timeout=4)==0;worker.stdout.close();r.close()''','''            if session is None:
                worker.stdin.close();assert worker.wait(timeout=4)==0;worker.stdout.close()
            else:
                ports.finish_session(r,db)
                session.close()
            r.close()''')
(p/"maze/frozen_family.py").write_text(s)
