"""Construct the exact 3-arm benchmark, no new source branch."""
from pathlib import Path
root=Path(__file__).resolve().parent.parent

def inject(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)

w=(root/'chain'/'compound.py').read_text()
w=inject(w,'from reporting import Query,Exact,confirm,init,export,report_status',
         'from reporting import Query,Exact,confirm,init,export,report_status\nfrom native_retry import ReceiptCache')
w=inject(w,'    stopped=bool(k.run(db,"view",["timely"])[-1])',
         '    rcache=ReceiptCache() if arm=="established" else None\n    stopped=bool(k.run(db,"view",["timely"])[-1])')
w=inject(w,'assert arm in ("direct","common")','assert arm in ("direct","common","established")')
w=inject(w,'        if arm=="direct":act=live.issue_direct(scope)', '''        if rcache is not None and scope.qualified:
            with closing(live.open_inbox(paths[scope.authority])) as keeper:
                actual=live.get(keeper,Q)
            assert actual.first==scope.first and actual.recipient=="Q@2"
            assert rcache.use(scope.authority,Q,actual)==actual.payload
        if arm in ("direct","established"):act=live.issue_direct(scope)''')
w=inject(w,'        cb=w.event("ack",10,act.origin.name,act.token,True)[0] if act else "-"',
         '''        cb,charged,retained=w.event("ack",10,act.origin.name,act.token,True) if act else ("-",63,False)''')
w=inject(w,'live.gate_direct(effect) if arm=="direct"','live.gate_direct(effect) if arm in ("direct","established")')
w=inject(w,'            assert receipt and receipt.first==7','''            assert receipt and receipt.first==7
            retained_body=rcache.use(act.origin,Q,receipt) if rcache is not None else receipt.payload''')
w=inject(w,'settled=confirm(c,act.origin.peer(),Q,Exact(Q,receipt.payload),decode_body)',
         'settled=confirm(c,act.origin.peer(),Q,Exact(Q,retained_body),decode_body)')
w=inject(w,'    return {"motion_paid":"O" in r1,','''    if rcache is not None:
        assert (rcache.request_count>0)==scope.qualified
        rcache.close()
    return {"receive_budget_at_close":charged,"motion_paid":"O" in r1,''')
w=inject(w,'for arm in ("common","direct"):','for arm in ("common","direct","established"):')
w=inject(w,'            assert results[0]==results[1]','            assert all(z==results[0] for z in results)')
w=inject(w,'    print("Native motion never repeats after report custody changes; factored direct ties on every case.")','    print("Warehouse: scoped native RIFL plus direct policies tie on the complete receipt, service and budget observations.")')
(root/'chain'/'comparison.py').write_text(w)

b=(root/'online'/'online.py').read_text()
b=inject(b,'from bridge import Atom,Bridge,Edge,Move','from bridge import Atom,Bridge,Edge,Move\nfrom native_retry import ReceiptCache')
b=inject(b,'    p0=Authority("Q",2);p1=Authority("P",3);rebound=Authority("Q",4)',
         '    rcache=ReceiptCache() if arm=="established" else None\n    p0=Authority("Q",2);p1=Authority("P",3);rebound=Authority("Q",4)')
b=inject(b,'        if arm=="direct":return issue_direct(q)','''        if rcache is not None and q.qualified:
            with closing(open_inbox(paths[q.authority])) as store:
                receipt=get(store,Q)
            assert receipt.first==q.first and receipt.recipient=="prior"
            assert rcache.use(q.authority,Q,receipt)==receipt.payload
        if arm in ("direct","established"):return issue_direct(q)''')
b=inject(b,'def settle(e,db,paths,arm):','def settle(e,db,paths,arm,rcache):')
b=inject(b,'        return True,confirm(c,a.origin.peer(),Q,Exact(Q,row.payload),decode)',
         '        body=rcache.use(a.origin,Q,row) if rcache is not None else row.payload\n'
         '        return True,confirm(c,a.origin.peer(),Q,Exact(Q,body),decode)')
b=inject(b,'        authorization_attempt,paid=settle(e,db,paths,arm)',
         '        authorization_attempt,paid=settle(e,db,paths,arm,rcache)\n'
         '        if rcache is not None:rcache.close()')
assert b.count('for arm in ("shared","direct"):')==2
b=b.replace('for arm in ("shared","direct"):','for arm in ("shared","direct","established"):')
assert b.count('            assert ans[0]==ans[1]')==2
b=b.replace('            assert ans[0]==ans[1]','            assert all(z==ans[0] for z in ans)')
b=inject(b,'print("Both live-port controller and equally informed direct matcher execute each case.")',
         'print("Brake: the live-port controller, direct matcher and scoped native RIFL assembly tie.")')
(root/'online'/'comparison.py').write_text(b)
