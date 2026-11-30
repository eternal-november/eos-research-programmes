from pathlib import Path
def edit(s,a,b):
    if s.count(a)!=1:raise ValueError(a)
    return s.replace(a,b)
p=Path("sealed_writer.py")
s=p.read_text()
s=edit(s,'        if cmd=="fence":\n            assert not seal and now>=cut','''        if cmd=="detach":
            assert seal==0 and not old and now>=cut
            row=d.execute("select seen,authority,due from input where o='new/work'").fetchone()
            assert row is not None and row[0]<=now and min(row[1:])>=now+1
            d.execute("update closure set sealed=2,cut=?",(now,))
            d.commit()
            return "closed intake, scoped fix outstanding"
        if cmd=="fence":
            assert seal in (0,2) and now>=cut''')
s=edit(s,'        if seal:d.rollback();return "sealed owed"\n        arrival,until,deadline','        if seal==1:d.rollback();return "sealed owed"\n        arrival,until,deadline')
p.write_text(s)
p=Path("authority_cascade.py")
a=p.read_text()
a=edit(a,'        return ["Far",1,0]',
'''        assert x in (0,1)
        c.execute("create table delegation(retain_admitted_writer integer)")
        c.execute("insert into delegation values(?)",(x,))
        return ["Far",1,0]''')
a=edit(a,'            sealed,t= witness.execute("select sealed,cut from closure").fetchone()',
'''            witness.execute("begin")
            sealed,t=witness.execute("select sealed,cut from closure").fetchone()
            if sealed==2:
                assert c.execute("select retain_admitted_writer from delegation").fetchone()==(1,)
                row=witness.execute("select o,v,seen,authority,due from input").fetchone()
                assert row is not None and row[:2]==("new/work","work")
                assert row[2]<=cut<min(row[3:])''')
p.write_text(a)
p=Path("compulsory.py").read_text()
p=p[:p.index("def races():")]
p=edit(p,"def trial(root,w,prefer,bound,crash,rebind_due,deliberately_unreserved=False):","def trial(root,w,prefer,bound,crash,rebind_due,detached=False):")
p=edit(p,"    if deliberately_unreserved:latest=2","    if detached:latest=min(w.due-bound,rebind_due)")
p=edit(p,'    assert owner("start",0)==','    assert owner("start",0,int(detached))==')
p=edit(p,"    early=prefer and latest>=2","    early=prefer and latest>=2\n    lease=w.expiry if detached else min(w.expiry,rebind_due)")
# Substitute the configured authority horizon wherever the original shared
# role limited it to the rebind deadline.
p=p.replace("min(w.expiry,rebind_due)", "lease")
p=edit(p,"    lease=w.expiry if detached else lease","    lease=w.expiry if detached else min(w.expiry,rebind_due)")
p=edit(p,"        fence=writer(\"fence\",now)",'''        escrow=bool(detached and s and not applied and now+1<=min(w.due,expiry[signal]))
        fence=writer("detach" if escrow else "fence",now)''')
p=edit(p,'        assert fence==(["sealed paid","work",applied] if applied else "sealed owed")','''        assert fence==("closed intake, scoped fix outstanding" if escrow else
                       ["sealed paid","work",applied] if applied else "sealed owed")''')
p=edit(p,'    if s:\n        assert writer("normal",now+1)==','''    if escrow:
        assert writer("arrived",now+1,expiry[signal],w.due)=="sealed owed"
        assert writer("normal",now+1)==["written","work",now+1]
        applied=now+1
        assert writer("fence",applied)==["sealed paid","work",applied]
    if s:
        assert writer("normal",now+1)==''')
p+=Path("detach_cases.py").read_text()
Path("exercise_detach.py").write_text(p)
