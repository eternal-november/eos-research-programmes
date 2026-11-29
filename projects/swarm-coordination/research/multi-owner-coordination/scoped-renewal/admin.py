"""Authored local administrator, not a network identity or security protocol.

A signed joint charter is a fixture premise represented by its local
projection. Each plant only reads its own scoped premise and own ledger.
"""
import sqlite3

def install(path,owner,mode):
    assert owner in (0,1) and mode in ("conditional","fixed","direct","none")
    with sqlite3.connect(path) as d:
        d.executescript("""
          create table Charter(role integer, term integer, purpose text, expires integer,
                               mode text, current integer, acts text);
          create table Premise(role integer, term integer, purpose text, cut integer,
                               sign integer, source text);
          create table Renewal(term integer primary key, role integer, purpose text,
                               issued_at integer, target_generation integer);
        """)
        d.execute("insert into Charter values(?,?,?,?,?,?,?)",
                  (owner,1,"Q",3,mode,1,"renew-only-once"))

def qualified(path,role,term,purpose,cut,sign,source):
    with sqlite3.connect(path) as d:
        d.execute("insert into Premise values(?,?,?,?,?,?)",(role,term,purpose,cut,sign,source))

def renew(path,role,term,purpose,cut):
    with sqlite3.connect(path,isolation_level=None) as d:
        d.execute("begin immediate")
        card=d.execute("select role,term,purpose,expires,mode,current,acts from Charter").fetchone()
        grantee,era,job,end,mode,live,acts=card
        exact=(grantee,era,job)==(role,term,purpose) and cut<end and live and acts=="renew-only-once"
        ready=d.execute("""select count(*) from Premise
                           where role=? and term=? and purpose=? and cut=? and sign=1 and source='scope'""",
                         (role,term,purpose,cut)).fetchone()[0]==1
        spent=d.execute("select 1 from Renewal where term=?",(term,)).fetchone()
        slot,gen,mask=d.execute("select slot,gen,scope from plant").fetchone()
        if not exact or spent or slot!=1 or gen!=1 or mode=="none" or not ready:
            d.rollback()
            return False
        # Source-local guard translates this limited administrative decision
        # into the actual native authorization generation. It does not move
        # the other robot, or make any promise to the other owner.
        d.execute("update plant set gen=2,scope=2")
        d.execute("insert into Renewal values(?,?,?,?,?)",(term,role,purpose,cut,2))
        d.commit()
        return True

def renew_direct(path,role,term,purpose,cut):
    # Ordinary single local conditional role transaction; it has exactly
    # the same scope and no view of another owner's ledger.
    with sqlite3.connect(path,isolation_level=None) as d:
        d.execute("begin immediate")
        attempt=d.execute("""
          insert into Renewal
          select c.term,c.role,c.purpose,?,2 from Charter c join plant p
          where c.role=? and c.term=? and c.purpose=? and ?<c.expires
            and c.current=1 and c.acts='renew-only-once' and c.mode!='none'
            and p.slot=1 and p.gen=1
            and (select count(*) from Premise
                  where role=c.role and term=c.term and purpose=c.purpose
                    and cut=? and sign=1 and source='scope')=1
            and not exists(select 1 from Renewal where term=c.term)
        """,(cut,role,term,purpose,cut,cut)).rowcount
        if attempt:d.execute("update plant set gen=2,scope=2 where slot=1 and gen=1")
        d.commit()
        return bool(attempt)
