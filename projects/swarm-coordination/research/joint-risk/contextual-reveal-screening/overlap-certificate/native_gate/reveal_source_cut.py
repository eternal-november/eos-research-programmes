"""Project the existing #889 clock/worker branch to actual pending receipts."""
import ast,json,sqlite3,sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from clock_law import source, fit, earliest_after
from dataclasses import dataclass

src=ast.parse(Path('bridge.py').read_text())
# Use exact old setup and subprocess invocation, without requiring the
# unrelated full C++ radio/dock binary in this projected source check.
self_script=__file__
fn=[x for x in src.body if isinstance(x,ast.FunctionDef)
    and x.name in ('start','invoke_gate','gate_setup')]
exec(compile(ast.Module(body=fn,type_ignores=[]),'bridge.py','exec'))
def snapshot(p,sql,args=()):
    with start(p) as c:return c.execute(sql,args).fetchall()

@dataclass(frozen=True)
class SourceRow:
    request: tuple
    visible: tuple
    original: tuple
    installed: tuple
    retry: tuple|None
    contact: bool

    def scope(self):
        return (self.original,self.installed,self.retry,self.contact)

def follow(db,g,phase,cal,rule,cut,authorize=None):
    before=gate_setup(db,g)
    todo=snapshot(db,'SELECT key,nominal,span FROM Pending WHERE key=\'Q\'')
    assert len(todo)==1 and snapshot(db,"SELECT * FROM Receipt WHERE key='Q'")==[]
    def echo(rs):
        with start(db) as c:c.executemany("INSERT INTO Echo VALUES (?,?,?)",rs)
    hold=g['hulls'][1][1]
    at,stamp=source(cal,phase,hold,echo)
    samples=tuple(snapshot(db,"SELECT s,g,r FROM Echo ORDER BY s"))
    limits=fit(samples)
    assert invoke_gate(db,('apply','M',before,'effect','reply'),0)=='closed'
    if authorize is not None:
        holds=tuple(snapshot(db,"SELECT start,finish FROM Hold ORDER BY start,finish"))
        if not authorize(todo[0],holds,(stamp,samples)):
            assert snapshot(db,"SELECT key FROM Receipt")==[('M',)]
            assert snapshot(db,"SELECT key FROM Installed")==[('M',)]
            assert snapshot(db,"SELECT key FROM Pending WHERE key='Q'")==[('Q',)]
            return None
    action=('apply','Q',at,rule)
    assert invoke_gate(db,(*action,cut,stamp),51 if cut=='before' else 52)==''
    got=invoke_gate(db,(*action,'reply',stamp),0)
    initial_receipt=snapshot(db,"SELECT key,at,decision FROM Receipt WHERE key='Q'")
    assert initial_receipt==[('Q',at,got)]
    assert snapshot(db,'SELECT key,nominal,span FROM Pending WHERE key=\'Q\'')==todo
    retry=None
    if got=='blocked':
        wait=hold+1-at if rule=='effect' else earliest_after(hold,stamp,limits)
        assert wait>0
        assert invoke_gate(db,('issue','Q2',before+2_000_000,250000),43)==''
        assert invoke_gate(db,('apply','Q2',at+wait,rule,'reply',stamp+wait),0)=='closed'
        retry=snapshot(db,"SELECT key,at,decision FROM Receipt WHERE key='Q2'")[0]
    events=snapshot(db,"SELECT key,start,finish FROM Installed")
    core=g['cores'][1]
    contact=any(max(core[0],a)<=min(core[1],b) for _,a,b in events)
    assert contact==(rule=='stamp' and phase==0)
    assert snapshot(db,"SELECT key,at,decision FROM Receipt WHERE key='Q'")==initial_receipt
    assert ('Q',at,got)==initial_receipt[0]
    return SourceRow(todo[0],(stamp,samples),initial_receipt[0],tuple(sorted(events)),retry,contact)

def replay():
    out={}
    portals=[json.loads(line) for line in Path('PORTAL.jsonl').read_text().splitlines()]
    with TemporaryDirectory() as tmp:
        p=Path(tmp)
        for i,(g,phase,(cal,rule),cut) in enumerate(product(portals,(0,1),
            (('wide','stamp'),('wide','bounded'),('narrow','bounded'),
             ('cumulative','bounded'),('wide','effect')),('before','after'))):
            out[g['gate'],phase,cal,rule,cut]=follow(p/str(i),g,phase,cal,rule,cut)
    for gate,cal,rule in product((0,1),('wide','narrow','cumulative'),('stamp','bounded','effect')):
        if (gate,0,cal,rule,'before') not in out:continue
        for phase in (0,1):
            assert out[gate,phase,cal,rule,'before']==out[gate,phase,cal,rule,'after']
    return out

if __name__=='__main__':
    print(len(replay()),'existing phase/rule/gate/death rows; old pending request, actual decision and distinct retry kept')
