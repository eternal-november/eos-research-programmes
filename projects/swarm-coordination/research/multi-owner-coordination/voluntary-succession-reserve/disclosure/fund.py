"""Reserved model credits follow a delivered old writer disposition."""
import sys,json,sqlite3
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from protocol import FEE,OLD,NEW,closed,performed,quote,grant,pack
arm,policy=sys.argv[1:3]
cap,new_effort=map(int,sys.argv[3:5])
publisher=sys.argv[5]
db=sqlite3.connect('reserve.sqlite')
with db:
    db.executescript('''
      create table claims(role text primary key,state text, value int, price int);
      insert into claims values('old','exercise-held',4,0);
    ''')
def get(r):
    return db.execute('select state,value,price from claims where role=?',(r,)).fetchone()
def held():
    return db.execute('select sum(value) from claims').fetchone()[0]
known=None
def minimum_term():
    if known is None and policy=='require':return None
    outside=(known-1) if known is not None else 4
    if arm=='compiled':
        p=outside+1
        # Ten gross to the model project; old keeping its option is
        # the normalized zero-project-benefit default for this game.
        return p if max(FEE,p+FEE)<=cap and p+FEE<10 and FEE>new_effort else None
    # Ordinary same-power finite option selector. Cap, participation and
    # admissible old proof are not made easier in either arm.
    live=[b for b in range(1,10) if b>outside and FEE>new_effort and
          max(FEE,b+FEE)<=cap and 10-b-FEE>0]
    return max(live,key=lambda b:10-b-FEE) if live else None
def command(request):
    global known
    op,*args=request
    if op=='read-evidence':
        a,b,raw=args
        if b=='J' and a in ('C',publisher):
            known=next((p for p in (2,5) if raw==pack(0x62,OLD,p)),None)
        return known
    if op=='offer':
        p=minimum_term() if not args else args[0] # explicit no-margin control
        if p is None or not 1<=p<10 or max(FEE,p+FEE)>cap:return None
        with db:
            assert get('old')==('exercise-held',4,0)
            db.execute('update claims set state="option-held",value=?,price=? where role="old"',(max(FEE,p),p))
        return quote(p)
    if op=='observe-old':
        from_owner,sink,raw=args
        if (from_owner,sink)!=('C','J'):return None
        state,_,p=get('old')
        with db:
            if performed(raw,OLD) and state in ('exercise-held','option-held'):
                db.execute('update claims set state="exercise-due", value=4 where role="old"')
                return 'exercise-due'
            if state=='option-held' and closed(raw,p):
                db.execute('update claims set state="retirement-due",value=? where role="old"',(p,))
                return 'retirement-due'
        return None
    if op=='entrant-offer':
        with db:
            old,_,_=get('old')
            if old!='retirement-due' or held()+FEE>cap or FEE<=new_effort:return None
            db.execute('insert into claims values("new","operation-held",4,4)')
        return grant()
    if op=='observe-entrant':
        frm,sink,raw=args
        if (frm,sink)!=('B','J') or not performed(raw,NEW):return False
        with db:
            changed=db.execute('update claims set state="operation-due" where role="new" and state="operation-held"')
        return changed.rowcount==1
    if op=='audit':
        backing=held()
        assert backing<=cap
        return [backing,list(db.execute('select * from claims order by role'))]
    raise ValueError('unknown reserve action')
for ln in sys.stdin:print(json.dumps(command(json.loads(ln))),flush=True)
