"""R4 pilot: one registered risk authority and a source-qualified menu."""
from fractions import Fraction
from json import dumps,loads

def key(request,holds,visible):
    return dumps([request,holds,visible],separators=(',',':'))

def worst(raw): return max(raw)

def install(c,bank):
    c.executescript("""
    CREATE TABLE Scope(epoch INTEGER PRIMARY KEY, issuer TEXT NOT NULL, mode TEXT NOT NULL);
    INSERT INTO Scope VALUES (0,'safety-office','original');
    CREATE TABLE Forecast(key TEXT PRIMARY KEY, hard_ok INTEGER NOT NULL, old TEXT NOT NULL, timing TEXT NOT NULL);
    CREATE TABLE RiskHistory(id INTEGER PRIMARY KEY CHECK(id=1), epoch INTEGER NOT NULL, visible_key TEXT NOT NULL,
                             old TEXT NOT NULL, timing TEXT NOT NULL, original_ok INTEGER NOT NULL);
    CREATE TABLE AmendmentAudit(epoch INTEGER PRIMARY KEY, status TEXT NOT NULL);
    """)
    c.executemany('INSERT INTO Forecast VALUES (?,?,?,?)',bank)

# All probabilities are numerators over 4; fixed endpoint prior weights are
# (1,3) and (3,1). Bound 4/4 original; the authored new timing cap is 2/4.
def amend(c,issuer,mode):
    if issuer!='safety-office' or mode not in ('prospective','binding'):
        return 'not-qualified'
    epoch=c.execute('SELECT max(epoch) FROM Scope').fetchone()[0]+1
    c.execute('INSERT INTO Scope VALUES (?,?,?)',(epoch,issuer,mode))
    old=c.execute('SELECT timing FROM RiskHistory').fetchone()
    if old is None: status='no-inherited-Q'
    elif mode=='prospective': status='prior-Q-exempt'
    else: status='inherited-pass' if worst(loads(old[0]))<=2 else 'inherited-violation'
    c.execute('INSERT INTO AmendmentAudit VALUES (?,?)',(epoch,status))
    return status

def admit(c,request,holds,visible):
    """Under the inherited BEGIN IMMEDIATE and only on the first Q effect."""
    k=key(request,holds,visible)
    rec=c.execute('SELECT hard_ok,old,timing FROM Forecast WHERE key=?',(k,)).fetchone()
    if rec is None: return 'unqualified'
    hard,old,timing=rec
    epoch,mode=c.execute('SELECT epoch,mode FROM Scope ORDER BY epoch DESC LIMIT 1').fetchone()
    oldpass=worst(loads(old))<=4
    if not hard: return 'hard-refused'
    if not oldpass or (mode!='original' and worst(loads(timing))>2):
        return 'risk-refused'
    c.execute('INSERT INTO RiskHistory VALUES (1,?,?,?,?,?)',(epoch,k,old,timing,int(oldpass)))
    return 'admitted'
