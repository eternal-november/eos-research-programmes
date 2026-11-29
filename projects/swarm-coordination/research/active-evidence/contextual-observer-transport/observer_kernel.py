"""The registered 6->7 observer. Raw qualification stays at the producer."""
from inherited_clock import Bounds

SCHEMA = """
CREATE TABLE ObserverContext(
 old INTEGER NOT NULL, live INTEGER NOT NULL, PRIMARY KEY(old,live),
 CHECK(old=6 AND live=7));
CREATE TABLE ObserverAxis(
 axis TEXT PRIMARY KEY CHECK(axis IN ('old','live','delta')),
 low INTEGER NOT NULL, high INTEGER NOT NULL);
CREATE TRIGGER observer_promote AFTER INSERT ON ClockHandoff
BEGIN
 SELECT CASE WHEN NEW.old<>6 OR NEW.new<>7 OR
   NOT EXISTS(SELECT 1 FROM ActiveClock WHERE era=NEW.new)
 THEN RAISE(ABORT,'unregistered clock handoff') END;
 INSERT INTO ObserverContext VALUES(NEW.old,NEW.new);
END;
CREATE TRIGGER observer_echo AFTER INSERT ON Echo
BEGIN
 SELECT CASE WHEN typeof(NEW.s)<>'integer' OR typeof(NEW.g)<>'integer'
    OR typeof(NEW.r)<>'integer' OR NEW.s>NEW.r
    OR NEW.s NOT BETWEEN -1000000000000 AND 1000000000000
    OR NEW.g NOT BETWEEN -1000000000000 AND 1000000000000
    OR NEW.r NOT BETWEEN -1000000000000 AND 1000000000000
    OR NOT EXISTS(
 SELECT 1 FROM ObserverContext c JOIN ActiveClock a ON a.era=c.live
 WHERE NEW.era IN(c.old,c.live))
 THEN RAISE(ABORT,'unqualified echo record') END;
 INSERT INTO ObserverAxis VALUES(CASE WHEN NEW.era=6 THEN 'old' ELSE 'live' END,
 NEW.g-NEW.r,NEW.g-NEW.s)
 ON CONFLICT(axis) DO UPDATE SET
 low=max(low,excluded.low),high=min(high,excluded.high);
END;
CREATE TRIGGER observer_bridge AFTER INSERT ON ClockBridge
BEGIN
 SELECT CASE WHEN typeof(NEW.low)<>'integer' OR typeof(NEW.high)<>'integer'
    OR NEW.low>NEW.high OR NEW.low < -2000000000000 OR NEW.high > 2000000000000
    OR NOT EXISTS(
 SELECT 1 FROM ObserverContext c JOIN ActiveClock a ON a.era=c.live
 WHERE NEW.old=c.old AND NEW.new=c.live)
 THEN RAISE(ABORT,'unqualified bridge record') END;
 INSERT INTO ObserverAxis VALUES('delta',NEW.low,NEW.high)
 ON CONFLICT(axis) DO UPDATE SET
 low=max(low,excluded.low),high=min(high,excluded.high);
END;
CREATE TRIGGER observer_no_echo_rewrite BEFORE UPDATE ON Echo
BEGIN SELECT RAISE(ABORT,'nonmonotone evidence edit requires requalification'); END;
CREATE TRIGGER observer_no_echo_erase BEFORE DELETE ON Echo
BEGIN SELECT RAISE(ABORT,'nonmonotone evidence edit requires requalification'); END;
CREATE TRIGGER observer_no_bridge_rewrite BEFORE UPDATE ON ClockBridge
BEGIN SELECT RAISE(ABORT,'nonmonotone evidence edit requires requalification'); END;
CREATE TRIGGER observer_no_bridge_erase BEFORE DELETE ON ClockBridge
BEGIN SELECT RAISE(ABORT,'nonmonotone evidence edit requires requalification'); END;
"""

class UnqualifiedContext(ValueError):
    pass

def transported(db):
    """Reader needs at most three aggregate rows, not the raw prefix."""
    [(old,live)] = db.execute(
        "SELECT c.old,c.live FROM ObserverContext c JOIN ActiveClock a ON a.era=c.live"
    ).fetchall() or [(None,None)]
    if (old,live)!=(6,7):
        raise UnqualifiedContext('no eligible clock context')
    axes = {key: Bounds(lo,hi) for key,lo,hi in
            db.execute("SELECT axis,low,high FROM ObserverAxis")}
    if 'live' not in axes or ('delta' in axes and 'old' not in axes):
        raise UnqualifiedContext('missing required axis')
    x=axes['live']
    if 'delta' in axes:
        a,d=axes['old'],axes['delta']
        if a.low>a.high or d.low>d.high:
            raise UnqualifiedContext('inconsistent joint clock evidence')
        x=Bounds(max(x.low,a.low+d.low),min(x.high,a.high+d.high))
    if x.low>x.high:
        raise UnqualifiedContext('no consistent live offset')
    return x
