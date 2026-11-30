"""Independent finite audit of dynamic source-owned obligations."""
import hashlib,json
from dataclasses import dataclass

SOURCES=('authority','history','receiver')
@dataclass(frozen=True)
class Contract:
    old:str
    side:str
    scope:str
    grant:int
    terminal:int
    due:int
    side_due:int

def digest(rows):
    return hashlib.sha256(json.dumps(rows,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def audit(raw,anchors,c,claim):
    # Anchors come independently from the registered source's complete
    # committed prefix at the selected cutoff. Not part of the claim.
    by={}
    for actor in SOURCES:
        if actor not in raw or actor not in anchors:return 'source open'
        rows=raw[actor]
        if anchors[actor]!=(c.terminal,len(rows),digest(rows)):return 'source open'
        if any(r['n']!=i+1 or r['actor']!=actor or r['cut']>c.terminal
               for i,r in enumerate(rows)):return 'source open'
        if [r['cut'] for r in rows]!=sorted(r['cut'] for r in rows):return 'source order'
        by[actor]=rows
    authority=by['authority']
    active=[r for r in authority if r['kind']=='activate' and r['subject']==c.old]
    if len(active)>1:return 'duplicate duty'
    seal=[r for r in authority if r['kind']=='seal' and r['subject']==c.old]
    if active:
        a=active[0]
        if a['scope']!=c.scope or a['grant']!=c.grant or (seal and seal[0]['n']<a['n']):
            return 'bad activation'
    elif not any(r['scope']==c.scope for r in seal):
        return 'trigger open'
    paid=[r for r in by['receiver'] if r['kind']=='settle' and r['subject']==c.old]
    if len(paid)>1:return 'duplicate settlement'
    if paid:
        r=paid[0]
        rows={f"{s['actor']}/{s['n']}":s for table in by.values() for s in table}
        observed=rows.get(r['callback'])
        hist=rows.get(r['evidence'])
        if not active or active[0]['cut']>r['cut']:return 'no duty authority'
        for witness,actor,key in ((observed,'receiver','callback'),(hist,'history','effect')):
            if (not witness or witness['actor']!=actor or witness['kind']!=key
                    or witness['subject']!=c.old or witness['scope']!=c.scope
                    or witness['value']!=r['value'] or witness['cut']>r['cut']):
                return 'wrong receipt'
        if observed['n']>=r['n'] or hist['cut']>observed['cut'] or r['scope']!=c.scope:
            return 'wrong receipt'
        if r['cut']>c.due:return 'late settlement'
    if not any(r['kind']=='separate' and r['subject']==c.side and r['cut']<=c.side_due
               for r in by['receiver']):return 'unpaid independent duty'
    if active and not paid:return 'old owed'
    return 'accepted' if claim==('paid' if active else 'not owed') else 'claim disagrees'

def review(raw,anchors,registered,claim,claimed_contract):
    # A controller cannot promote a shortened statement of the promises.
    # Neither registered nor the anchors are accepted from the claimant.
    if claimed_contract!=registered:return 'changed requirements'
    return audit(raw,anchors,registered,claim)
