"""Frozen claim schema and exact dev-family coverage check."""
from dataclasses import dataclass
from hashlib import sha256
import json

@dataclass(frozen=True)
class Duty:
    name:str
    owner:str
    issuer:str
    kind:str
    scope:str
    deadline:int|None

@dataclass(frozen=True)
class Spec:
    run:str
    context:str
    duties:tuple
    owners:tuple

def checksum(rows):
    return sha256(json.dumps(rows,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def score(spec, packets, anchors):
    # Actual sources sealed independently of claim and in the same run.
    # Digests bind a specific source prefix; do not attest source truth.
    if set(packets)!=set(spec.owners) or set(anchors)!=set(spec.owners):
        return 'unsealed source'
    facts={}
    for owner,rows in packets.items():
        if (len(rows),checksum(rows))!=anchors[owner]:
            return 'unsealed source'
        for i,row in enumerate(rows,1):
            if row['run']!=spec.run or row['owner']!=owner or row['n']!=i:
                return 'wrong source run'
            ref=f'{owner}/{i}'
            facts[ref]=row
    results={}
    for duty in spec.duties:
        candidates=[r for r in facts.values() if r['owner']==duty.owner
                    and r['duty']==duty.name and r['kind']=='terminal']
        if len(candidates)!=1:
            results[duty.name]='owed' if not candidates else 'not unique'
            continue
        got=candidates[0]; e=facts.get(got.get('evidence'))
        if (got['scope']!=duty.scope or got['operation']!=duty.kind or e is None
                or e['kind']!='source' or e['scope']!=duty.scope
                or e['owner']!=duty.issuer or e['duty']!=duty.name
                or e['occurrence']!=got['occurrence'] or e['value']!=got['value']
                or e['operation']!=duty.kind):
            results[duty.name]='wrong terminal'
            continue
        if duty.deadline is not None:
            when=got.get('cut')
            if when is None: results[duty.name]='time open';continue
            if when>duty.deadline or e.get('cut',when)>when:
                results[duty.name]='late';continue
        results[duty.name]='pass'
    return results

def cover(specs, claimed, evidence):
    if dict(claimed)!=dict(specs):return 'changed envelope'
    if set(evidence)!=set(specs):return 'missing history'
    for k,spec in specs.items():
        report=score(spec,*evidence[k])
        if not isinstance(report,dict) or not all(v=='pass' for v in report.values()):
            return 'unproved'
    return 'pass'
