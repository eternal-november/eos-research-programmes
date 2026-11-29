"""Offline integrity check for the existing #968 selection protocol.

This reads metadata commitments before a draw, never the source cases.
Independent authorship, timestamps and choice of trusted random event
remain separate obligations. These functions don't establish them.
"""
import hashlib
import json
import re

FIELDS=('changed_dependency','two_interfering_live_duties',
        'retained_effect_before_change','third_useful_duty',
        'actual_source_service_event','not_preinspected_variant')
CHOICES=('attested','contradicted','unknown')
H=re.compile(r'[0-9a-f]{64}')
HEX=re.compile(r'[0-9a-fA-F]+')

class Blocked(ValueError):
    pass

def check(cond,msg):
    if not cond:
        raise Blocked(msg)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def canonical(doc):
    return json.dumps(doc,sort_keys=True,separators=(',',':'),ensure_ascii=True,
                      allow_nan=False).encode('utf-8')

def fingerprint(doc):
    return digest(canonical(doc))

def hex_hash(data):
    return isinstance(data,str) and H.fullmatch(data) is not None

def name(data):
    return isinstance(data,str) and bool(data.strip())

def screen(freeze, rows):
    freeze_fields={'controller_pin','source_cover_pin','baseline_pin','metadata_digest',
                   'selection_rule','selector_or_event','provenance_record'}
    check(isinstance(freeze,dict) and set(freeze)==freeze_fields,'wrong freeze fields')
    for k in ('controller_pin','source_cover_pin','baseline_pin','metadata_digest'):
        check(hex_hash(freeze[k]),'missing immutable commitment: '+k)
    check(freeze['selection_rule'] in ('selector','draw-v1'),'undeclared selection policy')
    check(name(freeze['selector_or_event']) and name(freeze['provenance_record']),
          'missing independent role/event or provenance pointer')
    check(isinstance(rows,list) and fingerprint(rows)==freeze['metadata_digest'],
          'ordered manifest commitment does not match')
    ids=set(); commits=set(); results={}
    for r in rows:
        check(isinstance(r,dict) and set(r)=={
              'id','case_sha256','authorship_record','screen_record',
              'cuts','side_first_cut','screen'},'unexpected metadata fields; do not include case data')
        check(name(r['id']) and r['id'] not in ids,'bad or duplicate opaque identifier')
        ids.add(r['id'])
        v=r['case_sha256']
        check(hex_hash(v) and v not in commits,'bad or duplicate case content commitment')
        commits.add(v)
        check(name(r['authorship_record']) and name(r['screen_record']),
              'no case-specific independent author/screen record')
        facts=r['screen']
        check(isinstance(facts,dict) and set(facts)==set(FIELDS),'missing structural claims')
        check(all(x in CHOICES for x in facts.values()),'invalid structural claim status')
        numbers=[]
        for k,h in [('cuts',6),('side_first_cut',2)]:
            c=r[k]
            minimum=1 if k=='cuts' else 0
            check(c is None or (type(c) is int and c>=minimum),'expected qualified cut or null')
            numbers.append('unknown' if c is None else 'attested' if c<=h else 'contradicted')
        if r['cuts'] is not None and r['side_first_cut'] is not None:
            if r['side_first_cut']>r['cuts']:
                numbers.append('contradicted')
        classification=tuple(facts.values())+tuple(numbers)
        results[r['id']]=('ineligible' if 'contradicted' in classification else
                          'unresolved' if 'unknown' in classification else 'eligible')
    return results

def selection(freeze, rows, receipt):
    vetted=screen(freeze,rows)
    check(isinstance(receipt,dict) and receipt.get('freeze_sha256')==fingerprint(freeze),
          'selection not bound to exact freeze')
    pool=[r for r in rows if vetted[r['id']]=='eligible']
    check(pool,'no eligible source independent of the frozen policy')
    kind=freeze['selection_rule']
    if kind=='selector':
        check(set(receipt)=={'freeze_sha256','selector','selected','evidence_record'},
              'unexpected selector receipt fields')
        check(receipt['selector']==freeze['selector_or_event'] and name(receipt['evidence_record']),
              'wrong selector or missing external witness')
        hit=next((r for r in pool if r['id']==receipt['selected']),None)
        check(hit is not None,'selector did not name an eligible candidate')
    else:
        check(set(receipt)=={'freeze_sha256','event','seed_hex','evidence_record'},
              'unexpected draw receipt fields')
        check(receipt['event']==freeze['selector_or_event'] and name(receipt['evidence_record']),
              'wrong predeclared draw event or missing external witness')
        seed=receipt['seed_hex']
        check(isinstance(seed,str) and len(seed)==64 and HEX.fullmatch(seed) is not None,
              'draw requires exactly 32 externally supplied bytes')
        x=int(seed,16)
        # Reject nonuniform tail; do not pick a new seed ad hoc. The
        # preregistration must specify what to do if rejection occurs.
        ceiling=2**256-(2**256%len(pool))
        check(x<ceiling,'draw rejected by the fixed unbiased rule; no substitute selection')
        hit=pool[x%len(pool)]
    return hit['id'],hit['case_sha256']

def verify_open(freeze, rows, receipt, selected, payload):
    ident,committed=selection(freeze,rows,receipt)
    check(ident==selected,'not the selected case')
    check(isinstance(payload,bytes) and digest(payload)==committed,
          'opened case does not match its predeclared hash')
    return ident
