"""Only synthetic opaque metadata and tiny placeholder bytes."""
from copy import deepcopy
from preflight import FIELDS, Blocked, digest, fingerprint, screen, selection, verify_open

def mutate(o, **updates):
    return dict(o,**updates)

def case(label,status='attested',cuts=6,side=2):
    return {'id':label,'case_sha256':digest(label.encode()),'authorship_record':'external-author',
            'screen_record':'external-screen','cuts':cuts,'side_first_cut':side,
            'screen':{**dict.fromkeys(FIELDS,'attested'),'changed_dependency':status}}

rows=[case('a'),case('gap','unknown'),case('late',side=3),case('b'),case('c')]
freeze={'controller_pin':'0'*64,'source_cover_pin':'1'*64,'baseline_pin':'2'*64,
        'metadata_digest':fingerprint(rows),'selection_rule':'draw-v1',
        'selector_or_event':'predesignated external draw','provenance_record':'unverified synthetic'}
receipt={'freeze_sha256':fingerprint(freeze),'event':freeze['selector_or_event'],
         'seed_hex':('00'*31)+'01','evidence_record':'synthetic'}

n=0
def fails(fn,*args):
    global n
    try:
        fn(*args)
    except Blocked:
        n+=1
    else:
        raise AssertionError('invalid reading passed preflight')

assert list(screen(freeze,rows).items())==[
    ('a','eligible'),('gap','unresolved'),('late','ineligible'),('b','eligible'),('c','eligible')]
assert selection(freeze,rows,receipt)==('b',digest(b'b'))
assert verify_open(freeze,rows,receipt,'b',b'b')=='b'
fails(verify_open,freeze,rows,receipt,'b',b'a')
fails(verify_open,freeze,rows,receipt,'c',b'c')
fails(selection,freeze,rows,mutate(receipt,event='other'))
fails(selection,freeze,rows,mutate(receipt,seed_hex='ff'*32))
fails(selection,freeze,rows,mutate(receipt,seed_hex='0'))
fails(selection,freeze,list(reversed(rows)),receipt)
fails(selection,mutate(freeze,baseline_pin='3'*64),rows,receipt)
fails(selection,freeze,rows,mutate(receipt,extra='attempt to choose'))
revised=deepcopy(rows)
revised[1]['screen']['changed_dependency']='attested'
fails(selection,freeze,revised,receipt)
coarse=[case('no','unknown'),case('short',cuts=7)]
fr=mutate(freeze,metadata_digest=fingerprint(coarse))
fails(selection,fr,coarse,mutate(receipt,freeze_sha256=fingerprint(fr)))
repeated=rows+[mutate(rows[0],id='new')]
fails(screen,mutate(freeze,metadata_digest=fingerprint(repeated)),repeated)
extra=rows+[mutate(case('x'),solution='not metadata')]
fails(screen,mutate(freeze,metadata_digest=fingerprint(extra)),extra)
zero=[case('zero',cuts=0)]
fails(screen,mutate(freeze,metadata_digest=fingerprint(zero)),zero)
inconsistent=[case('inconsistent',cuts=1,side=2)]
assert screen(mutate(freeze,metadata_digest=fingerprint(inconsistent)),inconsistent)=={'inconsistent':'ineligible'}
external=mutate(freeze,selection_rule='selector',selector_or_event='outside selector')
witness={'freeze_sha256':fingerprint(external),'selector':'outside selector',
         'selected':'c','evidence_record':'synthetic'}
assert selection(external,rows,witness)==('c',digest(b'c'))
fails(selection,external,rows,mutate(witness,selected='gap'))
fails(selection,external,rows,mutate(witness,selector='policy author'))
print(f'{n} integrity/eligibility mutations rejected; no source case was opened or selected.')
