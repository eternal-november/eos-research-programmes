"""Independent requirements table: no native imports, route or solver outputs."""
import itertools, json
modes=(
  ('west','arrived',0,4,4),
  ('east','arrived',1,4,2),
  ('wide','arrived',0,4,None),
  ('wide','arrived',1,4,None),
  ('west','arrived',0,3,None),
  ('west','lost',0,4,None),
)
for l,r,read,scope,onset in itertools.product((False,True),(False,True),
        ('success','reply-lost'),modes,(0,1)):
    own=read=='success'
    print(json.dumps(dict(case=(l,r,read,scope[:4],onset),early_cuts=scope[-1],
        receipt_local=(own,True),shared_release=own,
        survey_report=('95/8','580c01040201') if scope[-1] else None)))
print(json.dumps(dict(cutoff='only-incompatible-slots',early_cuts=4,report_pending=True)))
