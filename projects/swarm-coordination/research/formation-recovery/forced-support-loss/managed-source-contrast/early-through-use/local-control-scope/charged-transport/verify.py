"""Independent dispatch/service checks and report without floating-point goldens."""
from itertools import product
from collections import Counter
from pathlib import Path
import json,sys

def rows(path):
    return [json.loads(l) for l in Path(path).read_text().splitlines()]

def main():
    r=rows(sys.argv[1]); a=rows(sys.argv[2])
    worlds={(x['dim'],x['dead'],x['k'],tuple(x['e'])) for x in r}
    assert len(worlds)==4 and len(r)==288 and len(a)==40
    table=set();changed=set(); best={}
    for x in r:
        key=(x['dim'],x['dead'],x['k'],tuple(x['e']))
        y=x['result'];s=y['stats']
        assert y['qualified'] and s['old']==2 and s['independent']==2
        assert y['high']<(1.6 if x['dim']==2 else 1.65)
        n=x['limit']-x['nominal']
        width=(x['dim']+2,x['dim']*2+2,x['dim']*4+2)[('fixed8','float16','float32').index(x['codec'])]
        assert 0<=s['txbytes']-s['rxbytes']<=(width if x['loss'] else 0)
        if n==0 and x['codec']=='fixed8':
            assert y['full_rounds']==64 and not s.get('declined',0)
            assert bool(s.get('coast',0))==(x['loss'] or x['mode']=='affected')
            assert (s['txbytes']-s['rxbytes'])==(width if x['loss'] else 0)
        if x['codec']=='fixed8' and n<0:assert y['full_rounds']==63
        group=(key,x['body'],x['mode'],x['loss'],x['codec'],(n>0)-(n<0))
        assert group not in table
        table.add(group)
        if n==0 and x['mode']=='ok' and not x['loss']:
            result=[y['full_rounds'],s.get('coast',0),s.get('motion',0),s['txbytes']]
            best.setdefault(str(x['k']),{}).setdefault(x['codec'],[]).append(result)
    assert table=={(w,b,m,l,c,d) for w,b,(m,l),c,d in product(worlds,('coast','still'),
           (('ok',False),('ok',True),('affected',False),('unaffected',False)),('fixed8','float16','float32'),(-1,0,1))}
    for x in a:
        y=x['result'];s=y['stats']; case=x['change']
        assert y['qualified'] and s['independent']==2
        assert s.get('old',0)==(0 if case=='unqualified' else 2)
        assert s.get('old_owed',0)==(2 if case=='unqualified' else 0)
        assert y['full_rounds']==(63 if case in ('low-realization','high-realization') else 64)
        if case=='one-byte':assert s.get('motion',0)==0 and s['motion_owed']>0
        if case=='headroom': assert s['motion']>=1 and s.get('motion_owed',0)==0
        changed.add((x['dim'],x['dead'],x['k'],tuple(x['e']),x['body'],case))
    assert changed=={(*w,b,m) for w,b,m in product(worlds,('still','coast'),
         ('low-realization','high-realization','unqualified','one-byte','headroom'))}
    assert all(v['fixed8'][j][0]==64>v['float16'][j][0]>v['float32'][j][0] for v in best.values() for j in (0,1))
    print(json.dumps(dict(regimes=len(r),amendments=len(a),nominal=best,
          max_same_state_input_error=round(max(x['result']['max_same_state_input_error'] for x in r),6)),sort_keys=True))

if __name__=='__main__':main()
