from pathlib import Path
import csv,re
base=Path(__file__).resolve().parent
def tab(p):
    with (base/p).open() as f:return list(csv.DictReader(f,delimiter="\t"))
def main():
    inventory={}
    for cmd,name in [('f','mechanism'),('entry','cleanroom')]:
        for s in (base/'inventory'/f'{name}.tex').read_text().splitlines():
            p=re.match(r'^\\'+cmd+r'\{([A-Z][0-9][0-9])\}\{([^{}]+)\}',s)
            if p:
                k,t=p.groups();assert k not in inventory;inventory[k]=t
    allids={r['id']:r['title'] for r in tab('inventory/census.tsv')}
    assert allids==inventory and len(allids)==110
    assert all(r['architecture_status']=='open' for r in tab('inventory/census.tsv'))
    former={r['id'] for i in range(8) for r in tab(f'prior/{i}.tsv')}
    assert len(former)==48 and former<=set(allids)
    a=tab('Attachments.tsv')
    for s in a:
        i=s['id']
        assert allids[i]==s['title'] and s['witness'] and s['limit']
        assert s['kind']==('strengthens-partial' if i in former else 'new-partial')
    x=former|{s['id'] for s in a}
    assert len(x)==50
    print('50 scoped evidence links, 110 architecture dispositions remain open')
if __name__=='__main__':main()
