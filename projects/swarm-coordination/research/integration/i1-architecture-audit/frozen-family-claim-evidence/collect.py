"""Source-facing evaluator adapters for two exact frozen development missions."""
from contextlib import closing
from copy import deepcopy
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from sys import path
from unittest.mock import patch
import json, sqlite3
from manifest import Duty,Spec,score,checksum,cover
import consume_warehouse as wh
from route import World
path.insert(0,str(Path(__file__).resolve().parent/'brake-run'))
import consume as br
from terminal import FIRST, AUDIT
from shape_bind import family

def recorder(run):
    packets={}
    def add(owner,duty,kind,operation,scope,occurrence,value,**more):
        rows=packets.setdefault(owner,[])
        rows.append(dict(run=run,owner=owner,n=len(rows)+1,duty=duty,kind=kind,
                         operation=operation,scope=scope,occurrence=occurrence,value=value,**more))
        return f'{owner}/{len(rows)}'
    return packets,add

def seal(packets):
    return {k:(len(v),checksum(v)) for k,v in packets.items()}

def warehouse_spec(run,local):
    return Spec(run,'warehouse-five' if local else 'warehouse-four',(
        Duty('inspection-old','warehouse-writer','warehouse-source','shelf flag','active face',5 if local else 4),
        Duty('diagnostic','broker','broker','callback','diagnostic-at-base',2)),
        ('warehouse-source','warehouse-writer','broker'))

def warehouse(root,spec,worlds,w,local,marked):
    packets,add=recorder(spec.run)
    actual_cb=[]
    class Capture:
        def __wrapped__(self,*args):
            out=wh.readout_original.__wrapped__(*args)
            actual_cb.append(out)
            return out
    wh.readout_original=wh.readout
    with patch.object(wh,'readout',Capture()):
        warehouse=wh.make(marked)
        writer=root/'warehouse'
        o,cut,face,ax=wh.operate(writer,warehouse,worlds,w,4 if local else 5,local,"RIGHT" if local else None)
    assert len(actual_cb)==1 and actual_cb[0][1] # actual broker callback
    wh.settle(writer,o,cut,cut)
    # Compare durable row to independently read physical native shelf status.
    with closing(sqlite3.connect(writer)) as d:
        auth,deadline=d.execute('select face,deadline from duty').fetchone()
        assert tuple(json.loads(auth))==face and ax==face[0]
        saved=d.execute('select name,face,observed,value from result').fetchone()
    shelf=next(s for s in warehouse.shelfs if (s.x,s.y)==face)
    scope='active face'
    eid=add('warehouse-source','inspection-old','source','shelf flag',scope,auth,
            int(shelf in warehouse.request_queue),cut=cut)
    if saved:
        name,target,observed,value=saved
        add('warehouse-writer',name,'terminal','shelf flag',scope,target,value,
            cut=observed,evidence=eid)
    if actual_cb[0][1]:
        cb=add('broker','diagnostic','source','callback','diagnostic-at-base','Q/side',4,cut=2)
        add('broker','diagnostic','terminal','callback','diagnostic-at-base','Q/side',4,cut=2,evidence=cb)
    return packets

def brake_spec(run,context,timed=False):
    return Spec(run,context,(
        Duty(AUDIT,'audit-writer','brake-actuator','exact first pulse',FIRST,6 if timed else None),
        Duty('separate stop','other-actuator','other-actuator','stop','side actuator',None)),
        ('brake-actuator','audit-writer','other-actuator'))

def brake(root,spec,worlds,w):
    packets,add=recorder(spec.run)
    br.trial(root,worlds,w,'none',None)
    _,old=br.plant(root/'act','evaluate')
    side=br.plant(root/'side','evaluate')[0][:2]
    x=add('brake-actuator',AUDIT,'source','exact first pulse',FIRST,FIRST,old[0][-1],cut=1)
    with closing(sqlite3.connect(root/'sink')) as d:
        saved=d.execute('select occurrence,value from result').fetchone()
    if saved:
        occ,v=saved
        # The existing writer does not persist the application cut; this
        # evidence can certify exact settlement, not its deadline.
        add('audit-writer',AUDIT,'terminal','exact first pulse',FIRST,occ,v,evidence=x)
    else: packets['audit-writer']=[]
    if side==[0,0]:
        s=add('other-actuator','separate stop','source','stop','side actuator','stop-slot-0',0)
        add('other-actuator','separate stop','terminal','stop','side actuator','stop-slot-0',0,evidence=s)
    return packets

def main():
    specs={}; results={}; evidence={}; scopes=[]; sample=None
    primary=tuple(World(x) for x in ('none','left','right'))
    wide=primary+(World('left',False),World('right',False))
    with TemporaryDirectory() as d:
        root=Path(d)
        # Spec/required duties are set before collecting any evidence.
        for local in (False,True):
            for i,(w,mark) in enumerate(product(wide if local else primary,(False,True))):
                spec=warehouse_spec(f'warehouse-{int(local)}-{i}',local)
                r=root/spec.run;r.mkdir()
                data=warehouse(r,spec,wide if local else primary,w,local,mark)
                specs[spec.run]=spec
                evidence[spec.run]=(data,seal(data))
                results[spec.run]=score(spec,*evidence[spec.run])
                assert results[spec.run]=={'inspection-old':'pass','diagnostic':'pass'}
                if sample is None:sample=(spec,data,seal(data))
        spec,data,anchors=sample
        narrowed=deepcopy(data);narrowed['warehouse-writer']=[]
        assert score(spec,narrowed,anchors)=='unsealed source'
        assert score(spec,narrowed,seal(narrowed))['inspection-old']=='owed'
        def swap(rows):rows['warehouse-writer'][0]['run']='other'
        swapped=deepcopy(data);swap(swapped)
        assert score(spec,swapped,seal(swapped))=='wrong source run'
        other=deepcopy(data);other['warehouse-writer'][0]['occurrence']='wrong face'
        assert score(spec,other,seal(other))['inspection-old']=='wrong terminal'
        delayed=deepcopy(data);delayed['warehouse-writer'][0]['cut']+=1
        assert score(spec,delayed,seal(delayed))['inspection-old']=='late'
        assert cover(specs,specs,evidence)=='pass'
        assert cover(specs,specs,{k:v for k,v in evidence.items() if k!=spec.run})=='missing history'
        # Keep the joint support explicit. Both settings of grant and
        # observer survival appear in the nominal joint family marginals.
        nominal=family()+family(force=True)+family(capture=False)
        widened=nominal+family(force=True,capture=False)
        assert {w.force for w in nominal}=={w.force for w in widened}
        assert {w.capture_ok for w in nominal}=={w.capture_ok for w in widened}
        assert br.bind(True).make("local","qualified")(frozenset(br.Node(w) for w in nominal))
        assert not br.bind(True).make("local","qualified")(frozenset(br.Node(w) for w in widened))
        for mode,worlds,w in (
            ('nominal',nominal,next(w for w in nominal if w.audit and w.force)),
            ('added-overlap',widened,next(w for w in widened if w.audit and w.force and not w.capture_ok))):
            spec=brake_spec(mode,mode)
            r=root/spec.run;r.mkdir()
            data=brake(r,spec,worlds,w)
            res=score(spec,data,seal(data));scopes.append(res)
            if mode=='nominal':
                assert score(brake_spec(mode,mode,timed=True),data,seal(data))[AUDIT]=='time open'
        assert scopes==[{AUDIT:'pass','separate stop':'pass'},
                        {AUDIT:'owed','separate stop':'pass'}]
        extended={**specs,spec.run:spec}
        assert cover(specs,extended,evidence)=='changed envelope'
    print('All 16 warehouse histories: exact local applied result and separate native callback.')
    print('Reject omitted source rows, missing application, mixed history, wrong face, and late settlement.')
    print('Brake: preserve exact audit and separate stop in nominal; report audit owed in widened joint support.')
    print('Existing brake writer does not justify an independent timed receipt claim from its durable record.')
if __name__=='__main__':main()
