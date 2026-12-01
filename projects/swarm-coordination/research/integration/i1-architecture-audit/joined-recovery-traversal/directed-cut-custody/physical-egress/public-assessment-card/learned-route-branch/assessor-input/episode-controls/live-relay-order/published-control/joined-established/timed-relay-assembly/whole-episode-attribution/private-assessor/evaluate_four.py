"""Independent examiner entry point; both candidate and null output are scored."""
import argparse,hashlib,json,os,signal,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction

ARMS=('joined','published','published_recovery','published_coordination')
ARGS={'prelude':('restart','nominal'),'there':(0,1),'back':(0,1),
      'contact_cut':(None,24,25),'relay':(True,False),'stale':(True,False),
      'return_limit':(4,5)}

def object_only(pairs):
    result={}
    for k,v in pairs:
        if k in result:raise ValueError('duplicate JSON key')
        result[k]=v
    return result

def read(path):
    return json.loads(Path(path).read_text(),object_pairs_hook=object_only)

def type_enum(value,values):
    return any(type(value) is type(v) and value==v for v in values)

def vector(o):
    if type(o) is not dict or o.keys()!=ARGS.keys():raise ValueError('event shape')
    if any(not type_enum(o[k],vals) for k,vals in ARGS.items()):raise ValueError('event value')
    return ('private-case',o['prelude']=='restart',o['there'],o['back'],
            o['contact_cut'],o['relay'],o['stale'],o['return_limit'])

def public_preflight(broken):
    import run_maps
    import map_support as m
    from live_relay_actor import ports,visible
    if m.CLAIM==m.BEAM:raise ValueError('standing claim overlaps probe')
    if set(ports)!={'A','Surface2'}:raise ValueError('relay population')
    for direction,budget in (('out',7),('return',5)):
        p,z=m.prefix(direction,'checked',broken)
        cuts=[]
        for scene in m.support:
            q=m.route(p[-1],z,m.common((scene,),broken),'checked')
            if not q or len(p)+len(q)-1>budget:
                raise ValueError('geometry outside source support')
            cuts.append(len(p)+len(q)-1)
        if direction=='return' and len(p)>4:
            raise ValueError('no safe probe within tight return budget')
    choices=[{p for p in ports if visible(s,p)} for s in m.support]
    if not all(len(c)==1 for c in choices) or choices[0]==choices[1]:
        raise ValueError('no change of sole qualified modeled contact')

def bytes_trace(obj):
    if type(obj) is bytes:return {'hex':obj.hex()}
    if type(obj) is Fraction:return str(obj)
    raise TypeError(type(obj).__name__)

def run_arm(key,case):
    import attribution as a
    (label,factual_recovery,factual_coordination),=tuple(x for x in a.ARMS if x[0]==key)
    rec='native-rifl' if factual_recovery else 'checked'
    route='native-rifl' if factual_coordination else 'checked'
    cmd=[sys.executable,'-I',str(a.relay.ROOT/'cops_relay_actor.py')]
    with TemporaryDirectory() as d:
        root=Path(d)
        child=None
        if factual_coordination:
            child=subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        try:
            def cops(obs,roles,kind):
                print(json.dumps([obs,roles]),file=child.stdin,flush=True)
                return json.loads(child.stdout.readline())
            a.maps.Popen=a.strong.compared_popen if factual_coordination else a.strong.NATIVE_POPEN
            stamp=[]
            go=a.tail(root,case,route,cops if factual_coordination else a.relay.decision,
                      a.strong.schedule.published if factual_coordination else a.strong.schedule.direct,stamp)
            if case[1]:
                y=a.relay.joined.first.trial(root,True,False,'success','separate',rec,go)
            else:
                y=a.nominal.trial(root,rec,go)
            assert y[-1]==stamp[0] and len(stamp)==1
            logs=[p.read_text() for p in root.rglob('native-index.calls')]
            clocks=(any('recover ok' in p for p in logs),any('finish ok' in p for p in logs))
            assert clocks==((True,True) if factual_recovery and case[1] else (False,False))
            k=a.score(y[-2],y[-1])
            duties={(src,dst,data) for raw,(_,rx,_,*_) in y[-2]
                    for t,src,dst,data,*_ in [raw.split()] if rx}
            earlier=(('C','P','4c'),('B','Side','52'),('B','Far','58'))
            local=[d in duties for d in earlier]
            actual_egress=('J','Side','59') in duties
            assert (k['egress'] is not None)==actual_egress
            floor=bool(k['full'] and all(y[0]) and y[1] and all(local))
            k.update(old_work=list(y[0]),old_diagnostics=local,aperture=bool(y[1]),
                     egress_status='verified' if actual_egress else 'owed',
                     report_status='settled' if k['settlement'] is not None else
                                   'held-only' if k['custody'] else 'owed',
                     full=floor,rifl_index_recovered=clocks[0],rifl_index_finished=clocks[1])
            trace=json.dumps(y,default=bytes_trace,separators=(',',':'),sort_keys=True)
            return dict(arm=label,status='measured',score=k,
                        native_trace_sha256=hashlib.sha256(trace.encode()).hexdigest())
        finally:
            a.maps.Popen=a.strong.NATIVE_POPEN
            if child is not None:
                child.stdin.close()
                assert child.wait(timeout=5)==0
                child.stdout.close()

def assemble(out):
    grid={v['arm']:v for v in out}
    assert set(grid)==set(ARMS) and len(out)==len(ARMS)
    complete=all(v['status']=='measured' for v in out)
    equal=None if not complete else len({v['native_trace_sha256'] for v in out})==1
    return dict(status='measured-all' if complete else 'incomplete-instrumentation',
                matched_native_trace=equal,arms=grid)

def measure(obj):
    out=[]
    for label in ARMS:
        argv=[sys.executable,'-B',str(Path(__file__).resolve()),'--arm',label]
        try:
            with subprocess.Popen(argv,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE,text=True,start_new_session=True) as worker:
                try:
                    raw,_=worker.communicate(json.dumps(obj),timeout=60)
                except subprocess.TimeoutExpired:
                    # Only this isolated examiner arm and its descendants.
                    os.killpg(worker.pid,signal.SIGKILL)
                    worker.communicate()
                    raise
            if worker.returncode!=0:
                out.append(dict(arm=label,status='harness-error',reason='child-exit'))
            else:
                v=json.loads(raw)
                if v['arm']!=label or v['status'] not in ('measured','harness-error'):
                    raise ValueError('wrong child result')
                out.append(v)
        except subprocess.TimeoutExpired:
            out.append(dict(arm=label,status='harness-error',reason='wall-time-limit'))
        except (OSError,ValueError,TypeError,KeyError):
            out.append(dict(arm=label,status='harness-error',reason='malformed-child-result'))
    return assemble(out)

def main():
    if not __debug__:raise RuntimeError('run with source checks enabled')
    p=argparse.ArgumentParser()
    p.add_argument('public',nargs='?')
    p.add_argument('private',nargs='?')
    p.add_argument('--arm',choices=ARMS)
    a=p.parse_args()
    if a.arm:
        # Only the local evaluator receives the private event tape.
        try:
            case=vector(json.loads(sys.stdin.read(),object_pairs_hook=object_only))
            out=run_arm(a.arm,case)
        except Exception as e:
            out=dict(arm=a.arm,status='harness-error',reason=type(e).__name__)
        print(json.dumps(out,sort_keys=True))
        return
    try:
        if a.public is None or a.private is None:raise ValueError('two files needed')
        obj=read(a.private)
        case=vector(obj)
        raw=read(a.public)
        if type(raw) is not dict or raw.keys()!={'map','relays'}:
            raise ValueError('public geometry interface')
        with TemporaryDirectory() as d:
            for key,k in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
                f=Path(d)/(key+'.json');f.write_text(json.dumps(raw[key],sort_keys=True))
                os.environ[k]=str(f)
            public_preflight(case[1])
            print(json.dumps(measure(obj),sort_keys=True))
    except (ValueError,AssertionError,KeyError,TypeError,OSError):
        print(json.dumps(dict(status='invalid-input'),sort_keys=True))
        raise SystemExit(2)

if __name__=='__main__': main()
