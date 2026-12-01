"""Assessor-side only. Do not pass the private file or its path to a policy."""
from fractions import Fraction
from pathlib import Path
from subprocess import Popen, PIPE
from tempfile import TemporaryDirectory
import argparse, json, os, sys

EVENT = {
    'event': ('before-relay','after-read','never'),
    'cue': ('fresh','at-dispatch','old','absent'),
    'permission': ('either','one'),
    'load': ('free','busy','edge'),
    'notice': ('live','lost'),
    'grant': ('both','early','later','local'),
    'withdraw': ('none','later'),
}

def object_only(pairs):
    result = {}
    for k,v in pairs:
        if k in result: raise ValueError('duplicate JSON key')
        result[k] = v
    return result

def read(p):
    return json.loads(Path(p).read_text(), object_pairs_hook=object_only)

def private_case(obj):
    if type(obj) is not dict or obj.keys() != EVENT.keys():
        raise ValueError('private event schema mismatch')
    if any(type(obj[k]) is not str or obj[k] not in valid for k,valid in EVENT.items()):
        raise ValueError('private event outside the specified support')
    if (obj['event'] == 'never' and obj['cue'] == 'at-dispatch'
        or obj['withdraw'] == 'later' and obj['grant'] not in ('both', 'later')):
        raise ValueError('event vector has no distinct represented intervention')
    return tuple(obj[k] for k in EVENT)

def audit(output, motion):
    old, opened, left, right, aperture, tape, tail = output
    selected, token, held, proposed, _, back, reason = tail
    delivered = []
    tx = rx = 0
    duties = set()
    for k, (on_wire, accepted, payload, *_) in tape:
        t, src, dst, data, *_ = k.split()
        n = len(bytes.fromhex(data))
        if on_wire:
            tx += n
        if accepted:
            assert bytes.fromhex(data) == payload
            rx += n
            duties.add((src,dst,data))
            if dst == 'B' and data == '53070c010201':
                delivered.append(Fraction(t))
    assert len(delivered) <= 1 and len(left[2][1]) == len(right[2][1]) == 1
    assert bool(delivered) == (reason == 'settled')
    received = delivered[0] if delivered else None
    if received is not None: assert Fraction(proposed) == received
    assert tuple(motion)==('out','return')
    n_out,n_back=motion['out'][0],motion['return'][0]
    assert type(n_out) is int and 1 <= n_out <= 7
    assert n_back == back and type(back) is int and 1 <= back <= 5
    local = (('C','P','4c'),('B','Side','52'),('B','Far','58'))
    assert all(d in duties for d in local)
    # Motion, collision/hold and arrival were independently checked by the
    # frozen referee around the native source. Do not infer these from custody.
    egress = ('J','Side','59') in duties
    assert egress
    custody = any(src == 'J' and dst == selected and data == '53070c010201'
                  for src,dst,data in duties)
    assert custody == held
    full = old == (True,True) and opened and egress and received is not None and received <= 31
    return dict(old_work=list(old), aperture=aperture, independent_reports=True,
                inspection=True, inspection_cut=21+n_out, custody=custody, surface_settlement=str(received) if received else None,
                egress=egress, egress_moves=back, tx=tx, rx=rx,
                controller_verdict=reason, service_floor=full, selection=selected,
                scheduled=proposed, relay_permission_received=bool(token))

def preflight():
    # Validate against BOTH public source models, before any realization is
    # chosen by this runner. This rejects cards unsupported by the frozen
    # physical interface rather than counting exceptions as refusals.
    import run_maps  # Set up the pinned source import roots.
    import map_support as m
    from live_relay_actor import ports, visible
    if m.CLAIM == m.BEAM:
        raise ValueError('claimed crossing would also seal the probe edge')
    for direction,budget in (('out',7),('return',5)):
        p,z=m.prefix(direction,'checked',True)
        for scene in m.support:
            q=m.route(p[-1],z,m.common((scene,),True),'checked')
            if not q or len(p)+len(q)-2 > budget:
                raise ValueError('outside the frozen motion support')
    pair=tuple({port for port in ports if visible(s,port)} for s in m.support)
    if not all(len(x)==1 for x in pair) or pair[0]==pair[1]:
        raise ValueError('card must change the usable contact across the two maps')

def assess(case):
    import compare_triple as core
    import run_maps
    relay = core.relay
    result = []
    move=relay.realized_move
    # The assessor is outside these children. argv/stdin of the controller
    # still come exclusively from the existing source/port adapter.
    with Popen([sys.executable,'-I',str(relay.ROOT/'cops_relay_actor.py')],
               stdin=PIPE,stdout=PIPE,text=True) as p, TemporaryDirectory() as d:
        def cops(obs,roles,kind):
            print(json.dumps([obs,roles]),file=p.stdin,flush=True)
            return json.loads(p.stdout.readline())
        for k in ('checked','native-rifl'):
            root=Path(d)/k;root.mkdir()
            motion={}
            def observed(direction,*args):
                y=move(direction,*args)
                assert direction not in motion
                motion[direction]=y
                return y
            relay.realized_move=observed
            run_maps.Popen=core.NATIVE_POPEN if k=='checked' else core.compared_popen
            try:
                y=relay.joined.first.trial(root,True,False,'success','separate',k,
                      core.scenario(root,case,relay.decision if k=='checked' else cops,
                      core.schedule.direct if k=='checked' else core.schedule.published))
            finally:
                run_maps.Popen=core.NATIVE_POPEN
                relay.realized_move=move
            logs=[v.read_text() for v in root.rglob('native-index.calls')]
            assert (any('recover ok' in s for s in logs) and any('finish ok' in s for s in logs)) == (k=='native-rifl')
            result.append((y,audit(y,motion)))
        p.stdin.close();assert p.wait(timeout=5)==0
    a,b=result
    return dict(candidate=a[1],published_assembly=b[1],
                matched_native_trace=a[0]==b[0])

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('public_geometry')
    p.add_argument('private_event')
    a=p.parse_args()
    raw=read(a.public_geometry)
    if type(raw) is not dict or raw.keys() != {'map','relays'}:
        raise ValueError('public geometry interface mismatch')
    if not __debug__: raise RuntimeError("run without Python optimization")
    case=private_case(read(a.private_event))
    with TemporaryDirectory() as d:
        for key,env in [('map','CIVIL_MAP_SUPPORT_CARD'),('relays','CIVIL_RELAY_CARD')]:
            f=Path(d)/(key+'.json')
            f.write_text(json.dumps(raw[key],sort_keys=True))
            os.environ[env]=str(f)
        preflight()
        print(json.dumps(assess(case),sort_keys=True))
