"""Replace the type-unsafe source join, keeping concrete legacy source calls."""
from pathlib import Path
from hashlib import sha1
p=Path(__file__).with_name('joint.py')
raw=p.read_bytes()
assert sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()=='4f39e272ac425de1b165b734a9d79c1b3cba76c8'
body=raw.decode()
where='from hall import assign,exact_brute'
assert body.count(where)==1
body=body.replace(where,where+'\nfrom cut_assembly import Scope,source_rows,interpret,Unassembled,retained_test_values')
where='    prepared=select(x,fiber,tuple(credits),reach)'
assert body.count(where)==1
body=body.replace(where,'''    scope=Scope()
    base=source_rows(scope,x,fiber,credits,epoch,reach)
    def check_join(rows):
        facts,banks,stock,paths,stamp=interpret(scope.check(rows))
        assert stamp==epoch
        # Controller and established direct arm still see the same values.
        if facts['old'] is not None:facts['old']=list(facts['old'])
        return select(facts,banks,stock,paths)
    prepared=check_join(base)''')
where='        disposition,plan,cut=select(x,fiber,tuple(credits),reach)'
assert body.count(where)==1
body=body.replace(where,'''        scope.new_cut()
        qualified=source_rows(scope,x,fiber,credits,epoch,reach)
        for idx in range(3):
            # Re-pair one previously authentic export without changing
            # the underlying source trace or simulating another fault.
            mixed=qualified[:idx]+base[idx:idx+1]+qualified[idx+1:]
            try:scope.check(mixed)
            except Unassembled:pass
            else:raise AssertionError('re-paired records across source cuts')
        disposition,plan,cut=check_join(qualified)
        changed={'read-retire':0,'cancel':0,'hold':1,'cut':2,'reassigned':2}[late]
        assert [i for i in range(3)
                if not retained_test_values(base[i],qualified[i])]==[changed]
        def shape(blocks):
            a,b,c,d,_=interpret(tuple(z.payload for z in blocks))
            return policy(a,b,c,d)[0]
        assert shape(qualified)==disposition
        # Selector ablation only: do not send the stale proposed command.
        # Exactly the changed dependency, not every earlier source value,
        # is materially necessary to get this cut's lawful disposition.
        for idx in range(3):
            mixed=qualified[:idx]+base[idx:idx+1]+qualified[idx+1:]
            assert (shape(mixed)!=disposition)==(idx==changed)''')
p.with_name('joint.py').write_text(body)
