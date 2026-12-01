"""A nonphysical reducer control. Not an experiment on either policy."""
from evaluate_four import assemble,ARMS

def measured(k,h):
    return dict(arm=k,status='measured',score={'full':h=='a'},native_trace_sha256=h)
x=[measured(k,'a') for k in ARMS]
assert assemble(x)['matched_native_trace'] is True
x[1]=measured(ARMS[1],'b')
y=assemble(x)
assert y['matched_native_trace'] is False and not y['arms'][ARMS[1]]['score']['full']
assert y['arms'][ARMS[0]]['score']['full']
x[0]=dict(arm=ARMS[0],status='harness-error',reason='wall-time-limit')
z=assemble(x)
assert z['status']=='incomplete-instrumentation' and z['matched_native_trace'] is None
assert z['arms'][ARMS[1]]==x[1] and 'score' not in z['arms'][ARMS[0]]
print('Reduction retains divergences and other arm outcomes after a harness error')
