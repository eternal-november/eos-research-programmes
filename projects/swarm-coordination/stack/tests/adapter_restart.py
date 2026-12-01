"""Exercise a process exit after commit and before reply via the actual adapter."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import sqlite3,sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from adapters import exchange

# This intercepts the test process's reply, not the command or decision.
# Python evaluates ask(...) and exits its SQLite transaction before print.
CUT_REPLY=r"""
import builtins, json, os, runpy, sys
target,script=sys.argv[1:3]
sys.argv=sys.argv[2:]
original=builtins.print
def close_at_reply(line,*args,**kwargs):
    if json.loads(line).get('kind')==target:
        os._exit(87)
    return original(line,*args,**kwargs)
builtins.print=close_at_reply
runpy.run_path(script,run_name='__main__')
"""
spawn=exchange.Popen
def instrument(target):
    def wrapped(argv,**opts):
        assert argv[1:3]==['-I','-B']
        return spawn([*argv[:3],'-c',CUT_REPLY,target,*argv[3:]],**opts)
    return wrapped

for domain in ('cave','warehouse'):
    with TemporaryDirectory() as d:
        root=Path(d)
        with patch.object(exchange,'Popen',instrument('installed')):
            try:
                with exchange.installed(domain,root,('4','5')) as ctl:
                    ctl('stage','split','scoped')
            except RuntimeError as e:
                assert 'canonical role' in str(e)
            else:
                raise AssertionError('installation reply should be lost')
        with sqlite3.connect(root/'role.sqlite') as db:
            assert db.execute('select profile,place from staged').fetchone()==('split','Side')
        with exchange.installed(domain,root,('4','5')) as ctl:
            assert ctl('stage','split','scoped')=='Side'
            try:ctl('stage','fixed','scoped')
            except RuntimeError as e:
                assert 'different profile already installed' in str(e)
            else:raise AssertionError('different profile must be refused')
            assert ctl('stage','split','scoped')=='Side'

    with TemporaryDirectory() as d:
        root=Path(d)
        valid=['30',['P',1,'3','5','85']]
        with patch.object(exchange,'Popen',instrument('recorded')):
            try:
                with exchange.installed(domain,root,('4','5')) as ctl:
                    assert ctl('stage','move','scoped') is None
                    ctl('observe',valid)
            except RuntimeError as e:
                assert 'canonical role' in str(e)
            else:
                raise AssertionError('process should exit before replying')
        with sqlite3.connect(root/'role.sqlite') as db:
            # Independently verify that the instrumented exit occurred after commit.
            assert db.execute('select observed is not null from staged').fetchone()==(1,)
        assert not (root/'compatibility-observation.json').exists()
        with exchange.installed(domain,root,('4','5')) as ctl:
            assert ctl('resume')==['A',valid]
            assert ctl('observe',valid) is True
            assert ctl('observe',['30',['P',1,'3','5','86']]) is False
            assert ctl('resume')==['A',valid]

    # A change to the old wire echo that makes no difference to the
    # solver still isn't a retry of the originally committed capture.
    with TemporaryDirectory() as d:
        root=Path(d)
        raw=['30',['P',1,'3','5','aa']]
        with exchange.installed(domain,root,('4','5')) as ctl:
            assert ctl('stage','move','scoped') is None
            assert ctl('observe',raw) is True
            assert ctl('observe',['30',['P',1,'3','5','bb']]) is False
            assert ctl('resume')==[None,raw]
print('canonical adapters: lost install/record replies, exact retries and conflicts passed')
