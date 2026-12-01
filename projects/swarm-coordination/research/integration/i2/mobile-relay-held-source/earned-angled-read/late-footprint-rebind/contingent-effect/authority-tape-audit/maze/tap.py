"""Generate precise observation-only taps in a separately pinned runtime."""
from pathlib import Path
p=Path(__file__).with_name('select_at_effect.py')
s=p.read_text()
def edit(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
edit('policy_name):\n    with closing','policy_name,emit):\n    with closing')
edit("        register(c,hold_allowed)","""        register(c,hold_allowed)
        delay,=c.execute('SELECT max_delay FROM prior_service').fetchone()
        emit('contract',delay,detour_allowed,31)
        def reg(t):
            rebind(authority,t)
            live,armed,pending=authority.execute('SELECT * FROM authority').fetchone()
            emit('request',t)
            if not pending:emit('activation',t,live)""")
edit("        ans=actor('start',start,31,'sense')","""        emit('delivery','P','J',start,'1.25')
        def local(*msg):
            res=actor(*msg)
            emit('actor',msg,res)
            return res
        ans=local('start',start,31,'sense')""")
edit("            ans=actor('measured',d,look(0,d))","""            raw=look(0,d)
            emit('ray',cuts,d,raw)
            ans=local('measured',d,raw)""")
edit("if timing=='before':rebind(authority,2)","if timing=='before':reg(2)")
edit("if timing=='inside':rebind(authority,2)","if timing=='inside':reg(2)")
edit("p=choose(c,policy_name,ans[2],detour_allowed)","""p=choose(c,policy_name,ans[2],detour_allowed)
        live,armed,_=c.execute('SELECT * FROM authority').fetchone()
        emit('choice',2,live,armed,p)""")
edit("        assert wire(radio,'4.5','Side','Far',b'D')=='44'","""        delivered=wire(radio,'4.5','Side','Far',b'D')
        assert delivered=='44'
        emit('delivery','Side','Far',delivered,'4.5')""")
edit("                n+=1\n                if p==SHORT:assert clear(c)==(timing=='inside')\n                if n==1 and timing=='after':rebind(authority,3)","""                n+=1
                emit('swept',cuts+n,epoch,u,v)
                if p==SHORT:
                    queued=clear(c)
                    assert queued==(timing=='inside')
                    emit('clearance',cuts+n)
                    if queued:emit('activation',cuts+n,2)
                if n==1 and timing=='after':reg(3)""")
edit("            assert arrival<=31 and wire(radio,str(8+arrival),'J','B',b'S')=='53'","""            assert arrival<=31
            delivered=wire(radio,str(8+arrival),'J','B',b'S')
            assert delivered=='53'
            emit('delivery','J','B',delivered,str(8+arrival))""")
edit("if timing=='after' and not p:rebind(authority,3)","if timing=='after' and not p:reg(3)")
p.with_name('_tapped.py').write_text(s[:s.index('def main():')])
