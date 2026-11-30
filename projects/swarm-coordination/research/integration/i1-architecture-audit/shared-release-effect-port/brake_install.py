"""Only the support writer's installed decision gate changes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'brake'))
import check
from handshake import Support,token,transaction
from release import use,Source,Residual,exact_reply

class Shared(Support):
    def accept_terminal(self,p):
        with transaction(self.db):
            bound,held,_,_=self.state()
            good=(p is not None and tuple(p[0])==token and p[1] in ('committed','closed'))
            if good and bound==9:return 'already_rebound'
            if not held:return 'no_proof'
            # Install matched proof only from the source channel. Missing
            # evidence leaves the live row in support; the other rows show
            # that a lost packet is also consistent with old completion.
            if good:
                rows=(Residual((p[1],),0,(p[1],None if p[2] is None else tuple(p[2]))),)
                assert exact_reply(rows) is not None
            else:
                rows=(Residual(('live',),None),Residual(('already ended',),0))
                assert exact_reply(rows) is None
            def commit():
                _,_,pending,_=self.state()
                self.db.execute('update support set held=0,bound=?',(9 if pending else 8,))
                return 'released'
            from contextlib import nullcontext
            # Caller already owns the original writer lock; do not reopen.
            port=Source(token,rows,1,True,nullcontext,commit,lambda:'no_proof')
            result,_,_=use(port,1)
            return result

if __name__=='__main__':
    check.Support=Shared
    check.main()
