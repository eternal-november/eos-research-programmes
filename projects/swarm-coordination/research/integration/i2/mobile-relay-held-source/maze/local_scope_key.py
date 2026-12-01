"""Same endpoint consumer, source-qualified local key rather than radio grant."""
from endpoint_authority import Port,compile_image,play,H,A,PANEL,MAZES,panel,block,R,Q
from world import xy
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3

ORIGIN=(0,1)
SLOT=(0,Q(1,2))
SENSOR_RADIUS=Q(3,2)
def sensed(p):
    return sum((x-y)**2 for x,y in zip(xy(p),xy(A)))<=SENSOR_RADIUS**2

class KeyPort(Port):
    def __init__(self,path,condition):
        super().__init__(path,"split","crowded",True,condition=="retired-after")
        self.condition=condition
        with sqlite3.connect(path) as c:
            c.executescript("""
            create table probe(name text primary key, x int, y_twice int, generation int);
            
            create table key_observation(generation int, ts real);
            """)
            c.execute("insert into probe values('issuer-key',0,2,?)",(1 if condition=="old-key" else 2,))
    def acquire_scope(self,r,at,dst,payload,erased):
        assert dst=="A" and at==23.875 and not erased
        before=len(r.tape)
        scene=MAZES[2].boxes+(panel(PANEL),)
        if self.condition=="occupied":
            # Another qualified user occupies the sleeve, not the relay's
            # corridor. This fixture never pushes it aside for the grant.
            x,y=xy((0,Q(3,4)));h=Q(1,10)
            scene+=(("held-surface-sleeve",(x-h,x+h,y-h,y+h)),)
        # This supplier exports only the observed scoped local key,
        # never a chosen surface response.
        with self.effect_boundary():
            c=self.c
            source=c.execute("select x,y_twice from probe where name='issuer-key'").fetchone()
            src=(source[0],Q(source[1],2));assert src==ORIGIN
            if not block(src,SLOT,scene,R/4):
                c.execute("update probe set x=?,y_twice=? where name='issuer-key'",(0,1))
            x,twice,code=c.execute("select x,y_twice,generation from probe").fetchone()
            tip=(x,Q(twice,2))
            if not sensed(tip):return None
            assert tip==SLOT and not block(A,tip,scene,Q(0))
            c.execute("insert into key_observation values(?,?)",(code,at))
        assert len(r.tape)==before
        return str(code).encode()
    def check(self):
        with sqlite3.connect(self.actor) as c:
            h=c.execute("select proof from old_history").fetchone()
            q=c.execute("select proof from survey_close").fetchone()
            obs=c.execute("select generation from key_observation").fetchone()
            assert h==(self.copy[0],)
            assert bool(q)==(self.condition=="fresh")
            assert obs==(None if self.condition=="occupied" else (1,) if self.condition=="old-key" else (2,))
            assert c.execute("select * from diagnostic").fetchall()==[(3.25,)]
        assert self.result==(("survey-closed","commit") if self.condition=="fresh" else ("pending",None))

def main():
    img=compile_image(H,8,14,"same-cave-local-key-authority")
    with TemporaryDirectory() as w:
        for i,(h,condition) in enumerate(product(H,("fresh","occupied","old-key","retired-after"))):
            a=KeyPort(Path(w)/f"{i}.sqlite",condition)
            due,u,_,_=play(H,h,8,14,img,a)
            assert due<=8 and u<=14
            a.check()
    print("8 local-key transfer runs through unchanged endpoint consumer: physical authority uses no receive byte")
    print("occupied, old or subsequently retired key does not settle the survey; historical receipt and diagnostic survive")
if __name__=="__main__":main()
