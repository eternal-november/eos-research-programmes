"""Role-local fixed-topology step of the pinned symmetric backstepping law."""
from dataclasses import dataclass
from hashlib import sha256
import json
import numpy as np
from constrained_omrs.barrier import CollisionBarrier, EdgeBarrier

@dataclass(frozen=True)
class Book:
    role: int
    incident: str
    dimension: int
    near: float
    far: float
    gains: object
    edges: tuple  # neighbor, canonical edge orientation, nominal relative displacement
    collision: tuple  # locally sensed possible physical participants
    live: bool = True

    def signature(self):
        v=[self.role,self.incident,self.dimension,self.near,self.far,vars(self.gains),self.edges,self.collision,self.live]
        return sha256(json.dumps(v,sort_keys=True,separators=(',',':')).encode()).hexdigest()

    @property
    def observed(self):
        return {self.role,*[j for j,_,_ in self.edges],*self.collision}

@dataclass(frozen=True)
class Error:
    publisher: int
    tick: int
    signature: str
    body: tuple

def saturation(z,L):
    r=np.linalg.norm(z)
    return (2*L/np.pi)*np.arctan(np.pi*r/(2*L))*z/r if r>0 else np.zeros_like(z)

def directional(z,d,L):
    r=np.linalg.norm(z)
    if r<=1e-12:return d
    n=z/r
    rho=(2*L/np.pi)*np.arctan(np.pi*r/(2*L))
    return (rho/r)*d+(1./(1.+(np.pi*r/(2*L))**2)-rho/r)*(n@d)*n

class Role:
    """No graph, remote copy of a star, or all-robot state passed to this object."""
    def __init__(self,book):
        self.book=book
        self.signature=book.signature()
        self.wire={j:(sign,EdgeBarrier(np.asarray(off),book.near,book.far))
                   for j,sign,off in book.edges}
        self.collision=CollisionBarrier(book.near,book.far,book.gains.collision_weight)

    def measure(self,tick,obs):
        b=self.book
        assert {b.role,*self.wire}<=obs.keys()<=b.observed
        pos,vel=obs[b.role]
        q=np.zeros(b.dimension);qd=q.copy()
        for j,(sign,barrier) in self.wire.items():
            p,v=obs[j]
            error=sign*(pos-p)-barrier.desired_relative
            _,g,H=barrier.value_gradient_hessian(error)
            q+=sign*g
            qd+=H@(vel-v)
        for j in b.collision:
            if j not in obs:continue # complete nearby sensor, not arbitrary erasure
            p,v=obs[j]
            _,g,H=self.collision.value_gradient_hessian(pos-p)
            q+=g;qd+=H@(vel-v)
        cfg=b.gains
        vt=vel+saturation(cfg.k1*q,cfg.max_virtual_speed)
        dot=-directional(cfg.k1*q,cfg.k1*qd,cfg.max_virtual_speed)
        return (q,dot,vt),Error(b.role,tick,self.signature,tuple(float(w) for w in vt))

    def apply(self,tick,vals,expected,receipts,method='scoped'):
        b=self.book
        assert set(expected)==set(self.wire) and receipts.keys()<=expected.keys()
        missing=[]
        for j,signature in expected.items():
            got=receipts.get(j)
            if (got is None or got.publisher!=j or got.tick!=tick or
                (method=='scoped' and got.signature!=signature) or
                len(got.body)!=b.dimension or not np.isfinite(got.body).all()):
                missing.append(j)
        if missing:return np.zeros(b.dimension),tuple(sorted(missing))
        q,dot,vt=vals
        cfg=b.gains
        d=sum((saturation(cfg.k2*(vt-np.array(receipts[j].body)),cfg.max_edge_damping)
                for j in self.wire),start=np.zeros(b.dimension))
        return -d-saturation(cfg.k3*vt,cfg.max_local_damping)-q+dot,()
