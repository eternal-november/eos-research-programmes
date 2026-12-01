"""Use the same admitted-prefix restart on the pinned brake endpoint."""
from contextlib import contextmanager
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
import sys
from session import Session
from episode import serialized

class Durable:
    def __init__(self,image,unused):
        self.image=image

    def __enter__(self):
        self.tmp=TemporaryDirectory(); p=Path(self.tmp.name)
        for file in ("episode.py","serve_image.py"):
            copyfile(Path(__file__).resolve().parent.parent/file,p/file)
        def spawn():
            return Popen([sys.executable,"-B","serve_image.py"],cwd=p,env={},
                         stdin=PIPE,stdout=PIPE,text=True,bufsize=1)
        self.port=Session(p/"session.db",spawn)
        assert self.port.rpc([serialized(self.image.scope,self.image.nodes).decode(),self.image.digest])==["ready"]
        self.reconstructed=None
        return self

    def __exit__(self,*err):
        self.port.close();self.tmp.cleanup()

    def action(self,cut):
        if self.reconstructed is not None:
            old,self.reconstructed=self.reconstructed,None
            assert old[0]==cut
            return old[1]
        tag,choice=self.port.rpc(["select",cut])
        assert tag=="accepted"
        self.last=(cut,choice)
        return choice

    def cross(self,cut,view):
        assert self.port.rpc(["observe",cut,view])==["accepted",None]

    def prepare(self,claim):
        k,a=self.last
        assert (k,a)==(1,1)
        self.claim=claim
        self.port.arm(self.image.digest,k,a,claim)

    def restart(self):
        k,a=self.last
        self.port.restart(self.image.digest,k,self.claim,a)
        self.reconstructed=(k,a)

    def settled(self,claim,result):
        assert claim==self.claim and self.reconstructed is None
        self.port.resolution(claim,result)
