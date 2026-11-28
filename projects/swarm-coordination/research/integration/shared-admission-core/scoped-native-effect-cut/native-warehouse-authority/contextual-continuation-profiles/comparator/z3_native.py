"""Small actual Z3 C API binding; no bundled solver or network installation."""
import ctypes as C
from ctypes.util import find_library

lib=C.CDLL(find_library("z3") or "libz3.so.4")
P=C.c_void_p
S=C.c_char_p
U=C.c_uint
I=C.c_int

def fn(name, result, *args):
    f=getattr(lib,"Z3_"+name)
    f.restype=result
    f.argtypes=args
    return f

mkcfg=fn("mk_config",P)
delcfg=fn("del_config",None,P)
ctx_new=fn("mk_context",P,P)
ctx_del=fn("del_context",None,P)
version=fn("get_full_version",S)
mk_solver=fn("mk_solver",P,P)
inc=fn("solver_inc_ref",None,P,P)
dec=fn("solver_dec_ref",None,P,P)
load=fn("solver_from_string",None,P,P,S)
check=fn("solver_check",I,P,P)
check_under=fn("solver_check_assumptions",I,P,P,U,C.POINTER(P))
symbol=fn("mk_string_symbol",P,P,S)
bsort=fn("mk_bool_sort",P,P)
const=fn("mk_const",P,P,P,P)
reason=fn("solver_get_reason_unknown",S,P,P)
push=fn("solver_push",None,P,P)
pop=fn("solver_pop",None,P,P,U)

class Session:
    def __init__(self,text=""):
        cfg=mkcfg()
        self.c=ctx_new(cfg);delcfg(cfg)
        self.s=mk_solver(self.c);inc(self.c,self.s)
        if text:self.add(text)
        self.calls=0
    def add(self,text):
        load(self.c,self.s,text.encode())
    def plain(self):
        self.calls+=1
        status=check(self.c,self.s)
        assert status in (-1,1),reason(self.c,self.s)
        return status==1
    def at(self,tag):
        t=const(self.c,symbol(self.c,tag.encode()),bsort(self.c))
        self.calls+=1
        status=check_under(self.c,self.s,1,(P*1)(t))
        assert status in (-1,1),reason(self.c,self.s)
        return status==1
    def close(self):
        dec(self.c,self.s);ctx_del(self.c)
