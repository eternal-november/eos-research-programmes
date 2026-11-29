from ctypes import *
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys,json

HERE=Path(__file__).resolve().parent
def round_half_up(x):
    q=x+F(1,2)
    return q.numerator//q.denominator

def oracle(t,d,mask):
    cs=(1-t*t)/(1+t*t);sn=2*t/(1+t*t)
    a=F(1,10)
    return {str(i):(round_half_up(500*x*cs/(d-x*sn)),round_half_up(500*y/(d-x*sn))) for i,(x,y) in
            enumerate(product((-a,a),repeat=2)) if not (mask>0 and (mask & (1<<i)))}

def rendering(root):
    b=(root/'egl_depth.py').read_bytes()
    _,_,h=(HERE/"INPUTS.tsv").read_text().strip().split("\t")
    assert sha1(f'blob {len(b)}\x00'.encode()+b).hexdigest()==h
    sys.path.insert(0,str(root))
    from egl_depth import context,GL,symbol
    context();g=GL()
    clear=symbol(g.g,"glClearBufferfv",None,c_uint,c_int,POINTER(c_float))
    N=256
    p=g.program((HERE/"corners.vert").read_bytes(),(HERE/"corners.frag").read_bytes())
    tex=c_uint();g.GenTextures(1,byref(tex));g.BindTexture(0xde1,tex)
    g.TexImage2D(0xde1,0,0x8058,N,N,0,0x1908,0x1401,None)
    f=c_uint();g.GenFramebuffers(1,byref(f));g.BindFramebuffer(0x8d40,f)
    g.FramebufferTexture2D(0x8d40,0x8ce0,0xde1,tex,0)
    assert g.CheckFramebufferStatus(0x8d40)==0x8cd5
    g.UseProgram(p);g.Viewport(0,0,N,N)
    names={(255,0,0,255):"0",(0,255,0,255):"1",(0,0,255,255):"2",(255,255,0,255):"3"}
    out={}
    for t,d,m in [(F(0),5,-1),(F(9,100),5,-1),(F(0),1,-1),(F(9,100),1,-1),(F(0),1,8),(F(0),1,12)]:
        clear(0x1800,0,(c_float*4)(0,0,0,0))
        g.Uniform1f(g.GetUniformLocation(p,b"cameraDistance"),d)
        g.Uniform1f(g.GetUniformLocation(p,b"htan"),float(t))
        g.Uniform1i(g.GetUniformLocation(p,b"maskBit"),m)
        g.DrawArrays(0,0,4)
        a=(c_ubyte*(N*N*4))();g.ReadPixels(0,0,N,N,0x1908,0x1401,a);assert g.GetError()==0
        check={}
        for i in range(N*N):
            c=tuple(a[4*i:4*i+4])
            if c==(0,0,0,0):continue
            lab=names[c];assert lab not in check
            check[lab]=(i%N-128,i//N-128)
        assert check==oracle(t,d,m),(t,d,m,check,oracle(t,d,m))
        out[f"{t}:{d}:{m}"]=check
    print(json.dumps(out,sort_keys=True))
if __name__=="__main__":rendering(Path(sys.argv[1]).resolve())
