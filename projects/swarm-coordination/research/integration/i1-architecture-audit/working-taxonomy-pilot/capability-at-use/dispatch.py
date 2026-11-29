import hashlib,sys,subprocess,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=Path(sys.argv[1]).resolve()

def input_blob(file,sha):
    b=(ROOT/file).read_bytes()
    assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==sha
    return b.decode()

def main():
    fixed=input_blob("effect-original/fixture.cc","3abc893ef57c6145951bbb65d4ad7039763ce747")
    p=input_blob("effect-raw/Physics.cc","7be8b1cd2067be679f9f27a2d689728d51055214")
    w=input_blob("effect-raw/ApplyJointForce.cc","c454ca5458bd5d6334de28e10ccd2ea41884ccac")
    lic=lambda x:x[:x.index("*/")+2]+"\n"
    writer=lic(w)+w[w.index("void ApplyJointForce::PreUpdate("):w.index("IGNITION_ADD_PLUGIN(ApplyJointForce,")]
    start=p.index("        auto posReset = _ecm.Component<components::JointPositionReset>")
    end=p.index("\n      });\n\n  // Link wrenches",start)
    select=lic(p)+p[start:end]+"\n"
    def clean(c):
        i=p.index(f"  _ecm.Each<components::{c}>",p.index("  // Clear pending commands"))
        return p[i:p.index("      });",i)+len("      });")]+"\n"
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for n,c in {"force_writer.inc":writer,"physics_choice.inc":select,
           "physics_clean.inc":lic(p)+clean("JointForceCmd")+clean("JointVelocityCmd"),
           "observation.cpp":fixed[:fixed.index("\nint main(")]+(HERE/"dispatch_main.inc").read_text()}.items():
            (t/n).write_text(c)
        subprocess.run(["g++","-std=c++17","-O2","-Wall","-Wextra","-Werror","-pthread",
                        str(t/"observation.cpp"),"-o",str(t/"probe")],check=True)
        out=subprocess.run([str(t/"probe")],check=True,input=sys.stdin.read(),capture_output=True,text=True)
        print(out.stdout,end="")
if __name__=="__main__":main()
