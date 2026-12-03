import ctypes as C
import ctypes.util
import json
import re
import sys

def signature(lib, symbol, result, *inputs):
    fn = getattr(lib, symbol)
    fn.restype = result
    fn.argtypes = inputs
    return fn

# Thin process adapter for this project's generated SMT-LIB, not a shell.
data = json.load(sys.stdin)
wanted = data["wanted"]
assert all(re.fullmatch(r"[ad]_[0-9_]+", v) for v in wanted)
path = ctypes.util.find_library("z3")
if path is None:
    print(json.dumps({"status": "solver-unavailable"}))
    sys.exit(0)

lib = C.CDLL(path)
P, S = C.c_void_p, C.c_char_p
config = signature(lib, "Z3_mk_config", P)()
ctx = signature(lib, "Z3_mk_context", P, P)(config)
signature(lib, "Z3_del_config", None, P)(config)
evaluate = signature(lib, "Z3_eval_smtlib2_string", S, P, S)
try:
    response = evaluate(ctx, (data["smt"] + "\n(check-sat)").encode()).decode().strip()
    result = {"status": response}
    if response == "sat":
        raw = evaluate(ctx, ("(get-value (" + " ".join(wanted) + "))").encode()).decode()
        result["values"] = {name: int(value) for name, value in re.findall(r"\(([ad]_[0-9_]+) ([0-9]+)\)", raw)}
        assert set(wanted) == set(result["values"])
    print(json.dumps(result))
finally:
    signature(lib, "Z3_del_context", None, P)(ctx)
