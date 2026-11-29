from pathlib import Path
import sys
root=Path(sys.argv[1])
p=root/"chain"/"comparison.py"
s=p.read_text()
assert s.count('variant!="relay-lost"')==1
assert s.count('if variant=="revoke-at-commit":set_grant(db,successor)')==1
assert s.count('def main():')==1
s=s.replace('variant!="relay-lost"', 'variant not in ("relay-lost","relay-and-revoke")')
s=s.replace('if variant=="revoke-at-commit":set_grant(db,successor)',
            'if variant in ("revoke-at-commit","relay-and-revoke"):set_grant(db,successor)')
s=s[:s.index('def main():')]
p.with_name('masking.py').write_text(s+'''
def main():
    tape=[]
    with TemporaryDirectory() as d:
        p=Path(d)
        prepared=p/"model"
        prepared.mkdir()
        rows,obs,roots=k.native_rows(prepared)
        initial=frozenset(k.Atom(n) for context,n in roots.items() if not context[2])
        bridge=k.Bridge(k.KeyedGame(rows,obs,0))
        assert bridge.rank(initial,2)==2
        for j,(side,original,relay,retire) in enumerate(product(k.SIDE,k.TYPE,(0,1),(0,1))):
            world=(side,original,False)
            variant={(0,0):"stay",(0,1):"revoke-at-commit",
                     (1,0):"relay-lost",(1,1):"relay-and-revoke"}[relay,retire]
            got=[]
            for arm in ("common","direct","established"):
                one=p/f"{j}-{arm}"
                one.mkdir()
                got.append(execute(one,world,variant,bridge,initial,obs,arm))
            assert got[0]==got[1]==got[2]
            tape.append(got[0])
    Path(entry[9]).write_text(json.dumps(tape)+"\\n")

if __name__=="__main__":
    main()
''')
