"""Exact recipient-view equivalence against arbitrary safe linear peers."""
from itertools import combinations

def spaces(n):
    def span(xs):
        s={0}
        for x in xs:
            s |= {a ^ x for a in s}
        return frozenset(s)
    return sorted({span(xs) for k in range(n+1)
                  for xs in combinations(range(1, 1<<n),k)},
                  key=lambda a:(len(a),sorted(a)))

def audit(k):
    s=1<<k
    lawful=[w for w in spaces(k+1) if s not in w]
    probes=[q+b*s for q in range(1,s) for b in range(2)]
    # This observes only whether the designated shared audience remains
    # private after adding that one permitted exact output.
    signatures={tuple(any((a^p)==s for a in w) for p in probes) for w in lawful}
    assert len(signatures)==len(lawful)
    return len(lawful)

if __name__=="__main__":
    x=[audit(k) for k in range(4)]
    assert x==[1,3,11,51]
    print(x)
