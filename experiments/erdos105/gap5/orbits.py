# Orbit check for the symmetry reduction in search.c (mode 1): the 24 signed coordinate permutations act on
# projective points; count the orbits of the raw (NOSYM=1) solutions and check that the reduced run keeps
# exactly one set per orbit.  Usage: python3 orbits.py RAW.log REDUCED.log
import sys, re, itertools
def norm(v):
    for c in v:
        if c: return tuple(-x for x in v) if c < 0 else tuple(v)
def sets(path):
    return [frozenset(norm(tuple(map(int, t.split(',')))) for t in re.findall(r'\(([-\d,]+)\)', ln))
            for ln in open(path) if ln.startswith('FOUND:')]
G = [(p, s) for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=3)]
def act(g, v):
    p, s = g
    return norm(tuple(v[p[c]] * s[c] for c in range(3)))
def key(S):
    return min(tuple(sorted(act(g, v) for v in S)) for g in G)
raw, red = sets(sys.argv[1]), sets(sys.argv[2])
orbits = {}
for S in raw: orbits.setdefault(key(S), []).append(S)
rk = [key(S) for S in red]
print("raw solutions", len(raw), "distinct", len(set(raw)))
print("orbits", len(orbits), "sizes", sorted(len(v) for v in orbits.values()))
print("reduced solutions", len(red), "distinct orbits among them", len(set(rk)))
ok = len(set(raw)) == len(raw) and set(rk) == set(orbits) and len(rk) == len(set(rk))
# every image of a raw solution is again a raw solution (the raw run is closed under the group)
closed = all(frozenset(act(g, v) for v in S) in set(raw) for S in raw for g in G)
print("raw set closed under the group:", closed)
print("OK" if ok and closed else "MISMATCH")
