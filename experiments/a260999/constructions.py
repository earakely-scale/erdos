"""Compare the table with the moduli of the classical constructions.
Singer: n=q^2+q+1 -> q+1; Bose: n=q^2-1 -> q; Ruzsa: n=p^2-p -> p-1
(q prime power, p prime).  Only the sizes are compared (the constructions
themselves are not rebuilt here).  python3 constructions.py LOG..."""
import sys, re
def is_pp(q):
    if q < 2: return False
    p = next(d for d in range(2, q + 1) if q % d == 0)
    while q % p == 0: q //= p
    return q == 1
rows = {}
for fn in sys.argv[1:]:
    for line in open(fn):
        m = re.match(r"(\d+) (\d+) ", line)
        if m: rows[int(m.group(1))] = int(m.group(2))
for q in range(2, 40):
    for name, n, k, ok in (("Singer", q*q+q+1, q+1, is_pp(q)), ("Bose", q*q-1, q, is_pp(q)),
                           ("Ruzsa", q*q-q, q-1, is_pp(q) and all(q % d for d in range(2, q)))):
        if ok and n in rows:
            print(f"{name:6s} n={n:4d} construction={k:3d} table={rows[n]:3d}" + ("" if rows[n] == k else "  DIFFERENT"))
