"""Independent check of the witnesses in ErdosSwarm/Erdos779Small.lean (needs sympy).
Usage: python3 -I check.py ErdosSwarm/Erdos779Small.lean
Reads `firstPrimes`, `primorials` and `witnesses` from the Lean file and checks, for every n,
that p is prime, P + p is prime and p_n < p < P, with p_n and P recomputed here. It also reports
whether p is the least prime above p_n with P + p prime, and checks every Pratt certificate
(prime_of_lucas q a [(r, e), ...]): the factorization of q - 1, the Lucas conditions and the
primality of each factor r (sympy)."""
import re, sys, sympy
src = open(sys.argv[1], encoding='utf-8').read()
def lst(name):
    m = re.search(r'def ' + name + r' : List ℕ := \[([0-9, ]*)\]', src)
    return [int(x) for x in m.group(1).split(',')]
fp, prim, wit = lst('firstPrimes'), lst('primorials'), lst('witnesses')
N = len(fp) - 1
assert fp == list(sympy.primerange(2, fp[-1] + 1)), 'firstPrimes'
P = 1
for n in range(N + 1):
    P *= fp[n]
    assert prim[n] == P, f'primorial {n}'
assert len(wit) == N
notleast = []
for n in range(1, N + 1):
    p, P = wit[n - 1], prim[n]
    assert sympy.isprime(p) and sympy.isprime(P + p) and fp[n] < p < P, f'witness {n}'
    q = sympy.nextprime(fp[n])
    while not sympy.isprime(P + q): q = sympy.nextprime(q)
    if q != p: notleast.append((n, q, p))
ncert = 0
for q, a, fl in re.findall(r'prime_of_lucas (\d+) (\d+) \[([^\]]*)\]', src):
    q, a = int(q), int(a)
    fl = [(int(r), int(e)) for r, e in re.findall(r'\((\d+), (\d+)\)', fl)]
    prod = 1
    for r, e in fl: prod *= r ** e
    assert prod == q - 1 and all(sympy.isprime(r) for r, _ in fl), f'cert {q}'
    assert pow(a, q - 1, q) == 1 and all(pow(a, (q - 1) // r, q) != 1 for r, _ in fl), f'lucas {q}'
    ncert += 1
print(f'n = 1..{N}: all witnesses OK; {ncert} Pratt certificates OK')
print(f'p is the least prime above p_n with P + p prime except at n, least, used = {notleast}')
print('ALL PASS')
