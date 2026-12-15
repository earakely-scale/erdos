"""Regenerate the certificates in ErdosSwarm/Erdos308Small.lean (Erdős #308 all_N, N ≤ NMAX).
The hand-written preamble (docstring, nat_sum_eq, step, le_of_subset) is read from the module itself,
up to the first generated theorem; everything after it is generated here.
Usage (from the repo root):
  python3 -I experiments/erdos308/small/gen.py 59 ErdosSwarm/Erdos308Small.lean | diff - ErdosSwarm/Erdos308Small.lean"""
import sys
from fractions import Fraction as F
from math import lcm, floor
from itertools import combinations
def primes(n): return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**.5)+1))]
def prune(N):
    D = list(range(1,N+1)); steps=[]
    changed=True
    while changed:
        changed=False
        L = lcm(*D)
        for p in primes(N):
            if L % p: continue
            G = [n for n in D if (L//n) % p]
            allowed=set()
            for r in range(1,len(G)+1):
                for S in combinations(G,r):
                    if sum(L//n for n in S) % p == 0: allowed |= set(S)
            rem = [n for n in G if n not in allowed]
            if rem:
                D = [n for n in D if n not in rem]; steps.append((p, L, list(D))); changed=True; break
    return D, steps
def witnesses(D, kmax):
    L = lcm(*D); best={0:()}
    for n in sorted(D, reverse=True):
        c=L//n; new={}
        for s,S in best.items():
            t=s+c
            if t<=kmax*L and t not in best and t not in new: new[t]=S+(n,)
        best.update(new)
    return {k: best.get(k*L) for k in range(1,kmax+1)}
fs = lambda xs: '({' + ', '.join(map(str, sorted(xs))) + '} : Finset ℕ)'
NMAX = int(sys.argv[1])
core = open(sys.argv[2]).read()
head = core[:core.index('/-- For `N = 1`')]
tail = '\n'
out = [head[:-1]]
table = []
lastW = {}
for N in range(1, NMAX+1):
    D, steps = prune(N)
    s = sum(F(1,n) for n in D); m = floor(s)
    W = witnesses(D, m) if N <= 45 else {k: lastW[k] for k in range(1, m+1)}
    lastW = W
    assert all(W[k] is not None for k in range(1, m+1)), N
    for k in range(1,m+1): assert sum(F(1,n) for n in W[k]) == k
    assert s < m+1
    table.append((N, m))
    out.append(f'/-- For `N = {N}` the representable integers are exactly `1, …, {m}`. -/')
    out.append(f'theorem representable_{N} : Erdos308.representable {N} = Set.Icc 1 {m} := by')
    out.append('  ext k')
    out.append('  simp only [Erdos308.representable, Erdos308.IsRepresentable, Set.mem_ofPred_eq, Set.mem_Icc]')
    out.append('  constructor')
    out.append('  · rintro ⟨hk, A, h0, hs⟩')
    out.append('    refine ⟨hk, ?_⟩')
    prev = 'h0'; prevD = f'(Finset.Icc 1 {N} : Finset ℕ)'
    for i,(p,L,Dn) in enumerate(steps, 1):
        out.append(f'    have h{i} : A ⊆ {fs(Dn)} :=')
        out.append(f'      step (D := {prevD}) {L} {p} (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
        out.append(f'        (by decide +kernel) {prev} hs')
        prev = f'h{i}'; prevD = fs(Dn)
    out.append(f'    have hb := le_of_subset {prev} hs')
    out.append(f'    have hD : ∑ n ∈ {prevD}, (1 : ℚ) / n < {m} + 1 := by decide +kernel')
    out.append(f'    have hlt : (k : ℚ) < ({m} : ℕ) + 1 := by push_cast; linarith')
    out.append(f'    exact Nat.lt_succ_iff.1 (by exact_mod_cast hlt)')
    out.append('  · rintro ⟨hk, hkm⟩')
    out.append('    refine ⟨hk, ?_⟩')
    if m == 1:
        out.append('    obtain rfl : k = 1 := by omega')
        out.append(f'    exact ⟨{fs(W[1])}, by decide +kernel, by decide +kernel⟩')
    else:
        out.append('    interval_cases k')
        for k in range(1, m+1):
            out.append(f'    · exact ⟨{fs(W[k])}, by decide +kernel, by decide +kernel⟩')
    out.append('')
out.append(f'/-- Erdős #308 `variants.all_N` for `1 ≤ N ≤ {NMAX}`: the representable integers form an\ninterval `1, …, m`. -/')
out.append(f'theorem erdos_308_all_N_le_{NMAX} :\n    ∀ N ≥ 1, N ≤ {NMAX} → ∃ m, Erdos308.representable N = Set.Icc 1 m := by')
out.append('  intro N h1 h2')
out.append('  interval_cases N')
for N,m in table:
    out.append(f'  · exact ⟨{m}, representable_{N}⟩')
out.append('')
out.append('end ErdosSwarm.Erdos308Small' + tail)
print('\n'.join(out))
print('-- table', table, file=sys.stderr)
