"""Generate ErdosSwarm/Erdos779Small.lean: Erdős #779 for 1 ≤ n ≤ N with Pratt certificates.
Usage: python3 -I gen.py N > Erdos779Small.lean   (needs sympy; witness search is deterministic)"""
import sys, signal, sympy
N = int(sys.argv[1]); BASE = 10**7; TL = 4.0
class TO(Exception): pass
def h(*a): raise TO()
signal.signal(signal.SIGALRM, h)
def fac(m):
    signal.setitimer(signal.ITIMER_REAL, TL)
    try: return sympy.factorint(m)
    except TO: return None
    finally: signal.setitimer(signal.ITIMER_REAL, 0)
certs = {}   # q -> (a, [(r,e)])
def cert(q, acc):
    """Add certificates for prime q (and nested factors) to acc; False if some factorization timed out."""
    if q < BASE or q in certs or q in acc: return True
    f = fac(q - 1)
    if f is None: return False
    fl = sorted(f.items())
    for r, _ in fl:
        if not cert(r, acc): return False
    a = 2
    while not (pow(a, q - 1, q) == 1 and all(pow(a, (q - 1) // r, q) != 1 for r, _ in fl)): a += 1
    acc[q] = (a, fl)
    return True
primes = list(sympy.primerange(2, 5000))[:N + 1]
P = 1; table = []; wit = {}; order = []
for n in range(N + 1):
    P *= primes[n]; table.append(P)
    if n == 0: continue
    p = primes[n]
    while True:
        p = sympy.nextprime(p); assert p < P
        if not sympy.isprime(P + p): continue
        acc = {}
        if cert(P + p, acc):
            for q in sorted(acc): certs[q] = acc[q]; order.append(q)
            wit[n] = p; break
def nm(q): return f'prime_{q}'
out = []; w = out.append
w('import FormalConjectures.ErdosProblems.«779»')
w('import ErdosSwarm.PrimeCert\n')
w('/-!')
w(f'# Erdős Problem 779 for `1 ≤ n ≤ {N}`\n')
w('Deaconescu\'s conjecture (Erdős Problem 779): with `P = p₀ ⋯ pₙ` the product of the first `n + 1`')
w('primes, some prime `p` with `pₙ < p < P` makes `P + p` prime. This file proves it for')
w(f'`1 ≤ n ≤ {N}` (`erdos_779_le_{N}`), stated as the Formal Conjectures `erdos_779` with the extra')
w(f'hypothesis `n ≤ {N}`.\n')
w('For each `n` the witness `p` is the least prime above `pₙ` for which `P + p` is prime and')
w('`P + p - 1` factors quickly (it is the least prime with `P + p` prime for most `n`). Primes up to `10⁷`')
w('are checked by `norm_num`; larger ones, up to the 71-digit `P + p` at `n = 40`, by Pratt')
w('certificates (`ErdosSwarm.PrimeCert.prime_of_lucas`) whose factorizations were found offline by')
w('sympy. The values `nth Nat.Prime i` come from `Nat.nth_count` with `Nat.count` evaluated by')
w('`decide +kernel`.')
w('-/\n')
w('namespace ErdosSwarm.Erdos779Small\n')
w('open Finset Nat ErdosSwarm.PrimeCert\n')
for q in order:
    a, fl = certs[q]
    flt = ', '.join(f'({r}, {e})' for r, e in fl)
    parts = [nm(r) if r >= BASE else 'by norm_num' for r, _ in fl]
    pr = parts[0] if len(parts) == 1 else '⟨' + ', '.join(parts) + '⟩'
    w(f'private theorem {nm(q)} : Nat.Prime {q} :=')
    w(f'  prime_of_lucas {q} {a} [{flt}] (by norm_num) (by decide +kernel)')
    w(f'    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact {pr})')
    w('    (by decide +kernel) (by decide +kernel)')
w('')
w(f'/-- The first {N + 1} primes `p₀, …, p_{N}`. -/')
w(f'def firstPrimes : List ℕ := [{", ".join(map(str, primes))}]\n')
w(f'/-- `primorials.getD n 0 = p₀ ⋯ pₙ` for `n ≤ {N}`. -/')
w(f'def primorials : List ℕ := [{", ".join(map(str, table))}]\n')
w(f'/-- The witnesses `p` for `n = 1, …, {N}` (index `n - 1`). -/')
w(f'def witnesses : List ℕ := [{", ".join(str(wit[n]) for n in range(1, N + 1))}]\n')
w('theorem nth_prime_of_count {v i : ℕ} (hv : v.Prime) (hc : Nat.count Nat.Prime v = i) :')
w('    nth Nat.Prime i = v := hc ▸ Nat.nth_count hv\n')
w(f'theorem nth_prime_eq (i : ℕ) (hi : i ≤ {N}) : nth Nat.Prime i = firstPrimes.getD i 0 := by')
w('  interval_cases i')
for i, q in enumerate(primes):
    w(f'  · exact nth_prime_of_count (v := {q}) (by norm_num) (by decide +kernel)')
w('')
w(f'theorem primorials_eq : ∀ n ≤ {N}, ∏ i ∈ range (n + 1), firstPrimes.getD i 0 = primorials.getD n 0 := by')
w('  decide +kernel\n')
w(f'theorem prod_nth_prime_eq (n : ℕ) (hn : n ≤ {N}) :')
w('    ∏ i ∈ range (n + 1), nth Nat.Prime i = primorials.getD n 0 := by')
w('  rw [← primorials_eq n hn]')
w('  exact prod_congr rfl fun i hi => nth_prime_eq i (by simp at hi; omega)\n')
w(f'theorem witnesses_ok : ∀ n, 1 ≤ n → n ≤ {N} →')
w('    (witnesses.getD (n - 1) 0).Prime ∧ (primorials.getD n 0 + witnesses.getD (n - 1) 0).Prime ∧')
w('      firstPrimes.getD n 0 < witnesses.getD (n - 1) 0 ∧ witnesses.getD (n - 1) 0 < primorials.getD n 0 := by')
w('  intro n h1 hN')
w('  interval_cases n')
for n in range(1, N + 1):
    s = table[n] + wit[n]
    pf = '(by norm_num : Nat.Prime %d)' % s if s < BASE else '(%s : Nat.Prime %d)' % (nm(s), s)
    w(f'  · exact ⟨(by norm_num : Nat.Prime {wit[n]}), {pf}, by decide, by decide⟩')
w('')
w(f'/-- **Erdős Problem 779 for `1 ≤ n ≤ {N}`**: the Formal Conjectures statement `erdos_779` with the')
w(f'extra hypothesis `n ≤ {N}`. -/')
w(f'theorem erdos_779_le_{N} (n : ℕ) (hn : n ≥ 1) (hN : n ≤ {N}) :')
w('    let P := ∏ i ∈ range (n + 1), nth Nat.Prime i')
w('    ∃ p, p.Prime ∧ (P + p).Prime ∧ nth Nat.Prime n < p ∧ p < P := by')
w('  intro P')
w('  have hP : P = primorials.getD n 0 := prod_nth_prime_eq n hN')
w('  obtain ⟨h1, h2, h3, h4⟩ := witnesses_ok n hn hN')
w('  refine ⟨_, h1, ?_, ?_, ?_⟩')
w('  · rw [hP]; exact h2')
w('  · rw [nth_prime_eq n (by omega)]; exact h3')
w('  · rw [hP]; exact h4\n')
w('end ErdosSwarm.Erdos779Small')
print('\n'.join(out))
print(f'-- certs: {len(order)}', file=sys.stderr)
