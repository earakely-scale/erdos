# Erdős #49, `primes_maximal`, for 2 ≤ N ≤ 1000

FC `erdos_49.variants.primes_maximal` (research open) asks whether `f N = π N` for every
`N ≥ 2`. Here `f N` is the largest size of a set `A ⊆ {1, …, N}` on which Euler's φ is strictly
increasing. `ErdosSwarm/Erdos49Small.lean` proves `primes_maximal_le`, which is the FC statement with
the extra hypothesis `N ≤ 1000`.

**Lean-checked** (axioms propext, Classical.choice, Quot.sound; no sorry or native_decide):
- `lower`, for every N: the primes ≤ N form a valid A, since φ p = p − 1.
- `upper`, for every N with 2 ≤ N ≤ B, given any certificate that passes `certOK B`.
  Write the certificate as piles (p, l). Each l is strictly increasing with φ non-increasing along it.
  Each p is prime with p ≤ max a 2 for every a ∈ l. The p's are strictly increasing, and every
  1 ≤ n ≤ B lies in a pile. A strictly φ-increasing A meets each pile at most once. So
  a ↦ (the p of a's pile) is injective on A, and its values are primes ≤ N.
- `cert_ok` proves `certOK 1000 cert = true`. The kernel checks the piles using Euler’s product
  over the distinct prime divisors for φ and the least prime factor for primality. To check
  coverage, each entry `x` contributes a bit at position `x`. The kernel checks bits 1 through
  1000 in the union of the pile masks. The bitwise OR law identifies each bit with membership
  in at least one pile. Both finite checks use `decide +kernel`.

**Certificate.** `cert` comes from patience sorting of φ(1), …, φ(1000), with 168 piles, the
longest of 24 elements. Python shows the pile count after step n is π(n) for every 2 ≤ n ≤ 10⁵.
So the piles are created exactly at the primes, plus pile 0, which starts [1, 2]. That makes
f(N) = π(N) for N ≤ 10⁵ a **computation only** result; it is not Lean-checked beyond 1000.

**Stdlib check:** `python3 -I experiments/erdos49/small/check.py ErdosSwarm/Erdos49Small.lean`.
It reads B and `cert` from the Lean file. With separate code (φ from the factorisation), it re-checks
every `certOK` condition and recomputes f(N) = π(N) for 2 ≤ N ≤ B by an independent LIS. It
prints ALL PASS. It checks with `assert` and refuses to run under `python3 -O`.

The fixture `CheckSmall.lean` restates the FC body token for token (rfl against `type_of%`),
applies the theorem at N = 1000 and N = 10 (f 10 = 4) and pins the axioms.
