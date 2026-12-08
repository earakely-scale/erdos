import ErdosSwarm

/-! # Root-import checks for the odd totient certificate behind `2^k · 509203` (Erdős #418) -/

namespace CheckErdos418TotientCheck

open ErdosSwarm.Erdos418

/-- The task statement, verbatim. -/
example : ∀ t : ℕ, Odd t → 2 * t - t.totient ≠ 2 * 509203 := two_mul_sub_totient_ne

-- Odd composite inputs: `2P - 1 = 5 · 203681`, the three odd near-misses of the search without
-- the small-divisor filter (`3 · 254601`, `65 · 12419`, `85 · 9607`), and a few small ones.
example : 2 * 1018405 - Nat.totient 1018405 ≠ 2 * 509203 := two_mul_sub_totient_ne _ (by decide)
example : 2 * 763803 - Nat.totient 763803 ≠ 2 * 509203 := two_mul_sub_totient_ne _ (by decide)
example : 2 * 807235 - Nat.totient 807235 ≠ 2 * 509203 := two_mul_sub_totient_ne _ (by decide)
example : 2 * 816595 - Nat.totient 816595 ≠ 2 * 509203 := two_mul_sub_totient_ne _ (by decide)
example : 2 * (3 * 5 * 7 * 11 * 13) - Nat.totient (3 * 5 * 7 * 11 * 13) ≠ 2 * 509203 :=
  two_mul_sub_totient_ne _ (by decide)
example : 2 * 509203 ^ 2 - Nat.totient (509203 ^ 2) ≠ 2 * 509203 :=
  two_mul_sub_totient_ne _ (by decide)

-- The ingredients.
example : Nat.Prime 509203 := prime_509203
example : dfs oddPrimes1010 1 1 = true := dfs_true
example : oddPrimes1010.length = 168 := by decide +kernel
example {q : ℕ} (hq : q < 1010) (hp : q.Prime) (h2 : q ≠ 2) : q ∈ oddPrimes1010 :=
  mem_oddPrimes1010 hq hp h2
example {t : ℕ} (ht : Odd t) (he : 2 * t - t.totient = 2 * 509203) : Squarefree t :=
  squarefree_of_two_mul_sub_totient_eq ht he
example (L : List ℕ) (hp : ∀ q ∈ L, q.Prime) (hs : L.Pairwise (· < ·)) :
    (L.prod).totient = (L.map (· - 1)).prod :=
  totient_prod_of_pairwise L hp hs

#print axioms two_mul_sub_totient_ne

end CheckErdos418TotientCheck
