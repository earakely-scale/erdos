import Mathlib
import FormalConjectures.ErdosProblems.«1074»
import ErdosSwarm.Erdos1074EHS

/-!
# Erdős #1074: the first six Pillai primes are 23, 29, 59, 61, 67, 71

FC's `Erdos1074.PillaiPrimes` is the set of primes `p` with some `m ≥ 1`, `p ≢ 1 (mod m)` and
`p ∣ m! + 1`. This file proves FC's `erdos_1074.variants.PillaiPrimes_init`:
`nth PillaiPrimes '' Icc 0 5 = {23, 29, 59, 61, 67, 71}` (`pillaiPrimes_init`).

Proof. A prime divisor of `m! + 1` exceeds `m` (`lt_of_dvd_factorial_add_one`), so the witness
`m` can be taken below `p`. For `p < 72` that leaves a finite check, done by `decide +kernel`
(`mem_pillaiPrimes_iff_of_lt`). Counting below each of the six primes then gives
`count PillaiPrimes p = 0, …, 5`, and `Nat.nth_count` turns the counts into the values of `nth`.

Everything here is checked by Lean, on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

open Erdos1074

namespace ErdosSwarm.Erdos1074

open scoped Nat

/-- The finite form of Pillai membership: the witness `m` lies below `p`. -/
theorem mem_pillaiPrimes_iff_bounded (p : ℕ) :
    p ∈ PillaiPrimes ↔
      p.Prime ∧ ∃ m < p, 1 ≤ m ∧ p % m ≠ 1 % m ∧ (m ! + 1) % p = 0 := by
  constructor
  · rintro ⟨hp, m, hm1, hmod, hdvd⟩
    exact ⟨hp, m, lt_of_dvd_factorial_add_one hp hdvd, hm1, hmod, Nat.mod_eq_zero_of_dvd hdvd⟩
  · rintro ⟨hp, m, -, hm1, hmod, hdvd⟩
    exact ⟨hp, m, hm1, hmod, Nat.dvd_of_mod_eq_zero hdvd⟩

/-- Below `72`, the Pillai primes are exactly `23, 29, 59, 61, 67, 71`. -/
theorem mem_pillaiPrimes_iff_of_lt {p : ℕ} (hp : p < 72) :
    p ∈ PillaiPrimes ↔ p ∈ ({23, 29, 59, 61, 67, 71} : Finset ℕ) := by
  rw [mem_pillaiPrimes_iff_bounded]
  revert p
  decide +kernel

/-- If `p < 72` is one of the six primes and `i` of the six lie below `p`, then `p` is the
`i`-th Pillai prime (indexed from `0`). -/
theorem nth_pillaiPrimes_eq {p i : ℕ} (hp : p < 72)
    (hpS : p ∈ ({23, 29, 59, 61, 67, 71} : Finset ℕ))
    (hi : ((Finset.range p).filter (· ∈ ({23, 29, 59, 61, 67, 71} : Finset ℕ))).card = i) :
    Nat.nth PillaiPrimes i = p := by
  have : DecidablePred (· ∈ PillaiPrimes) := Classical.decPred _
  have hcount : Nat.count (· ∈ PillaiPrimes) p = i := by
    rw [Nat.count_eq_card_filter_range, ← hi]
    congr 1
    refine Finset.filter_congr fun x hx => mem_pillaiPrimes_iff_of_lt ?_
    rw [Finset.mem_range] at hx
    omega
  rw [← hcount]
  exact Nat.nth_count (p := (· ∈ PillaiPrimes)) ((mem_pillaiPrimes_iff_of_lt hp).2 hpS)

/-- FC's `Erdos1074.erdos_1074.variants.PillaiPrimes_init`: the Pillai primes begin
`23, 29, 59, 61, 67, 71`. -/
theorem pillaiPrimes_init : type_of% @_root_.Erdos1074.erdos_1074.variants.PillaiPrimes_init := by
  have hI : Set.Icc 0 5 = ({0, 1, 2, 3, 4, 5} : Set ℕ) := by
    ext n
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hI]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rw [nth_pillaiPrimes_eq (p := 23) (by norm_num) (by decide) (by decide),
    nth_pillaiPrimes_eq (p := 29) (by norm_num) (by decide) (by decide),
    nth_pillaiPrimes_eq (p := 59) (by norm_num) (by decide) (by decide),
    nth_pillaiPrimes_eq (p := 61) (by norm_num) (by decide) (by decide),
    nth_pillaiPrimes_eq (p := 67) (by norm_num) (by decide) (by decide),
    nth_pillaiPrimes_eq (p := 71) (by norm_num) (by decide) (by decide)]

end ErdosSwarm.Erdos1074
