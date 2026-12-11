import Mathlib
import FormalConjectures.ErdosProblems.«649»
import ErdosSwarm.Erdos368Stormer

/-!
# Erdős #649: finitely many `n` with `P(n) = p` and `P(n + 1) = q`

FC `Erdos649.erdos_649.variants.finite`: for fixed `p, q` the set of `n` with
`Nat.maxPrimeFac n = p` and `Nat.maxPrimeFac (n + 1) = q` is finite. For `n ≥ 1` the
largest prime factor of `n(n+1)` is `max (P n) (P (n + 1))` (`Nat.maxPrimeFac_mul`), so
every such `n ≥ 1` has `F n ≤ max p q`, where `F` is FC #368's `Erdos368.F`. Pólya's theorem
`F n → ∞` (`ErdosSwarm.Erdos368Stormer.tendsto_F`) leaves only finitely many of them.
-/

namespace ErdosSwarm.Erdos649Finite

/-- For `n ≥ 1`, FC #368's `F n` (the largest prime factor of `n(n+1)`) is the larger of the
largest prime factors of `n` and `n + 1`. -/
theorem F_eq_max {n : ℕ} (hn : n ≠ 0) :
    Erdos368.F n = max n.maxPrimeFac (n + 1).maxPrimeFac :=
  Nat.maxPrimeFac_mul hn n.succ_ne_zero

/-- **Erdős #649, finite.** For all `p, q`, only finitely many `n` have `P(n) = p` and
`P(n + 1) = q`. -/
theorem finite (p q : ℕ) :
    {n : ℕ | n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q}.Finite := by
  have h := Filter.tendsto_atTop.1 Erdos368Stormer.tendsto_F (max p q + 1)
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at h
  refine (h.union (Set.finite_singleton 0)).subset ?_
  rintro n ⟨hp, hq⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inr rfl
  refine Or.inl (not_le.2 ?_)
  rw [F_eq_max hn.ne', hp, hq]
  omega

end ErdosSwarm.Erdos649Finite
