import ErdosSwarm.Erdos530Marginal.Defs

/-!
# Bernoulli thinning for the squared-marginal plan (brief L1c)

Erdős #530, plan `ℓ(N) < (41/50)√N` (`PLAN.md`, brief L1c). A Bernoulli(`c`) subset of a
Bernoulli(`a`) subset of `U` is a Bernoulli(`ac`) subset of `U`: `bern_thin` states this for
the finite sums `bern` of `Defs.lean`, with no hypotheses on `a` and `c` (it is a polynomial
identity). Proof: swap the double sum, so each `S ⊆ U` collects its supersets `T = S ∪ R` with
`R ⊆ U \ S`; factor out `(ac)^|S|` and apply the binomial theorem
(`Finset.sum_pow_mul_eq_add_pow`), since `a(1 − c) + (1 − a) = 1 − ac`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset

noncomputable section

/-- The weight of the supersets `T = S ∪ R` (`R ⊆ U \ S`) of a fixed `S ⊆ U`: summing the
two-stage weights over them gives the one-stage weight of `S` at retention `a c`. -/
theorem sum_supersets_weight (U S : Finset ℕ) (hS : S ⊆ U) (a c x : ℝ) :
    ∑ T ∈ U.powerset.filter (S ⊆ ·),
        a ^ T.card * (1 - a) ^ (U.card - T.card) * (c ^ S.card * (1 - c) ^ (T.card - S.card) * x) =
      (a * c) ^ S.card * (1 - a * c) ^ (U.card - S.card) * x := by
  have key : ∑ T ∈ U.powerset.filter (S ⊆ ·),
        a ^ T.card * (1 - a) ^ (U.card - T.card) * (c ^ S.card * (1 - c) ^ (T.card - S.card) * x) =
      ∑ R ∈ (U \ S).powerset, (a * c) ^ S.card * x *
        ((a * (1 - c)) ^ R.card * (1 - a) ^ ((U \ S).card - R.card)) := by
    symm
    refine Finset.sum_nbij' (fun R => S ∪ R) (fun T => T \ S) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      simp only [mem_powerset, mem_filter] at hR ⊢
      exact ⟨union_subset hS (hR.trans sdiff_subset), subset_union_left⟩
    · intro T hT
      simp only [mem_powerset, mem_filter] at hT ⊢
      exact sdiff_subset_sdiff hT.1 le_rfl
    · intro R hR
      simp only [mem_powerset] at hR
      have hd : Disjoint R S := disjoint_of_subset_left hR sdiff_disjoint
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd]
    · intro T hT
      simp only [mem_powerset, mem_filter] at hT
      exact union_sdiff_of_subset hT.2
    · intro R hR
      simp only [mem_powerset] at hR
      have hd : Disjoint S R := (disjoint_of_subset_left hR sdiff_disjoint).symm
      have hUS : (U \ S).card = U.card - S.card := card_sdiff_of_subset hS
      have hRle : R.card ≤ (U \ S).card := card_le_card hR
      rw [card_union_of_disjoint hd, hUS,
        show U.card - (S.card + R.card) = U.card - S.card - R.card by omega,
        show S.card + R.card - S.card = R.card by omega, mul_pow, mul_pow, pow_add]
      ring
  rw [key, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, card_sdiff_of_subset hS,
    show a * (1 - c) + (1 - a) = 1 - a * c by ring]
  ring

/-- L1c. Thinning: a Bernoulli(`c`) subset of a Bernoulli(`a`) subset is Bernoulli(`ac`). -/
theorem bern_thin (U : Finset ℕ) {a c : ℝ} (f : Finset ℕ → ℝ) :
    bern U (a * c) f = bern U a (fun T => bern T c f) := by
  unfold bern
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := U.powerset) (s' := fun S => U.powerset.filter (S ⊆ ·))]
  · refine Finset.sum_congr rfl fun S hS => ?_
    exact (sum_supersets_weight U S (mem_powerset.mp hS) a c (f S)).symm
  · intro T S
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h, h.2.trans h.1⟩, fun h => h.1⟩

end

end ErdosSwarm.Erdos530Marginal
