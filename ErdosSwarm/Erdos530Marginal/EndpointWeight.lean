import ErdosSwarm.Erdos530Marginal.Defs
import ErdosSwarm.Erdos530Gap93.GroupWindow

/-!
# Endpoint weights for the marginal window in Erdős #530

At a positive distance represented inside an independent seed, the matching retains no
cross incidences. At every other distance it retains at most two. Summing over the chosen
distances gives equation (6) of `experiments/erdos530/upper-push/NOTES.md`. Each discarded
incidence has exactly one endpoint in the seed.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap94 (Matched)
open ErdosSwarm.Erdos530Gap96 (diffCount)
open ErdosSwarm.Erdos530Gap93 (excess)
open ErdosSwarm.Erdos530Gap93.GroupWindowProof (card_dist_eq dist_ne fiber_card_le_two)
open scoped Classical

noncomputable section

/-- The endpoint weight of a distance set `A₀`: `w_v = #{z ∈ U : |z − v| ∈ A₀}`. -/
def endW (U A₀ : Finset ℕ) (v : ℕ) : ℕ := (U.filter fun z => Nat.dist z v ∈ A₀).card

/-- The terminal hypotheses of Lemma 2: every independent seed has excess at most `V`, and
packing discards at most `D` incidences (Gap93 `IncidencePacking` with `FinalRules`). -/
def TerminalPacking (M : ℕ) (G : SimpleGraph ℕ) (U : Finset ℕ) (V D : ℝ) : Prop :=
  ∀ S ⊆ U, G.IsIndepSet (S : Set ℕ) → excess M S ≤ V ∧
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S (U \ S) A g ∧
      ((((U \ S) ×ˢ S) \ A).card : ℝ) ≤ D

private theorem retained_at_dist {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hm : Matched S B A g) {d : ℕ} (hd : 0 < d) :
    (((S ×ˢ S) ∪ A).filter fun p => Nat.dist p.1 p.2 = d).card ≤ 2 + 2 * (diffCount S d - 1) := by
  rw [filter_union]
  by_cases h : ((S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d) = ∅
  · rw [h, empty_union]
    exact (fiber_card_le_two hm d).trans (Nat.le_add_right ..)
  · obtain ⟨⟨x, y⟩, hxy⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨hxy, hdist⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hempty : (A.filter fun p => Nat.dist p.1 p.2 = d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      exact dist_ne hm hp hx hy (hdist.trans hpd.symm)
    rw [hempty, union_empty, card_dist_eq S hd]
    omega

private theorem seed_endpoint_count {M : ℕ} {U S A₀ : Finset ℕ} {A : Finset (ℕ × ℕ)}
    {g : ℕ → Bool × ℤ} (hS : S ⊆ U) (hSM : S ⊆ host M) (hpos : ∀ d ∈ A₀, 0 < d)
    (hm : Matched S (U \ S) A g) :
    ∑ v ∈ S, endW U A₀ v ≤ 2 * A₀.card + 2 * ∑ d ∈ Icc 1 M, (diffCount S d - 1) +
      (((U \ S) ×ˢ S) \ A).card := by
  let dist (p : ℕ × ℕ) := Nat.dist p.1 p.2
  let dropped := ((U \ S) ×ˢ S) \ A
  have hsplit : U ×ˢ S = ((S ×ˢ S) ∪ A) ∪ dropped := by
    rw [union_assoc, union_sdiff_of_subset hm.1, ← union_product, union_sdiff_of_subset hS]
  have hcount : ∑ v ∈ S, endW U A₀ v =
      ((U ×ˢ S).filter fun p => dist p ∈ A₀).card := by
    simp only [endW, card_filter, sum_product, dist]
    rw [sum_comm]
  have hgood : ∑ d ∈ A₀, (((S ×ˢ S) ∪ A).filter fun p => dist p = d).card ≤
      ∑ d ∈ A₀, (2 + 2 * (diffCount S d - 1)) :=
    sum_le_sum fun d hd => retained_at_dist hm (hpos d hd)
  -- The excess is supported on distances realized by two sites of the host.
  have hexcess : ∑ d ∈ A₀, (diffCount S d - 1) ≤ ∑ d ∈ Icc 1 M, (diffCount S d - 1) := by
    refine sum_le_sum_of_ne_zero fun d hd h => mem_Icc.mpr ⟨hpos d hd, ?_⟩
    obtain ⟨⟨x, y⟩, hp⟩ := card_pos.mp (show 0 < diffCount S d by omega)
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    have hx := (mem_Icc.mp (hSM (mem_product.mp hp).1)).2
    change x = y + d at hxy
    omega
  rw [sum_card_fiberwise_eq_card_filter, sum_add_distrib, ← mul_sum] at hgood
  simp only [sum_const, smul_eq_mul] at hgood
  rw [hcount, hsplit, filter_union]
  calc
    _ ≤ (((S ×ˢ S) ∪ A).filter fun p => dist p ∈ A₀).card +
        (dropped.filter fun p => dist p ∈ A₀).card := card_union_le ..
    _ ≤ 2 * A₀.card + 2 * ∑ d ∈ Icc 1 M, (diffCount S d - 1) + dropped.card := by
      have := card_filter_le dropped (fun p => dist p ∈ A₀)
      omega

/-- The maximum independent endpoint weight of a terminal graph at the distances in `A₀`.
Each represented distance costs two endpoints, each excess seed pair costs two, and each
discarded cross incidence costs one. -/
theorem endpoint_weight {M : ℕ} {G : SimpleGraph ℕ} {U A₀ : Finset ℕ} {V D : ℝ}
    (hU : U ⊆ host M) (hT : TerminalPacking M G U V D) (hA : A₀ ⊆ Icc 1 M) :
    (alphaW G (endW U A₀) U : ℝ) ≤ 2 * A₀.card + 2 * V + D := by
  let seeds := U.powerset.filter fun S : Finset ℕ => G.IsIndepSet (S : Set ℕ)
  have hne : seeds.Nonempty := ⟨∅, by simp [seeds]⟩
  obtain ⟨S, hS, hmax⟩ := exists_mem_eq_sup seeds hne (fun S => ∑ v ∈ S, endW U A₀ v)
  obtain ⟨hSU, hI⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hSU
  obtain ⟨hV, A, g, hm, hD⟩ := hT S hsub hI
  change ((seeds.sup (fun S => ∑ v ∈ S, endW U A₀ v) : ℕ) : ℝ) ≤ _
  rw [hmax]
  have h : ((∑ v ∈ S, endW U A₀ v : ℕ) : ℝ) ≤
      2 * A₀.card + 2 * excess M S + ((((U \ S) ×ˢ S) \ A).card : ℝ) := by
    unfold excess
    exact_mod_cast seed_endpoint_count hsub (hsub.trans hU)
      (fun d hd => (mem_Icc.mp (hA hd)).1) hm
  linarith

end

end ErdosSwarm.Erdos530Marginal
