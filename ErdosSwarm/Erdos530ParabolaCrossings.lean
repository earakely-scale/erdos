import ErdosSwarm.Erdos530ParabolaUnion
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum

/-!
# Intersection of a prescribed graph with a random graph union

Fix a slope and an intercept. If the intercept at that slope was not
chosen, each other slope contributes one crossing. As the other
intercepts vary, their crossing abscissas run independently over the
field. The covered abscissas therefore have the distribution of the
occupied sites of `q - 1` draws from a field of order `q`.

The common profile is arbitrary. The quadratic profile gives the
parabola used in Proposition 7.2 of the October 2026 sidon-palomar report.
-/

namespace ErdosSwarm.Erdos530ParabolaCrossings

open Finset Erdos530ParabolaUnion Erdos530ParabolaSlice
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- First coordinates of the prescribed graph that belong to the union. -/
def coveredAbscissas (f b : F → F) (m c : F) : Finset F :=
  univ.filter fun x => (x, f x + m * x + c) ∈ graphUnion f b

/-- Counting abscissas gives the intersection size of the two plane sets. -/
theorem card_coveredAbscissas (f b : F → F) (m c : F) :
    (coveredAbscissas f b m c).card = (graphSlice (graphUnion f b) f (m, c)).card := by
  apply card_bij (fun x _ => (x, f x + m * x + c))
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
  · intro _ _ _ _ he
    exact congrArg Prod.fst he
  · rintro ⟨x, y⟩ hz
    obtain ⟨hi, hy⟩ := mem_filter.mp hz
    change y = f x + m * x + c at hy
    subst y
    exact ⟨x, mem_filter.mpr ⟨mem_univ x, hi⟩, rfl⟩

/-- Record the intercept at the prescribed slope and the crossing
abscissa at each other slope. -/
def crossingEquiv (m c : F) : (F → F) ≃ F × ({n : F // n ≠ m} → F) :=
  (Equiv.funSplitAt m F).trans <| (Equiv.refl F).prodCongr <|
    Equiv.piCongrRight fun n : {n : F // n ≠ m} =>
      (Equiv.subRight c).trans (Equiv.divRight₀ (m - n) (sub_ne_zero.mpr n.property.symm))

/-- On the event that the graph was not selected, the intercept at its
slope has `q - 1` choices, independent of the list of crossings. -/
def unselectedCrossingEquiv (m c : F) :
    {b : F → F // b m ≠ c} ≃ {a : F // a ≠ c} × ({n : F // n ≠ m} → F) :=
  ((crossingEquiv m c).subtypeEquiv (q := fun z => z.1 ≠ c) (fun _ => Iff.rfl)).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a : F => a ≠ c))

theorem coveredAbscissas_of_ne (f b : F → F) (m c : F) (h : b m ≠ c) :
    coveredAbscissas f b m c = univ.image ((crossingEquiv m c b).2) := by
  ext x
  simp only [coveredAbscissas, mem_filter, mem_univ, true_and, mem_graphUnion, mem_image]
  constructor
  · rintro ⟨n, he⟩
    have hn : n ≠ m := by
      rintro rfl
      exact h (by linear_combination -he)
    refine ⟨⟨n, hn⟩, ?_⟩
    change (b n - c) / (m - n) = x
    apply (div_eq_iff (sub_ne_zero.mpr hn.symm)).2
    linear_combination -he
  · rintro ⟨n, hx⟩
    refine ⟨n, ?_⟩
    change (b n - c) / (m - n) = x at hx
    have he := (div_eq_iff (sub_ne_zero.mpr n.property.symm)).1 hx
    dsimp
    linear_combination -he

/-- A selected graph is covered at every abscissa. -/
theorem coveredAbscissas_eq_univ_iff (f b : F → F) (m c : F) :
    coveredAbscissas f b m c = univ ↔ b m = c := by
  rw [eq_comm (a := b m), ← graphSlice_subset_graphUnion_iff f b m c]
  constructor
  · intro he z hz
    obtain ⟨x, y⟩ := z
    have hy : y = f x + m * x + c := (mem_filter.mp hz).2
    subst y
    exact (mem_filter.mp (show x ∈ coveredAbscissas f b m c from he ▸ mem_univ x)).2
  · intro h
    apply eq_univ_of_forall
    intro x
    exact mem_filter.mpr ⟨mem_univ x, h (by simp [graphSlice])⟩

/-- Count the intercept vectors for which the prescribed graph is selected. -/
theorem card_coveredAbscissas_eq_univ (f : F → F) (m c : F) :
    (univ.filter fun b : F → F => coveredAbscissas f b m c = univ).card =
      Fintype.card F ^ (Fintype.card F - 1) := by
  calc
    _ = (({c} : Finset F) ×ˢ (univ : Finset ({n : F // n ≠ m} → F))).card := by
      apply card_equiv (Equiv.funSplitAt m F)
      intro b
      simp [coveredAbscissas_eq_univ_iff]
      exact eq_comm
    _ = _ := by simp

/-- With the prescribed graph unselected, count the choices with all
crossings in `S`, allowing repetitions at the same abscissa. -/
theorem card_unselected_covered_subset (f : F → F) (m c : F) (S : Finset F) :
    (univ.filter fun b : F → F => b m ≠ c ∧ coveredAbscissas f b m c ⊆ S).card =
      (Fintype.card F - 1) * S.card ^ (Fintype.card F - 1) := by
  calc
    _ = ((univ.erase c) ×ˢ Fintype.piFinset (fun _ : {n : F // n ≠ m} => S)).card := by
      apply card_equiv (crossingEquiv m c)
      intro b
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_erase, and_true,
        Fintype.mem_piFinset]
      change (b m ≠ c ∧ coveredAbscissas f b m c ⊆ S) ↔
        b m ≠ c ∧ ∀ n, (crossingEquiv m c b).2 n ∈ S
      apply and_congr_right
      intro h
      rw [coveredAbscissas_of_ne f b m c h]
      simp [image_subset_iff]
    _ = _ := by simp [Fintype.card_piFinset]

/-- Exact law of the covered set in the unselected case, by
inclusion–exclusion on the sites of `S` that are missed. -/
theorem card_unselected_covered_eq (f : F → F) (m c : F) (S : Finset F) :
    ((univ.filter fun b : F → F => b m ≠ c ∧ coveredAbscissas f b m c = S).card : ℤ) =
      (↑(Fintype.card F - 1) : ℤ) * ∑ T ∈ S.powerset,
        (-1 : ℤ) ^ T.card * ((S \ T).card : ℤ) ^ (Fintype.card F - 1) := by
  let base (b : F → F) := b m ≠ c ∧ coveredAbscissas f b m c ⊆ S
  let miss (x : F) := univ.filter fun b : F → F => x ∉ coveredAbscissas f b m c
  have hfull : (S.inf fun x => (miss x)ᶜ).filter base =
      univ.filter fun b : F → F => b m ≠ c ∧ coveredAbscissas f b m c = S := by
    ext b
    simp only [mem_filter, mem_inf, miss, mem_compl, mem_univ, true_and, not_not, base]
    exact ⟨fun ⟨hs, hn, hb⟩ => ⟨hn, Subset.antisymm hb hs⟩,
      fun ⟨hn, he⟩ => ⟨he ▸ Subset.rfl, hn, he.subset⟩⟩
  have havoid (T : Finset F) : (T.inf miss).filter base =
      univ.filter fun b : F → F => b m ≠ c ∧ coveredAbscissas f b m c ⊆ S \ T := by
    ext b
    simp only [mem_filter, mem_inf, miss, mem_univ, true_and, base, subset_iff, mem_sdiff]
    grind
  have h := inclusion_exclusion_sum_inf_compl S miss (fun b => if base b then (1 : ℤ) else 0)
  simp only [sum_boole, hfull, havoid, card_unselected_covered_subset, Nat.cast_mul, Nat.cast_pow,
    zsmul_eq_mul, Int.cast_id] at h
  rw [h, mul_sum]
  apply sum_congr rfl
  intro T _
  ring

/-- The number of unselected intercept vectors giving exactly `k`
covered points. The separate mass at a selected graph is
`card_coveredAbscissas_eq_univ`. -/
theorem card_unselected_covered_card (f : F → F) (m c : F) (k : ℕ) :
    ((univ.filter fun b : F → F => b m ≠ c ∧ (coveredAbscissas f b m c).card = k).card : ℤ) =
      ((Fintype.card F).choose k : ℤ) * ↑(Fintype.card F - 1) *
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) *
          ((-1 : ℤ) ^ j * (↑(k - j) : ℤ) ^ (Fintype.card F - 1)) := by
  let weight (j : ℕ) := (-1 : ℤ) ^ j * (↑(k - j) : ℤ) ^ (Fintype.card F - 1)
  have hfib := sum_card_fiberwise_eq_card_filter
    (univ.filter fun b : F → F => b m ≠ c) ((univ : Finset F).powersetCard k)
    (fun b => coveredAbscissas f b m c)
  simp only [filter_filter, mem_powersetCard, subset_univ, true_and] at hfib
  rw [← hfib, Nat.cast_sum]
  have hcount (S : Finset F) (hS : S ∈ (univ : Finset F).powersetCard k) :
      ((univ.filter fun b : F → F => b m ≠ c ∧ coveredAbscissas f b m c = S).card : ℤ) =
        ↑(Fintype.card F - 1) * ∑ j ∈ range (k + 1), (k.choose j : ℤ) * weight j := by
    have hk := (mem_powersetCard.mp hS).2
    rw [card_unselected_covered_eq]
    congr 1
    calc
      _ = ∑ T ∈ S.powerset, weight T.card := by
        apply sum_congr rfl
        intro T hT
        rw [card_sdiff_of_subset (mem_powerset.mp hT), hk]
      _ = _ := by rw [sum_powerset_apply_card, hk]; simp only [nsmul_eq_mul]
  rw [sum_congr rfl hcount, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, mul_assoc]

/-- The unconditional distribution of the intersection size for a fixed
candidate graph, over all intercept functions. -/
theorem card_coveredAbscissas_card (f : F → F) (m c : F) (k : ℕ) :
    ((univ.filter fun b : F → F => (coveredAbscissas f b m c).card = k).card : ℤ) =
      if k = Fintype.card F then (Fintype.card F : ℤ) ^ (Fintype.card F - 1)
      else ((Fintype.card F).choose k : ℤ) * ↑(Fintype.card F - 1) *
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) *
          ((-1 : ℤ) ^ j * (↑(k - j) : ℤ) ^ (Fintype.card F - 1)) := by
  split_ifs with hk
  · subst k
    simp only [card_eq_iff_eq_univ, card_coveredAbscissas_eq_univ, Nat.cast_pow]
  · rw [← card_unselected_covered_card]
    congr 2
    ext b
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨fun hc => hk ?_, h⟩, And.right⟩
    rw [(coveredAbscissas_eq_univ_iff f b m c).2 hc, card_univ] at h
    exact h.symm

end ErdosSwarm.Erdos530ParabolaCrossings
