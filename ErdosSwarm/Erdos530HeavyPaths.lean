import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Erdős #530 in Lean P9eo: paths of two heavy edges close up after few deletions

`U` is a finite set of integers and `G` a graph on `ℤ`. Every pair in `U` has two labels, its sum
and its positive difference. An edge is *heavy* if at least `θ` edges inside `U` share its sum, or
at least `θ` share its difference.

**Lean-checked here:** `exists_deletion_heavy_paths_close`. Suppose degrees inside `U` are at most
`Δ`, and at most `H` nonadjacent pairs of `U` share any one label. Then there is `X ⊆ U` with
`4 θ² |X| ≤ 9 (|U| Δ)² H` such that any two distinct vertices of `U \ X` joined by a path of two
heavy edges are adjacent.

**Proof.** At most `|U| Δ / 2` edges lie in `U`, so at most `3 |U| Δ / (2 θ)` maps `t ↦ c - t` or
`t ↦ t + c` describe all steps along heavy edges. Two such steps fix the sum or the difference of
the endpoints, and at most `H` nonadjacent pairs have that label. Delete one point of each.

**Not Lean-checked here:** the use for final leaves, which is on paper. No bound for Sidon subsets
changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset

/-- The label of a pair `p` with `p.1 < p.2`: its sum (`true`) or its difference (`false`). -/
def pairLabel (b : Bool) (p : ℤ × ℤ) : ℤ := if b then p.1 + p.2 else p.2 - p.1

/-- The number of edges of `G` inside `U` with label `c`. -/
noncomputable def edgeLoad (G : SimpleGraph ℤ) (U : Finset ℤ) (b : Bool) (c : ℤ) : ℕ :=
  {p : ℤ × ℤ | (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ pairLabel b p = c}.ncard

/-- The number of nonadjacent pairs inside `U` with label `c`. -/
noncomputable def nonedgeLoad (G : SimpleGraph ℤ) (U : Finset ℤ) (b : Bool) (c : ℤ) : ℕ :=
  {p : ℤ × ℤ | (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 ∧ pairLabel b p = c}.ncard

/-- An edge whose sum or difference is shared by at least `θ` edges inside `U`. -/
def IsHeavyEdge (G : SimpleGraph ℤ) (U : Finset ℤ) (θ : ℕ) (x y : ℤ) : Prop :=
  G.Adj x y ∧ (θ ≤ edgeLoad G U true (x + y) ∨ θ ≤ edgeLoad G U false |y - x|)

/-- A step `t ↦ c - t` (`true`) or `t ↦ t + c` (`false`). -/
private def step (s : Bool × ℤ) (t : ℤ) : ℤ := if s.1 then s.2 - t else t + s.2

/-- The label shared by `t` and its image under two steps. -/
private def twoStepLabel (s : (Bool × ℤ) × Bool × ℤ) : Bool × ℤ :=
  match s with
  | ((true, c), (true, c')) => (false, |c' - c|)
  | ((true, c), (false, c')) => (true, c + c')
  | ((false, c), (true, c')) => (true, c' - c)
  | ((false, c), (false, c')) => (false, |c + c'|)

private lemma label_two_steps (s s' : Bool × ℤ) {x z : ℤ} (h : z = step s' (step s x)) :
    (x < z → pairLabel (twoStepLabel (s, s')).1 (x, z) = (twoStepLabel (s, s')).2) ∧
    (z < x → pairLabel (twoStepLabel (s, s')).1 (z, x) = (twoStepLabel (s, s')).2) := by
  obtain ⟨b, c⟩ := s
  obtain ⟨b', c'⟩ := s'
  cases b <;> cases b' <;> simp only [step, if_true, if_false, Bool.false_eq_true] at h <;>
    simp only [twoStepLabel, pairLabel, if_true, if_false, Bool.false_eq_true] <;>
    constructor <;> intro hx
  · rw [abs_of_pos (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega
  · omega
  · omega
  · omega
  · omega
  · rw [abs_of_pos (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Few labels are shared by many pairs. -/
private lemma mul_card_heavy_le {E : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ) {S : Finset ℤ} {θ : ℕ}
    (h : ∀ c ∈ S, θ ≤ #{p ∈ E | f p = c}) : θ * #S ≤ #E := by
  have h1 := card_eq_sum_card_fiberwise (f := f) (s := {p ∈ E | f p ∈ S}) (t := S)
    fun p hp => (mem_filter.1 hp).2
  have h2 : θ * #S ≤ #{p ∈ E | f p ∈ S} := by
    rw [h1, mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun c hc => (h c hc).trans (card_le_card fun p hp => ?_)
    obtain ⟨hp, e⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_filter.2 ⟨hp, e ▸ hc⟩, e⟩
  exact h2.trans (card_filter_le _ _)

/-- **Result.** After few deletions, distinct vertices joined by two heavy edges are adjacent. The
middle vertex `y` need not survive the deletion. -/
theorem exists_deletion_heavy_paths_close {G : SimpleGraph ℤ} {U : Finset ℤ} {Δ H θ : ℕ}
    (hθ : 0 < θ) (hΔ : ∀ x ∈ U, {y | y ∈ U ∧ G.Adj x y}.ncard ≤ Δ)
    (hH : ∀ b c, nonedgeLoad G U b c ≤ H) :
    ∃ X ⊆ U, 4 * θ ^ 2 * #X ≤ 9 * (#U * Δ) ^ 2 * H ∧
      ∀ x ∈ U \ X, ∀ z ∈ U \ X, x ≠ z → ∀ y, IsHeavyEdge G U θ x y → IsHeavyEdge G U θ y z →
        G.Adj x z := by
  classical
  let E := {p ∈ U ×ˢ U | p.1 < p.2 ∧ G.Adj p.1 p.2}
  have hload : ∀ b c, edgeLoad G U b c = #{p ∈ E | pairLabel b p = c} := by
    intro b c
    rw [← Set.ncard_coe_finset]
    unfold edgeLoad
    congr 1
    ext p
    simp only [E, Set.mem_ofPred_eq, coe_filter, mem_filter, mem_product]
    tauto
  -- twice the number of edges is at most `|U| Δ`
  have hE : 2 * #E ≤ #U * Δ := by
    have h1 : #{p ∈ U ×ˢ U | G.Adj p.1 p.2} ≤ Δ * #U := by
      refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
        (fun e he => (mem_product.1 (mem_filter.1 he).1).1) Δ fun x hx => ?_
      refine le_trans ?_ (hΔ x hx)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn Prod.snd (fun e he => ?_) (fun e he f hf h => ?_)
        (U.finite_toSet.subset fun y hy => hy.1)
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
        obtain ⟨h3, h4⟩ := mem_filter.1 h1
        exact ⟨(mem_product.1 h3).2, h2 ▸ h4⟩
      · exact Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) h
    have h2 : #(E.image Prod.swap) = #E := card_image_of_injective _ Prod.swap_injective
    have h3 : Disjoint E (E.image Prod.swap) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp'
      exact lt_asymm (mem_filter.1 hp).2.1 (mem_filter.1 hq).2.1
    have h4 : E ∪ E.image Prod.swap ⊆ {p ∈ U ×ˢ U | G.Adj p.1 p.2} := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · obtain ⟨a, -, b⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨a, b⟩
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
        obtain ⟨a, -, b⟩ := mem_filter.1 hq
        exact mem_filter.2 ⟨mem_product.2 (mem_product.1 a).symm, b.symm⟩
    have h5 := card_le_card h4
    rw [card_union_of_disjoint h3, h2] at h5
    rw [mul_comm (#U)]
    omega
  -- the heavy labels and the steps along them
  let S (b : Bool) : Finset ℤ := {c ∈ E.image (pairLabel b) | θ ≤ edgeLoad G U b c}
  have hS : ∀ b, θ * #(S b) ≤ #E := fun b =>
    mul_card_heavy_le (pairLabel b) fun c hc => hload b c ▸ (mem_filter.1 hc).2
  have hmemS : ∀ b c, θ ≤ edgeLoad G U b c → c ∈ S b := by
    intro b c h
    have h1 := hθ.trans_le h
    rw [hload, card_pos] at h1
    obtain ⟨p, hp⟩ := h1
    obtain ⟨hp, e⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_image.2 ⟨p, hp, e⟩, h⟩
  let T : Finset (Bool × ℤ) := (S true).image (fun c => (true, c)) ∪
    ((S false).image (fun c => (false, c)) ∪ (S false).image fun c => (false, -c))
  have hT : 2 * (θ * #T) ≤ 3 * (#U * Δ) := by
    have h1 : #T ≤ #(S true) + (#(S false) + #(S false)) :=
      (card_union_le _ _).trans (add_le_add card_image_le
        ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)))
    have h2 := Nat.mul_le_mul_left θ h1
    have h3 := hS true
    have h4 := hS false
    rw [mul_add, mul_add] at h2
    omega
  have hstep : ∀ x y, IsHeavyEdge G U θ x y → ∃ t ∈ T, y = step t x := by
    rintro x y ⟨-, h | h⟩
    · refine ⟨(true, x + y), mem_union_left _ (mem_image_of_mem _ (hmemS _ _ h)), ?_⟩
      simp [step]
    · have h1 := hmemS _ _ h
      rcases abs_choice (y - x) with e | e
      · refine ⟨(false, |y - x|), mem_union_right _ (mem_union_left _
          (mem_image_of_mem (fun c => (false, c)) h1)), ?_⟩
        simp [step, e]
      · refine ⟨(false, -|y - x|), mem_union_right _ (mem_union_right _
          (mem_image_of_mem (fun c => (false, -c)) h1)), ?_⟩
        simp [step, e]
  -- the deleted set
  let B (l : Bool × ℤ) : Finset (ℤ × ℤ) :=
    {p ∈ U ×ˢ U | p.1 < p.2 ∧ ¬ G.Adj p.1 p.2 ∧ pairLabel l.1 p = l.2}
  have hB : ∀ l, #(B l) ≤ H := by
    intro l
    refine le_trans (le_of_eq ?_) (hH l.1 l.2)
    rw [← Set.ncard_coe_finset]
    unfold nonedgeLoad
    congr 1
    ext p
    simp only [B, Set.mem_ofPred_eq, coe_filter, mem_product]
  refine ⟨(T ×ˢ T).biUnion fun s => (B (twoStepLabel s)).image Prod.fst, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact (mem_product.1 (mem_filter.1 hp).1).1
  · have h1 := card_biUnion_le_card_mul (T ×ˢ T)
      (fun s => (B (twoStepLabel s)).image Prod.fst) H fun s _ => card_image_le.trans (hB _)
    rw [card_product] at h1
    calc _ ≤ 4 * θ ^ 2 * (#T * #T * H) := Nat.mul_le_mul_left _ h1
      _ = (2 * (θ * #T)) ^ 2 * H := by ring
      _ ≤ (3 * (#U * Δ)) ^ 2 * H := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT 2)
      _ = _ := by ring
  · intro x hx z hz hxz y hxy hyz
    obtain ⟨hxU, hx⟩ := mem_sdiff.1 hx
    obtain ⟨hzU, hz⟩ := mem_sdiff.1 hz
    obtain ⟨s, hs, rfl⟩ := hstep _ _ hxy
    obtain ⟨s', hs', e⟩ := hstep _ _ hyz
    have hl := label_two_steps s s' e
    by_contra hG
    rcases lt_or_gt_of_ne hxz with h | h
    · exact hx (mem_biUnion.2 ⟨(s, s'), mem_product.2 ⟨hs, hs'⟩, mem_image.2 ⟨(x, z),
        mem_filter.2 ⟨mem_product.2 ⟨hxU, hzU⟩, h, hG, hl.1 h⟩, rfl⟩⟩)
    · exact hz (mem_biUnion.2 ⟨(s, s'), mem_product.2 ⟨hs, hs'⟩, mem_image.2 ⟨(z, x),
        mem_filter.2 ⟨mem_product.2 ⟨hzU, hxU⟩, h, fun h' => hG h'.symm, hl.2 h⟩, rfl⟩⟩)

end ErdosSwarm.Erdos530HPerfect
