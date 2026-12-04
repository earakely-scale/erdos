import ErdosSwarm.Erdos530Gap.Interval
import ErdosSwarm.Erdos530Gap78.Data
import Mathlib.Algebra.Order.Chebyshev

/-!
# Repeated positive differences in Erdős #530

Equation (8) of §4 of `experiments/erdos530/upper-deletion-constant/NOTES.md` bounds
the total number of pairs of representations of the same positive difference.

Brief B3b of `Erdos530Gap78/PLAN.md` adds (9) and (10) at `m = √M ≥ 2^256`, from the
conclusions `hedges`, `hquads` of `leaf_census` at level `L = ⌈m^(5/32)⌉`:
`card_additiveQuadruples_le_40` (`e(U) ≤ 40 m^(69/32)`), `sum_sq_differenceStarts_le_246`
(`∑ r_U(d)² ≤ 246 m^(69/32)`), `sum_sq_sumReps_le_496` (`∑ r_U^+(y)² ≤ 496 m^(69/32)`) and
`sum_tripleReps_le_568` (`∑_{x∈U∖S} R_S(x) ≤ 568 m^(29/16)` for an independent `S ⊆ U`).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap

/-- Over all positive differences, the number of pairs of representations is at most
`|A| + 3 e(A)`, where `e(A)` counts strictly increasing additive quadruples in `A`. -/
theorem tsum_choose_two_differenceStarts_le (A : Finset ℕ) :
    (∑' d : ℕ, (differenceStarts A (d + 1)).card.choose 2) ≤
      A.card + 3 * (additiveQuadruples A).card := by
  let M := A.sup id
  calc
    _ = ∑ d ∈ range M, (differenceStarts A (d + 1)).card.choose 2 := by
      apply tsum_eq_sum
      intro d hd
      have hempty : differenceStarts A (d + 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have htop : a + (d + 1) ≤ M := le_sup (f := id) (mem_filter.mp ha).2
        exact hd (mem_range.mpr (by omega))
      simp [hempty]
    _ = ∑ d ∈ Icc 1 M, (differenceStarts A d).card.choose 2 := by
      simpa only [Nat.Ico_zero_eq_range, zero_add, Ico_add_one_right_eq_Icc] using
        sum_Ico_add' (fun d => (differenceStarts A d).card.choose 2) 0 M 1
    _ ≤ _ := sum_choose_two_differenceStarts_le A M

/-! ## (9), first part: additive quadruples of `U` -/

/-- The adjacent pairs `(u, v)` of `U` with `u < v` (one per edge). -/
noncomputable def risingPairs (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Erdos530Gap103.adjacentPairs G U).filter fun p => p.1 < p.2

theorem two_mul_card_risingPairs (G : SimpleGraph ℕ) (U : Finset ℕ) :
    2 * (risingPairs G U).card = (Erdos530Gap103.adjacentPairs G U).card := by
  classical
  rw [← card_filter_add_card_filter_not (s := Erdos530Gap103.adjacentPairs G U)
    (fun p : ℕ × ℕ => p.1 < p.2)]
  have hswap : ((Erdos530Gap103.adjacentPairs G U).filter fun p : ℕ × ℕ => ¬ p.1 < p.2).card =
      (risingPairs G U).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      simp only [Erdos530Gap103.adjacentPairs, risingPairs, coe_filter, mem_filter,
        mem_product] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, hadj⟩, hlt⟩ := hp
      have hne : p.1 ≠ p.2 := G.ne_of_adj hadj
      exact ⟨⟨⟨h2, h1⟩, G.adj_symm hadj⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
    · intro p hp
      simp only [Erdos530Gap103.adjacentPairs, risingPairs, coe_filter, mem_filter,
        mem_product] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, hadj⟩, hlt⟩ := hp
      exact ⟨⟨⟨h2, h1⟩, G.adj_symm hadj⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
    · intro p _; simp
    · intro p _; simp
  unfold risingPairs at hswap ⊢
  omega

/-- The six ways to complete an increasing edge `(u, v)` and a third vertex `w` to a sorted
additive quadruple, according to the positions of the edge. -/
def completion : Fin 6 → (ℕ × ℕ) × ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, ((u, v), w) => (u, v, w, v + w - u)
  | 1, ((u, v), w) => (u, w, v, v + w - u)
  | 2, ((u, v), w) => (u, w, u + v - w, v)
  | 3, ((u, v), w) => (w, u, v, u + v - w)
  | 4, ((u, v), w) => (w, u, w + v - u, v)
  | 5, ((u, v), w) => (w, w + v - u, u, v)

/-- Each additive quadruple of `U` either has no edge of `G` or is a completion of an edge
and a third vertex, in one of six ways: `e(U) ≤ Q₄ + 3 · (2e) · |U|`. -/
theorem card_additiveQuadruples_le_edgeFree_add (G : SimpleGraph ℕ) (U : Finset ℕ) :
    (additiveQuadruples U).card ≤ (Erdos530Gap103.edgeFreeQuadruples G U).card +
      3 * ((Erdos530Gap103.adjacentPairs G U).card * U.card) := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := additiveQuadruples U)
    (fun q : ℕ × ℕ × ℕ × ℕ =>
      G.IsIndepSet (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) : Set ℕ))
  have hsub : (additiveQuadruples U).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      ¬ G.IsIndepSet (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) : Set ℕ)) ⊆
      (univ ×ˢ (risingPairs G U ×ˢ U)).image fun x => completion x.1 x.2 := by
    rintro ⟨a, b, c, f⟩ hq
    rw [mem_filter, mem_additiveQuadruples] at hq
    obtain ⟨⟨ha, hb, hc, hf, hab, hbc, hcf, hsum⟩, hnot⟩ := hq
    have key : ∀ x y, x ∈ ({a, b, c, f} : Finset ℕ) → y ∈ ({a, b, c, f} : Finset ℕ) →
        G.Adj x y → x < y →
        (a, b, c, f) ∈ (univ ×ˢ (risingPairs G U ×ˢ U)).image
          fun x => completion x.1 x.2 := by
      intro x y hx hy hadj hxy
      have hmem : ∀ z ∈ ({a, b, c, f} : Finset ℕ), z ∈ U := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hP : (x, y) ∈ risingPairs G U := by
        simp only [risingPairs, Erdos530Gap103.adjacentPairs, mem_filter, mem_product]
        exact ⟨⟨⟨hmem x hx, hmem y hy⟩, hadj⟩, hxy⟩
      simp only [mem_insert, mem_singleton] at hx hy
      simp only [mem_image, mem_product, mem_univ, true_and, Prod.exists]
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        try omega
      · exact ⟨0, x, y, c, ⟨hP, hc⟩, by simp [completion]; omega⟩
      · exact ⟨1, x, y, b, ⟨hP, hb⟩, by simp [completion]; omega⟩
      · exact ⟨2, x, y, b, ⟨hP, hb⟩, by simp [completion]; omega⟩
      · exact ⟨3, x, y, a, ⟨hP, ha⟩, by simp [completion]; omega⟩
      · exact ⟨4, x, y, a, ⟨hP, ha⟩, by simp [completion]; omega⟩
      · exact ⟨5, x, y, a, ⟨hP, ha⟩, by simp [completion]; omega⟩
    simp only [SimpleGraph.IsIndepSet, Set.Pairwise, not_forall, not_not, coe_insert,
      coe_singleton] at hnot
    obtain ⟨x, hx, y, hy, hxy, hadj⟩ := hnot
    have hx' : x ∈ ({a, b, c, f} : Finset ℕ) := by simpa using hx
    have hy' : y ∈ ({a, b, c, f} : Finset ℕ) := by simpa using hy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact key x y hx' hy' hadj h
    · exact key y x hy' hx' (G.adj_symm hadj) h
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_product, card_product, card_univ, Fintype.card_fin] at hcard
  have h2 := two_mul_card_risingPairs G U
  have : (Erdos530Gap103.edgeFreeQuadruples G U).card =
      ((additiveQuadruples U).filter fun q : ℕ × ℕ × ℕ × ℕ =>
        G.IsIndepSet (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) : Set ℕ)).card := rfl
  rw [this, ← h2]
  nlinarith

/-- Each pair `a < b` of `U` represents one positive difference: `∑_{d>0} r_U(d) ≤ C(|U|, 2)`. -/
theorem sum_card_differenceStarts_le (U : Finset ℕ) (D : ℕ) :
    ∑ d ∈ Icc 1 D, (differenceStarts U d).card ≤ U.card.choose 2 := by
  classical
  rw [← card_sigma, ← card_product_filter_lt (s := U)]
  apply card_le_card_of_injOn (fun x => (x.2, x.2 + x.1))
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, differenceStarts,
      mem_filter] at hx
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
    exact ⟨⟨hx.2.1, hx.2.2⟩, by omega⟩
  · intro x hx y hy hxy
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨d, a⟩ := x
    obtain ⟨d', a'⟩ := y
    simp only at hxy
    have h1 : a = a' := hxy.1
    have h2 : d = d' := by omega
    subst h1 h2
    rfl

private lemma sq_eq_add_two_mul_choose (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- `∑_{d>0} r_U(d)² ≤ C(|U|, 2) + 2(|U| + 3 e(U))`, from `r² = r + 2 C(r, 2)` and (8). -/
theorem sum_sq_differenceStarts_le (U : Finset ℕ) (D : ℕ) :
    ∑ d ∈ Icc 1 D, (differenceStarts U d).card ^ 2 ≤
      U.card.choose 2 + 2 * (U.card + 3 * (additiveQuadruples U).card) := by
  simp_rw [sq_eq_add_two_mul_choose]
  rw [sum_add_distrib, ← mul_sum]
  have h1 := sum_card_differenceStarts_le U D
  have h2 := sum_choose_two_differenceStarts_le U D
  omega

/-- `r_U^+(y)`: the ordered representations `y = a + b` with `a, b ∈ U`, diagonal included. -/
def sumReps (U : Finset ℕ) (y : ℕ) : ℕ :=
  ((U ×ˢ U).filter fun p => p.1 + p.2 = y).card

/-- The ordered additive quadruples `a + b = c + d` of `U`. -/
def sumEqualities (U : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2

theorem sum_sq_sumReps_le_card_sumEqualities (U : Finset ℕ) (Y : ℕ) :
    ∑ y ∈ range Y, sumReps U y ^ 2 ≤ (sumEqualities U).card := by
  classical
  simp_rw [sumReps, sq, ← card_product]
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun x => x.2)
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_product,
      mem_filter] at hx
    simp only [sumEqualities, coe_filter, mem_product, Set.mem_ofPred_eq]
    exact ⟨⟨hx.2.1.1, hx.2.2.1⟩, by rw [hx.2.1.2, hx.2.2.2]⟩
  · intro x hx y hy hxy
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_product,
      mem_filter] at hx hy
    obtain ⟨i, p⟩ := x
    obtain ⟨j, q⟩ := y
    simp only at hxy hx hy
    subst hxy
    have : i = j := hx.2.1.2.symm.trans hy.2.1.2
    subst this
    rfl

/-- The energy identity, as an inequality: `#{a + b = c + d} ≤ |U|² + 2 ∑_{d>0} r_U(d)²`,
splitting by `a = c`, `a > c` (displacement `a − c = d − b`) and `a < c`. -/
theorem card_sumEqualities_le (U : Finset ℕ) {D : ℕ} (hD : ∀ a ∈ U, a ≤ D) :
    (sumEqualities U).card ≤
      U.card ^ 2 + 2 * ∑ d ∈ Icc 1 D, (differenceStarts U d).card ^ 2 := by
  classical
  set E := sumEqualities U
  have hsq : ∑ d ∈ Icc 1 D, (differenceStarts U d).card ^ 2 =
      ((Icc 1 D).sigma fun d => differenceStarts U d ×ˢ differenceStarts U d).card := by
    rw [card_sigma]; simp_rw [card_product, sq]
  have hmem : ∀ x ∈ E, x.1.1 ∈ U ∧ x.1.2 ∈ U ∧ x.2.1 ∈ U ∧ x.2.2 ∈ U ∧
      x.1.1 + x.1.2 = x.2.1 + x.2.2 := by
    intro x hx
    simp only [E, sumEqualities, mem_filter, mem_product] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2, hx.2⟩
  have heq : (E.filter fun x => x.1.1 = x.2.1).card ≤ U.card ^ 2 := by
    rw [sq, ← card_product]
    apply card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      have := hmem x (mem_filter.mp hx).1
      simp only [coe_product, Set.mem_prod, mem_coe]
      exact ⟨this.1, this.2.1⟩
    · intro x hx y hy hxy
      have hx' := hmem x (mem_filter.mp hx).1
      have hy' := hmem y (mem_filter.mp hy).1
      have e1 := (mem_filter.mp hx).2
      have e2 := (mem_filter.mp hy).2
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
      simp only [Prod.mk.injEq] at hxy hx' hy' e1 e2 ⊢
      omega
  have hgt : (E.filter fun x => x.2.1 < x.1.1).card ≤
      ∑ d ∈ Icc 1 D, (differenceStarts U d).card ^ 2 := by
    rw [hsq]
    apply card_le_card_of_injOn (fun x => ⟨x.1.1 - x.2.1, (x.2.1, x.1.2)⟩)
    · intro x hx
      have h := hmem x (mem_filter.mp hx).1
      have hlt := (mem_filter.mp hx).2
      have ha := hD _ h.1
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      simp only at h hlt ha
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_product,
        differenceStarts, mem_filter]
      refine ⟨by omega, ⟨h.2.2.1, ?_⟩, ⟨h.2.1, ?_⟩⟩
      · rw [show c + (a - c) = a by omega]; exact h.1
      · rw [show b + (a - c) = d by omega]; exact h.2.2.2.1
    · intro x hx y hy hxy
      have hx' := hmem x (mem_filter.mp hx).1
      have hy' := hmem y (mem_filter.mp hy).1
      have e1 := (mem_filter.mp hx).2
      have e2 := (mem_filter.mp hy).2
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at hxy hx' hy' e1 e2 ⊢
      omega
  have hlt : (E.filter fun x => x.1.1 < x.2.1).card ≤
      ∑ d ∈ Icc 1 D, (differenceStarts U d).card ^ 2 := by
    rw [hsq]
    apply card_le_card_of_injOn (fun x => ⟨x.2.1 - x.1.1, (x.1.1, x.2.2)⟩)
    · intro x hx
      have h := hmem x (mem_filter.mp hx).1
      have hlt := (mem_filter.mp hx).2
      have hc := hD _ h.2.2.1
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      simp only at h hlt hc
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_product,
        differenceStarts, mem_filter]
      refine ⟨by omega, ⟨h.1, ?_⟩, ⟨h.2.2.2.1, ?_⟩⟩
      · rw [show a + (c - a) = c by omega]; exact h.2.2.1
      · rw [show d + (c - a) = b by omega]; exact h.2.1
    · intro x hx y hy hxy
      have hx' := hmem x (mem_filter.mp hx).1
      have hy' := hmem y (mem_filter.mp hy).1
      have e1 := (mem_filter.mp hx).2
      have e2 := (mem_filter.mp hy).2
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at hxy hx' hy' e1 e2 ⊢
      omega
  have h1 := card_filter_add_card_filter_not (s := E) (fun x => x.1.1 = x.2.1)
  have h2 := card_filter_add_card_filter_not (s := E.filter fun x => ¬ x.1.1 = x.2.1)
    (fun x => x.2.1 < x.1.1)
  rw [filter_filter, filter_filter] at h2
  have h3 : (E.filter fun x => ¬ x.1.1 = x.2.1 ∧ x.2.1 < x.1.1) =
      E.filter fun x => x.2.1 < x.1.1 := by
    apply filter_congr; intro x _; omega
  have h4 : (E.filter fun x => ¬ x.1.1 = x.2.1 ∧ ¬ x.2.1 < x.1.1) =
      E.filter fun x => x.1.1 < x.2.1 := by
    apply filter_congr; intro x _; omega
  rw [h3, h4] at h2
  omega

/-! ## (9) at `m = √M ≥ 2^256`, `L = ⌈m^(5/32)⌉` -/

private lemma rpow_div_32 {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    m ^ ((k : ℝ) / 32) = (m ^ (1 / 32 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm]; ring_nf

/-- Write `m = t^32`. Then `t ≥ 2^8`, `L ≤ 2 t^5` and `m^(69/32) = t^69`. -/
private lemma root_facts {m : ℝ} (hm : (2 : ℝ) ^ 256 ≤ m) :
    let t := m ^ (1 / 32 : ℝ)
    (2 : ℝ) ^ 8 ≤ t ∧ m = t ^ 32 ∧ m ^ (69 / 32 : ℝ) = t ^ 69 ∧ m ^ (47 / 32 : ℝ) = t ^ 47 ∧
      m ^ (29 / 16 : ℝ) = t ^ 58 ∧ (level532 m : ℝ) ≤ 2 * t ^ 5 := by
  intro t
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have h32 : m = t ^ 32 := by
    have := rpow_div_32 hm0 32
    norm_num at this
    exact this
  have ht0 : 0 ≤ t := Real.rpow_nonneg hm0 _
  have ht : (2 : ℝ) ^ 8 ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 32) (by norm_num) ht0
    rw [← h32, ← pow_mul]; exact hm
  have h69 : m ^ (69 / 32 : ℝ) = t ^ 69 := by
    have := rpow_div_32 hm0 69; norm_num at this; exact this
  have h47 : m ^ (47 / 32 : ℝ) = t ^ 47 := by
    have := rpow_div_32 hm0 47; norm_num at this; exact this
  have h58 : m ^ (29 / 16 : ℝ) = t ^ 58 := by
    have := rpow_div_32 hm0 58; norm_num at this; exact this
  have h5 : m ^ (5 / 32 : ℝ) = t ^ 5 := by
    have := rpow_div_32 hm0 5; norm_num at this; exact this
  refine ⟨ht, h32, h69, h47, h58, ?_⟩
  have ht5 : (1 : ℝ) ≤ t ^ 5 := one_le_pow₀ (le_trans (by norm_num) ht)
  unfold level532
  rw [h5]
  have := Nat.ceil_lt_add_one (show 0 ≤ t ^ 5 by positivity)
  linarith

/-- **(9), first bound.** `e(U) ≤ 40 m^(69/32)`, from the edge-free quadruples `hquads`, the
edge count `hedges` and `|U| ≤ 2m`. -/
theorem card_additiveQuadruples_le_40 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2)) :
    ((additiveQuadruples U).card : ℝ) ≤ 40 * Real.sqrt M ^ (69 / 32 : ℝ) := by
  obtain ⟨ht, h32, h69, -, -, hL⟩ := root_facts hm
  set t := Real.sqrt M ^ (1 / 32 : ℝ)
  set L : ℝ := (level532 (Real.sqrt M) : ℝ)
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht
  have ht5 : (4 : ℝ) ≤ t ^ 5 := by
    have : ((2 : ℝ) ^ 8) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht 5
    linarith [show ((2 : ℝ) ^ 8) ^ 5 ≥ 4 by norm_num]
  have hcomb := card_additiveQuadruples_le_edgeFree_add G U
  have hcomb' : ((additiveQuadruples U).card : ℝ) ≤
      (Erdos530Gap103.edgeFreeQuadruples G U).card +
        3 * ((Erdos530Gap103.adjacentPairs G U).card * U.card) := by exact_mod_cast hcomb
  rw [h69]
  rw [h32] at hn hedges hquads
  -- `L³ + 8L² ≤ 16 t^15`
  have hL2 : L ^ 2 ≤ (2 * t ^ 5) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hL3 : L ^ 3 ≤ (2 * t ^ 5) ^ 3 := pow_le_pow_left₀ hL0 hL 3
  have hQ : ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤ 8 * t ^ 47 := by
    have h1 : L ^ 3 + 8 * L ^ 2 ≤ 16 * t ^ 15 := by
      have : (2 * t ^ 5) ^ 2 * 8 ≤ (2 * t ^ 5) ^ 2 * (2 * t ^ 5) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have h2 : 2 * t ^ 32 * (L ^ 3 + 8 * L ^ 2) ≤ 2 * t ^ 32 * (16 * t ^ 15) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hA : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) * U.card ≤ 8 * t ^ 69 := by
    have hA' : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤ 4 * t ^ 37 := by
      have : 2 * t ^ 32 * L ≤ 2 * t ^ 32 * (2 * t ^ 5) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      nlinarith
    calc _ ≤ (4 * t ^ 37) * (2 * t ^ 32) :=
          mul_le_mul hA' hn (Nat.cast_nonneg _) (by positivity)
      _ = 8 * t ^ 69 := by ring
  have h47 : t ^ 47 ≤ t ^ 69 := pow_le_pow_right₀ ht1 (by norm_num)
  linarith

/-- **(9), second bound.** `∑_{d>0} r_U(d)² ≤ 246 m^(69/32)` (any cutoff `D`). -/
theorem sum_sq_differenceStarts_le_246 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    (D : ℕ) :
    ((∑ d ∈ Icc 1 D, (differenceStarts U d).card ^ 2 : ℕ) : ℝ) ≤
      246 * Real.sqrt M ^ (69 / 32 : ℝ) := by
  have he := card_additiveQuadruples_le_40 hm hn hedges hquads
  obtain ⟨ht, h32, h69, -, -, -⟩ := root_facts hm
  set t := Real.sqrt M ^ (1 / 32 : ℝ)
  have hcomb := sum_sq_differenceStarts_le U D
  have hch : (U.card.choose 2 : ℝ) ≤ U.card ^ 2 := by
    have : U.card.choose 2 ≤ U.card ^ 2 :=
      Nat.choose_le_pow U.card 2
    exact_mod_cast this
  have hcomb' : ((∑ d ∈ Icc 1 D, (differenceStarts U d).card ^ 2 : ℕ) : ℝ) ≤
      (U.card.choose 2 : ℝ) + 2 * (U.card + 3 * (additiveQuadruples U).card) := by
    exact_mod_cast hcomb
  rw [h69] at he ⊢
  rw [h32] at hn
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hn2 : (U.card : ℝ) ^ 2 ≤ (2 * t ^ 32) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
  have h1 : t ^ 32 ≤ t ^ 69 := pow_le_pow_right₀ ht1 (by norm_num)
  have h2 : t ^ 64 ≤ t ^ 69 := pow_le_pow_right₀ ht1 (by norm_num)
  nlinarith

/-- **(9), third bound.** `∑_y r_U^+(y)² ≤ |U|² + 2 ∑_{d>0} r_U(d)² ≤ 496 m^(69/32)` (any
cutoff `Y`), for `U ⊆ [1, M]`. -/
theorem sum_sq_sumReps_le_496 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (hU : U ⊆ Icc 1 M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    (Y : ℕ) :
    ((∑ y ∈ range Y, sumReps U y ^ 2 : ℕ) : ℝ) ≤ 496 * Real.sqrt M ^ (69 / 32 : ℝ) := by
  have hD : ∀ a ∈ U, a ≤ M := fun a ha => (mem_Icc.mp (hU ha)).2
  have hr := sum_sq_differenceStarts_le_246 hm hn hedges hquads M
  have hcomb := (sum_sq_sumReps_le_card_sumEqualities U Y).trans (card_sumEqualities_le U hD)
  have hcomb' : ((∑ y ∈ range Y, sumReps U y ^ 2 : ℕ) : ℝ) ≤
      (U.card : ℝ) ^ 2 + 2 * ((∑ d ∈ Icc 1 M, (differenceStarts U d).card ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hcomb
  obtain ⟨ht, h32, h69, -, -, -⟩ := root_facts hm
  set t := Real.sqrt M ^ (1 / 32 : ℝ)
  rw [h69] at hr ⊢
  rw [h32] at hn
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hn2 : (U.card : ℝ) ^ 2 ≤ (2 * t ^ 32) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
  have h2 : t ^ 64 ≤ t ^ 69 := pow_le_pow_right₀ ht1 (by norm_num)
  nlinarith

/-! ## (10): the aggregate triple count -/

/-- The distance `|x − y|` of a pair. -/
def gap (e : ℕ × ℕ) : ℕ := max e.1 e.2 - min e.1 e.2

private lemma sub_one_sq_le (r : ℕ) : (r - 1) ^ 2 ≤ 2 * r.choose 2 := by
  have := sq_eq_add_two_mul_choose r
  rcases r with _ | r
  · simp
  · simp only [Nat.add_sub_cancel]; nlinarith

/-- `∑_{d>0} (r_S(d) − 1)² ≤ 2(|S| + 3 e(S))`, from (8). -/
theorem sum_sub_one_sq_differenceStarts_le (S : Finset ℕ) (D : ℕ) :
    ∑ d ∈ Icc 1 D, ((differenceStarts S d).card - 1) ^ 2 ≤
      2 * (S.card + 3 * (additiveQuadruples S).card) := by
  calc _ ≤ ∑ d ∈ Icc 1 D, 2 * (differenceStarts S d).card.choose 2 :=
        sum_le_sum fun d _ => sub_one_sq_le _
    _ = 2 * ∑ d ∈ Icc 1 D, (differenceStarts S d).card.choose 2 := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left 2 (sum_choose_two_differenceStarts_le S D)

/-- The edges ending in `S` at a given distance: at most two per endpoint. -/
private lemma card_gap_fiber_le (S : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : ∀ e ∈ P, e.2 ∈ S)
    (d : ℕ) : (P.filter fun e => gap e = d).card ≤ 2 * S.card := by
  classical
  rw [show 2 * S.card = (S ×ˢ (univ : Finset Bool)).card by simp [mul_comm]]
  apply card_le_card_of_injOn (fun e => (e.2, decide (e.2 < e.1)))
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq] at he
    simp only [coe_product, Set.mem_prod, mem_coe, coe_univ, Set.mem_univ, and_true]
    exact hP e he.1
  · intro e he f hf hef
    simp only [coe_filter, Set.mem_ofPred_eq] at he hf
    simp only [Prod.mk.injEq, decide_eq_decide] at hef
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := (⟨e, f⟩ : (ℕ × ℕ) × (ℕ × ℕ))
    have h1 := he.2
    have h2 := hf.2
    simp only [gap] at h1 h2
    ext <;> omega

/-- For an edge `(x, y)` with `x ≠ y`, the seed pairs `(b, c)` with `b + y = x + c` realize
the difference `|x − y|`, so there are at most `r_S(|x − y|)` of them. -/
theorem card_shift_pairs_le (S : Finset ℕ) {x y : ℕ} (hxy : x ≠ y) :
    ((S ×ˢ S).filter fun p => p.1 + y = x + p.2).card ≤
      (differenceStarts S (gap (x, y))).card := by
  classical
  apply card_le_card_of_injOn (fun p => min p.1 p.2)
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
    rw [mem_coe, differenceStarts, mem_filter]; simp only [gap]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨by rw [min_eq_left (by omega)]; exact h1, ?_⟩
      rw [show min p.1 p.2 + (max x y - min x y) = p.2 by omega]; exact h2
    · refine ⟨by rw [min_eq_right (by omega)]; exact h2, ?_⟩
      rw [show min p.1 p.2 + (max x y - min x y) = p.1 by omega]; exact h1
  · intro p hp q hq hpq
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp hq
    simp only at hpq
    ext <;> omega

/-- The roles `y = a`, `y = b` of (10): summing `r_S(|x − y|)` over edges `(x, y)` ending in
`S` costs `|P| + Y` with `Y² ≤ (2|S||P|) · 2(|S| + 3e(S))` (Cauchy–Schwarz). -/
theorem sum_differenceStarts_gap_le (S : Finset ℕ) (P : Finset (ℕ × ℕ)) {D : ℕ}
    (hP : ∀ e ∈ P, e.2 ∈ S ∧ e.1 ≠ e.2 ∧ e.1 ≤ D ∧ e.2 ≤ D) :
    ∃ Y : ℕ, ∑ e ∈ P, (differenceStarts S (gap e)).card ≤ P.card + Y ∧
      Y ^ 2 ≤ (2 * S.card * P.card) * (2 * (S.card + 3 * (additiveQuadruples S).card)) := by
  classical
  set g : ℕ → ℕ := fun d => (differenceStarts S d).card - 1
  refine ⟨∑ e ∈ P, g (gap e), ?_, ?_⟩
  · rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum fun e _ => by simp only [g]; omega
  · have himg : P.image gap ⊆ Icc 1 D := by
      intro d hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      have := hP e he
      simp only [mem_Icc, gap]; omega
    rw [sum_comp (fun d => g d) gap]
    simp_rw [smul_eq_mul]
    calc (∑ d ∈ P.image gap, (P.filter fun e => gap e = d).card * g d) ^ 2
        ≤ (∑ d ∈ P.image gap, (P.filter fun e => gap e = d).card ^ 2) *
            ∑ d ∈ P.image gap, g d ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (2 * S.card * P.card) * (2 * (S.card + 3 * (additiveQuadruples S).card)) := by
        apply Nat.mul_le_mul
        · calc _ ≤ ∑ d ∈ P.image gap, 2 * S.card * (P.filter fun e => gap e = d).card := by
                apply sum_le_sum; intro d _
                rw [sq, mul_comm (2 * S.card)]
                exact Nat.mul_le_mul_left _
                  (card_gap_fiber_le S P (fun e he => (hP e he).1) d)
            _ = 2 * S.card * P.card := by
                rw [← mul_sum, card_eq_sum_card_image gap P]
        · calc _ ≤ ∑ d ∈ Icc 1 D, g d ^ 2 :=
                sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Nat.zero_le _
            _ ≤ _ := sum_sub_one_sq_differenceStarts_le S D

/-- The smaller entries `a` of the pairs `a < b` of `S` with `a + b = j`. -/
def lowerEnds (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter fun a => a < j - a ∧ j - a ∈ S ∧ a ≤ j

/-- An ordered sum representation is diagonal (at most one), or rises, or falls:
`r_S^+(j) ≤ 1 + 2 h_j`. -/
theorem sumReps_le (S : Finset ℕ) (j : ℕ) : sumReps S j ≤ 1 + 2 * (lowerEnds S j).card := by
  classical
  unfold sumReps
  set F := (S ×ˢ S).filter fun p : ℕ × ℕ => p.1 + p.2 = j
  have hdiag : (F.filter fun p => p.1 = p.2).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    simp only [F, mem_filter, mem_product] at hp hq
    ext <;> omega
  have hrise : (F.filter fun p => p.1 < p.2).card ≤ (lowerEnds S j).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      simp only [F, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp
      rw [mem_coe, lowerEnds, mem_filter]
      refine ⟨hp.1.1.1, by omega, ?_, by omega⟩
      rw [show j - p.1 = p.2 by omega]; exact hp.1.1.2
    · intro p hp q hq hpq
      simp only [F, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp hq
      ext <;> omega
  have hfall : (F.filter fun p => p.2 < p.1).card ≤ (lowerEnds S j).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      simp only [F, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp
      rw [mem_coe, lowerEnds, mem_filter]
      refine ⟨hp.1.1.2, by omega, ?_, by omega⟩
      rw [show j - p.2 = p.1 by omega]; exact hp.1.1.1
    · intro p hp q hq hpq
      simp only [F, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp hq
      ext <;> omega
  clear_value F
  have h1 := card_filter_add_card_filter_not (s := F) (fun p => p.1 = p.2)
  have h2 := card_filter_add_card_filter_not (s := F.filter fun p => ¬ p.1 = p.2)
    (fun p => p.1 < p.2)
  rw [filter_filter, filter_filter] at h2
  have h3 : (F.filter fun p => ¬ p.1 = p.2 ∧ p.1 < p.2) = F.filter fun p => p.1 < p.2 := by
    apply filter_congr; intro x _; omega
  have h4 : (F.filter fun p => ¬ p.1 = p.2 ∧ ¬ p.1 < p.2) = F.filter fun p => p.2 < p.1 := by
    apply filter_congr; intro x _; omega
  rw [h3, h4] at h2
  omega

/-- Two pairs of `S` with the same sum form an additive quadruple:
`∑_j C(h_j, 2) ≤ e(S)` over any set of sums. -/
theorem sum_choose_two_lowerEnds_le (S : Finset ℕ) (J : Finset ℕ) :
    ∑ j ∈ J, (lowerEnds S j).card.choose 2 ≤ (additiveQuadruples S).card := by
  classical
  simp_rw [← card_product_filter_lt]
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun x => (x.2.1, x.2.2, x.1 - x.2.2, x.1 - x.2.1))
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_product,
      lowerEnds] at hx
    obtain ⟨-, ⟨⟨⟨ha, h1, h2, h3⟩, ⟨hc, h4, h5, h6⟩⟩, hac⟩⟩ := hx
    rw [mem_coe, mem_additiveQuadruples]
    exact ⟨ha, hc, h5, h2, hac, by omega, by omega, by omega⟩
  · intro x hx y hy hxy
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_product,
      lowerEnds] at hx hy
    obtain ⟨j, a, c⟩ := x
    obtain ⟨j', a', c'⟩ := y
    simp only [Prod.mk.injEq] at hxy hx hy
    have : j = j' := by omega
    subst this
    obtain ⟨rfl, rfl, -⟩ := hxy
    rfl

/-- The role `y = c` of (10): summing `r_S^+(x + y)` over edges `(x, y)` ending in `S` costs
`3|P| + 2Z` with `Z² ≤ (|S||P|) · 2e(S)` (Cauchy–Schwarz). -/
theorem sum_sumReps_edge_le (S : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : ∀ e ∈ P, e.2 ∈ S) :
    ∃ Z : ℕ, ∑ e ∈ P, sumReps S (e.1 + e.2) ≤ 3 * P.card + 2 * Z ∧
      Z ^ 2 ≤ (S.card * P.card) * (2 * (additiveQuadruples S).card) := by
  classical
  set g : ℕ → ℕ := fun j => (lowerEnds S j).card - 1
  set s : ℕ × ℕ → ℕ := fun e => e.1 + e.2
  refine ⟨∑ e ∈ P, g (s e), ?_, ?_⟩
  · rw [card_eq_sum_ones, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun e _ => by have := sumReps_le S (e.1 + e.2); simp only [g, s]; omega
  · rw [sum_comp (fun j => g j) s]
    simp_rw [smul_eq_mul]
    calc (∑ j ∈ P.image s, (P.filter fun e => s e = j).card * g j) ^ 2
        ≤ (∑ j ∈ P.image s, (P.filter fun e => s e = j).card ^ 2) *
            ∑ j ∈ P.image s, g j ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (S.card * P.card) * (2 * (additiveQuadruples S).card) := by
        apply Nat.mul_le_mul
        · calc _ ≤ ∑ j ∈ P.image s, S.card * (P.filter fun e => s e = j).card := by
                apply sum_le_sum; intro j _
                rw [sq, mul_comm S.card]
                apply Nat.mul_le_mul_left
                apply card_le_card_of_injOn Prod.snd
                · intro e he
                  simp only [coe_filter, Set.mem_ofPred_eq] at he
                  exact hP e he.1
                · intro e he f hf hef
                  simp only [coe_filter, Set.mem_ofPred_eq, s] at he hf
                  ext <;> omega
            _ = S.card * P.card := by
                rw [← mul_sum, card_eq_sum_card_image s P]
        · calc _ ≤ ∑ j ∈ P.image s, 2 * (lowerEnds S j).card.choose 2 :=
                sum_le_sum fun j _ => sub_one_sq_le _
            _ = 2 * ∑ j ∈ P.image s, (lowerEnds S j).card.choose 2 := by rw [mul_sum]
            _ ≤ _ := Nat.mul_le_mul_left 2 (sum_choose_two_lowerEnds_le S _)

/-- The eight ordered assignments `(x, a, b, c)` with `a + b = x + c` of a sorted additive
quadruple `p < q < r < s`, `p + s = q + r`: `{a, b}` and `{x, c}` are `{p, s}` and `{q, r}`. -/
def assignment : Fin 8 → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, (p, q, r, s) => (q, p, s, r)
  | 1, (p, q, r, s) => (r, p, s, q)
  | 2, (p, q, r, s) => (q, s, p, r)
  | 3, (p, q, r, s) => (r, s, p, q)
  | 4, (p, q, r, s) => (p, q, r, s)
  | 5, (p, q, r, s) => (s, q, r, p)
  | 6, (p, q, r, s) => (p, r, q, s)
  | 7, (p, q, r, s) => (s, r, q, p)

open scoped Classical in
/-- The edge-free part of (10): triples `(a, b, c)` of an independent `S` with `a ≠ b`
representing `x ∉ S`, where `x` is adjacent to none of them, number at most `8 Q₄`. -/
theorem card_edgeFree_triples_le (G : SimpleGraph ℕ) {U S : Finset ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) :
    ((U ×ˢ (S ×ˢ (S ×ˢ S))).filter fun t : ℕ × ℕ × ℕ × ℕ =>
        t.1 ∉ S ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 + t.2.2.1 = t.1 + t.2.2.2 ∧
        ¬ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.1 t.2.2.1 ∧ ¬ G.Adj t.1 t.2.2.2).card ≤
      8 * (Erdos530Gap103.edgeFreeQuadruples G U).card := by
  classical
  have hsub : ((U ×ˢ (S ×ˢ (S ×ˢ S))).filter fun t : ℕ × ℕ × ℕ × ℕ =>
        t.1 ∉ S ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 + t.2.2.1 = t.1 + t.2.2.2 ∧
        ¬ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.1 t.2.2.1 ∧ ¬ G.Adj t.1 t.2.2.2) ⊆
      (univ ×ˢ Erdos530Gap103.edgeFreeQuadruples G U).image
        fun y => assignment y.1 y.2 := by
    rintro ⟨x, a, b, c⟩ ht
    simp only [mem_filter, mem_product] at ht
    obtain ⟨⟨hx, ha, hb, hc⟩, hxS, hab, hsum, hxa, hxb, hxc⟩ := ht
    have hxa' : x ≠ a := fun h => hxS (h ▸ ha)
    have hxb' : x ≠ b := fun h => hxS (h ▸ hb)
    have hxc' : x ≠ c := fun h => hxS (h ▸ hc)
    -- the four points form an independent set
    have hfree : ∀ u ∈ ({x, a, b, c} : Finset ℕ), ∀ v ∈ ({x, a, b, c} : Finset ℕ),
        u ≠ v → ¬ G.Adj u v := by
      have hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v := fun u hu v hv huv =>
        hind (mem_coe.mpr hu) (mem_coe.mpr hv) huv
      intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | assumption
        | exact fun h => hxa (G.adj_symm h)
        | exact fun h => hxb (G.adj_symm h)
        | exact fun h => hxc (G.adj_symm h)
        | exact hS _ ‹_› _ ‹_› huv
    have hmemU : ∀ u ∈ ({x, a, b, c} : Finset ℕ), u ∈ U := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [hx, hSU ha, hSU hb, hSU hc]
    have hquad : ∀ p q r s : ℕ, ({p, q, r, s} : Finset ℕ) = {x, a, b, c} →
        p < q → q < r → r < s → p + s = q + r →
        (p, q, r, s) ∈ Erdos530Gap103.edgeFreeQuadruples G U := by
      intro p q r s hset hpq hqr hrs hps
      simp only [Erdos530Gap103.edgeFreeQuadruples, mem_filter, mem_additiveQuadruples]
      have hm : ∀ u ∈ ({p, q, r, s} : Finset ℕ), u ∈ U := hset ▸ hmemU
      refine ⟨⟨hm p (by simp), hm q (by simp), hm r (by simp), hm s (by simp),
        hpq, hqr, hrs, hps⟩, ?_⟩
      intro u hu v hv huv
      rw [hset] at hu hv
      exact hfree u hu v hv huv
    simp only [mem_image, mem_product, mem_univ, true_and, Prod.exists]
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hxc' with h2 | h2
    · rcases lt_or_gt_of_ne hxa' with h3 | h3
      · exact ⟨4, x, a, b, c, hquad _ _ _ _ rfl h3 h1 (by omega) (by omega),
          rfl⟩
      · exact ⟨0, a, x, c, b, hquad _ _ _ _ (by ext; simp only [mem_insert, mem_singleton]; omega) h3 (by omega) (by omega)
          (by omega), rfl⟩
    · rcases lt_or_gt_of_ne (show c ≠ a by omega) with h3 | h3
      · exact ⟨5, c, a, b, x, hquad _ _ _ _ (by ext; simp only [mem_insert, mem_singleton]; omega) h3 h1 (by omega) (by omega),
          rfl⟩
      · exact ⟨1, a, c, x, b, hquad _ _ _ _ (by ext; simp only [mem_insert, mem_singleton]; omega) h3 (by omega) (by omega)
          (by omega), rfl⟩
    · rcases lt_or_gt_of_ne hxb' with h3 | h3
      · exact ⟨6, x, b, a, c, hquad _ _ _ _ (by ext; simp only [mem_insert, mem_singleton]; omega) h3 h1 (by omega) (by omega),
          rfl⟩
      · exact ⟨2, b, x, c, a, hquad _ _ _ _ (by ext; simp only [mem_insert, mem_singleton]; omega) h3 (by omega) (by omega)
          (by omega), rfl⟩
    · rcases lt_or_gt_of_ne (show c ≠ b by omega) with h3 | h3
      · exact ⟨7, c, b, a, x, hquad _ _ _ _ (by ext; simp only [mem_insert, mem_singleton]; omega) h3 h1 (by omega) (by omega),
          rfl⟩
      · exact ⟨3, b, c, x, a, hquad _ _ _ _ (by ext; simp only [mem_insert, mem_singleton]; omega) h3 (by omega) (by omega)
          (by omega), rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by rw [card_product, card_univ, Fintype.card_fin]

/-- `R_S(x)`: the triples `(a, b, c) ∈ S³` with `a + b − c = x`. -/
def tripleReps (S : Finset ℕ) (x : ℕ) : ℕ :=
  ((S ×ˢ (S ×ˢ S)).filter fun t => t.1 + t.2.1 = x + t.2.2).card

/-- An independent `S ⊆ U` has only edge-free additive quadruples: `e(S) ≤ Q₄`. -/
theorem additiveQuadruples_subset_edgeFree (G : SimpleGraph ℕ) {U S : Finset ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) :
    additiveQuadruples S ⊆ Erdos530Gap103.edgeFreeQuadruples G U := by
  classical
  intro q hq
  obtain ⟨p, a, b, c⟩ := q
  simp only [mem_additiveQuadruples] at hq
  obtain ⟨hp, ha, hb, hc, h⟩ := hq
  simp only [Erdos530Gap103.edgeFreeQuadruples, mem_filter, mem_additiveQuadruples]
  refine ⟨⟨hSU hp, hSU ha, hSU hb, hSU hc, h⟩, Set.Pairwise.mono ?_ hind⟩
  intro u hu
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> assumption

open scoped Classical in
/-- **(10), combinatorial part.** Splitting the triples by `a = b`, no edge at `x`, or an edge
from `x` to `a`, `b` or `c`. -/
theorem sum_tripleReps_le (G : SimpleGraph ℕ) {U S : Finset ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) :
    ∑ x ∈ U \ S, tripleReps S x ≤
      ∑ a ∈ S, sumReps U (a + a) + 8 * (Erdos530Gap103.edgeFreeQuadruples G U).card +
        2 * ∑ e ∈ (Erdos530Gap103.adjacentPairs G U).filter (fun e => e.2 ∈ S),
          ((S ×ˢ S).filter fun p => p.1 + e.2 = e.1 + p.2).card +
        ∑ e ∈ (Erdos530Gap103.adjacentPairs G U).filter (fun e => e.2 ∈ S),
          sumReps S (e.1 + e.2) := by
  classical
  set P := (Erdos530Gap103.adjacentPairs G U).filter (fun e => e.2 ∈ S)
  set W := ((U \ S) ×ˢ (S ×ˢ (S ×ˢ S))).filter fun t : ℕ × ℕ × ℕ × ℕ =>
    t.2.1 + t.2.2.1 = t.1 + t.2.2.2 with hW
  have hWcard : ∑ x ∈ U \ S, tripleReps S x = W.card := by
    rw [hW, card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [tripleReps, card_filter]
  rw [hWcard]
  have hmemW : ∀ t ∈ W, t.1 ∈ U ∧ t.1 ∉ S ∧ t.2.1 ∈ S ∧ t.2.2.1 ∈ S ∧ t.2.2.2 ∈ S ∧
      t.2.1 + t.2.2.1 = t.1 + t.2.2.2 := by
    intro t ht
    simp only [hW, mem_filter, mem_product, mem_sdiff] at ht
    exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2.1, ht.1.2.2.1, ht.1.2.2.2, ht.2⟩
  -- the five parts
  set W1 := W.filter fun t => t.2.1 = t.2.2.1
  set W2 := W.filter fun t => t.2.1 ≠ t.2.2.1 ∧
    ¬ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.1 t.2.2.1 ∧ ¬ G.Adj t.1 t.2.2.2
  set W3 := W.filter fun t => G.Adj t.1 t.2.1
  set W4 := W.filter fun t => G.Adj t.1 t.2.2.1
  set W5 := W.filter fun t => G.Adj t.1 t.2.2.2
  have hcover : W ⊆ W1 ∪ W2 ∪ W3 ∪ W4 ∪ W5 := by
    intro t ht
    simp only [W1, W2, W3, W4, W5, mem_union, mem_filter]
    by_cases h1 : t.2.1 = t.2.2.1
    · tauto
    by_cases h3 : G.Adj t.1 t.2.1
    · tauto
    by_cases h4 : G.Adj t.1 t.2.2.1
    · tauto
    by_cases h5 : G.Adj t.1 t.2.2.2
    · tauto
    left; left; left; right; exact ⟨ht, h1, h3, h4, h5⟩
  have hP : ∀ x a, x ∈ U → a ∈ S → G.Adj x a → (x, a) ∈ P := by
    intro x a hx ha hadj
    simp only [P, Erdos530Gap103.adjacentPairs, mem_filter, mem_product]
    exact ⟨⟨⟨hx, hSU ha⟩, hadj⟩, ha⟩
  have h1 : W1.card ≤ ∑ a ∈ S, sumReps U (a + a) := by
    rw [card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := S)
      (fun t ht => (hmemW t (mem_filter.mp ht).1).2.2.1)]
    refine sum_le_sum fun a _ => ?_
    unfold sumReps
    apply card_le_card_of_injOn (fun t => (t.1, t.2.2.2))
    · intro t ht
      simp only [mem_coe, mem_filter] at ht
      obtain ⟨⟨htW, hab⟩, hta⟩ := ht
      obtain ⟨hx, -, -, -, hc, hs⟩ := hmemW t htW
      simp only [mem_coe, mem_filter, mem_product]
      exact ⟨⟨hx, hSU hc⟩, by rw [← hs, ← hab, hta]⟩
    · intro t ht s hs hts
      simp only [mem_coe, mem_filter] at ht hs
      simp only [Prod.mk.injEq] at hts
      obtain ⟨x, a', b', c⟩ := t
      obtain ⟨y, a'', b'', d⟩ := s
      simp only at ht hs hts ⊢
      obtain ⟨⟨-, h1⟩, h2⟩ := ht
      obtain ⟨⟨-, h3⟩, h4⟩ := hs
      obtain ⟨rfl, rfl⟩ := hts
      subst h2; subst h4; subst h1; subst h3; rfl
  have h2 : W2.card ≤ 8 * (Erdos530Gap103.edgeFreeQuadruples G U).card := by
    refine le_trans (card_le_card ?_) (card_edgeFree_triples_le G hSU hind)
    intro t ht
    simp only [W2, mem_filter] at ht
    obtain ⟨htW, hab, hxa, hxb, hxc⟩ := ht
    obtain ⟨hx, hxS, ha, hb, hc, hs⟩ := hmemW t htW
    simp only [mem_filter, mem_product]
    exact ⟨⟨hx, ha, hb, hc⟩, hxS, hab, hs, hxa, hxb, hxc⟩
  have h3 : W3.card ≤ ∑ e ∈ P, ((S ×ˢ S).filter fun p => p.1 + e.2 = e.1 + p.2).card := by
    rw [card_eq_sum_card_fiberwise (f := fun t => (t.1, t.2.1)) (t := P) (fun t ht => by
      obtain ⟨htW, hadj⟩ := mem_filter.mp ht
      obtain ⟨hx, -, ha, -⟩ := hmemW t htW
      exact hP _ _ hx ha hadj)]
    refine sum_le_sum fun e _ => ?_
    apply card_le_card_of_injOn (fun t => (t.2.2.1, t.2.2.2))
    · intro t ht
      simp only [W3, mem_coe, mem_filter] at ht
      obtain ⟨⟨htW, -⟩, hte⟩ := ht
      obtain ⟨-, -, -, hb, hc, hs⟩ := hmemW t htW
      simp only [mem_coe, mem_filter, mem_product]
      refine ⟨⟨hb, hc⟩, ?_⟩
      rw [← hte]; simp only; omega
    · intro t ht s hs hts
      simp only [W3, mem_coe, mem_filter] at ht hs
      obtain ⟨x, a, b, c⟩ := t
      obtain ⟨y, a', b', d⟩ := s
      simp only [Prod.mk.injEq] at ht hs hts ⊢
      obtain ⟨-, rfl⟩ := ht
      obtain ⟨-, hy⟩ := hs
      simp only [Prod.mk.injEq] at hy
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨hy1.symm, hy2.symm, hts.1, hts.2⟩
  have h4 : W4.card ≤ ∑ e ∈ P, ((S ×ˢ S).filter fun p => p.1 + e.2 = e.1 + p.2).card := by
    rw [card_eq_sum_card_fiberwise (f := fun t => (t.1, t.2.2.1)) (t := P) (fun t ht => by
      obtain ⟨htW, hadj⟩ := mem_filter.mp ht
      obtain ⟨hx, -, -, hb, -⟩ := hmemW t htW
      exact hP _ _ hx hb hadj)]
    refine sum_le_sum fun e _ => ?_
    apply card_le_card_of_injOn (fun t => (t.2.1, t.2.2.2))
    · intro t ht
      simp only [W4, mem_coe, mem_filter] at ht
      obtain ⟨⟨htW, -⟩, hte⟩ := ht
      obtain ⟨-, -, ha, -, hc, hs⟩ := hmemW t htW
      simp only [mem_coe, mem_filter, mem_product]
      refine ⟨⟨ha, hc⟩, ?_⟩
      rw [← hte]; simp only; omega
    · intro t ht s hs hts
      simp only [W4, mem_coe, mem_filter] at ht hs
      obtain ⟨x, a, b, c⟩ := t
      obtain ⟨y, a', b', d⟩ := s
      simp only [Prod.mk.injEq] at ht hs hts ⊢
      obtain ⟨-, rfl⟩ := ht
      obtain ⟨-, hy⟩ := hs
      simp only [Prod.mk.injEq] at hy
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨hy1.symm, hts.1, hy2.symm, hts.2⟩
  have h5 : W5.card ≤ ∑ e ∈ P, sumReps S (e.1 + e.2) := by
    rw [card_eq_sum_card_fiberwise (f := fun t => (t.1, t.2.2.2)) (t := P) (fun t ht => by
      obtain ⟨htW, hadj⟩ := mem_filter.mp ht
      obtain ⟨hx, -, -, -, hc, -⟩ := hmemW t htW
      exact hP _ _ hx hc hadj)]
    refine sum_le_sum fun e _ => ?_
    unfold sumReps
    apply card_le_card_of_injOn (fun t => (t.2.1, t.2.2.1))
    · intro t ht
      simp only [W5, mem_coe, mem_filter] at ht
      obtain ⟨⟨htW, -⟩, hte⟩ := ht
      obtain ⟨-, -, ha, hb, -, hs⟩ := hmemW t htW
      simp only [mem_coe, mem_filter, mem_product]
      refine ⟨⟨ha, hb⟩, ?_⟩
      rw [← hte]; exact hs
    · intro t ht s hs hts
      simp only [W5, mem_coe, mem_filter] at ht hs
      obtain ⟨x, a, b, c⟩ := t
      obtain ⟨y, a', b', d⟩ := s
      simp only [Prod.mk.injEq] at ht hs hts ⊢
      obtain ⟨-, rfl⟩ := ht
      obtain ⟨-, hy⟩ := hs
      simp only [Prod.mk.injEq] at hy
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨hy1.symm, hts.1, hts.2, hy2.symm⟩
  calc W.card ≤ (W1 ∪ W2 ∪ W3 ∪ W4 ∪ W5).card := card_le_card hcover
    _ ≤ W1.card + W2.card + W3.card + W4.card + W5.card := by
      refine (card_union_le _ _).trans ?_
      refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
      exact Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by omega

/-- `X ≥ 0` and `X² ≤ c² t^116` give `X ≤ c t^58`. -/
private lemma le_of_sq_le_116 {X c t : ℝ} (hc : 0 ≤ c) (h : X ^ 2 ≤ c ^ 2 * t ^ 116) :
    X ≤ c * t ^ 58 := by
  have h' : X ^ 2 ≤ (c * t ^ 58) ^ 2 := by rw [mul_pow, ← pow_mul]; exact h
  exact abs_le_of_sq_le_sq' h' (by positivity) |>.2

/-- **(10).** `∑_{x ∈ U ∖ S} R_S(x) ≤ 568 m^(29/16)` for an independent `S ⊆ U`, from (9),
the edge count `hedges` and the quadruple count `hquads`. -/
theorem sum_tripleReps_le_568 {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) :
    ((∑ x ∈ U \ S, tripleReps S x : ℕ) : ℝ) ≤ 568 * Real.sqrt M ^ (29 / 16 : ℝ) := by
  classical
  have hc := sum_tripleReps_le G hSU hind
  set P := (Erdos530Gap103.adjacentPairs G U).filter (fun e => e.2 ∈ S) with hPdef
  have hD : ∀ a ∈ U, a ≤ M := fun a ha => (mem_Icc.mp (hU ha)).2
  -- the diagonal part
  have hA : (∑ a ∈ S, sumReps U (a + a)) ^ 2 ≤
      S.card * ∑ y ∈ range (2 * M + 1), sumReps U y ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq (s := S) (f := fun a => sumReps U (a + a))).trans (Nat.mul_le_mul_left _ ?_)
    rw [← sum_image (g := fun a => a + a) (f := fun y => sumReps U y ^ 2)
      (fun a _ b _ h => by simp only at h; omega)]
    apply sum_le_sum_of_subset
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have := hD a (hSU ha)
    rw [mem_range]; omega
  have h496 := sum_sq_sumReps_le_496 hm hU hn hedges hquads (2 * M + 1)
  -- the edges into `S`
  have hPsub : P ⊆ Erdos530Gap103.adjacentPairs G U := filter_subset _ _
  have hPprop : ∀ e ∈ P, e.2 ∈ S ∧ e.1 ≠ e.2 ∧ e.1 ≤ M ∧ e.2 ≤ M := by
    intro e he
    simp only [hPdef, Erdos530Gap103.adjacentPairs, mem_filter, mem_product] at he
    exact ⟨he.2, G.ne_of_adj he.1.2, hD _ he.1.1.1, hD _ he.1.1.2⟩
  obtain ⟨Y, hY1, hY2⟩ := sum_differenceStarts_gap_le S P hPprop
  have hB : ∑ e ∈ P, ((S ×ˢ S).filter fun p => p.1 + e.2 = e.1 + p.2).card ≤ P.card + Y :=
    (sum_le_sum fun e he => card_shift_pairs_le S (hPprop e he).2.1).trans hY1
  obtain ⟨Z, hZ1, hZ2⟩ := sum_sumReps_edge_le S P fun e he => (hPprop e he).1
  have heS := card_le_card (additiveQuadruples_subset_edgeFree G hSU hind)
  have hSc := card_le_card hSU
  have hPc := card_le_card hPsub
  -- the counting step, in `ℕ`
  generalize ∑ x ∈ U \ S, tripleReps S x = T at hc ⊢
  generalize ∑ a ∈ S, sumReps U (a + a) = A at hc hA
  generalize ∑ y ∈ range (2 * M + 1), sumReps U y ^ 2 = R at hA h496
  generalize ∑ e ∈ P, ((S ×ˢ S).filter fun p => p.1 + e.2 = e.1 + p.2).card = B at hc hB
  generalize ∑ e ∈ P, sumReps S (e.1 + e.2) = C at hc hZ1
  generalize (additiveQuadruples S).card = eN at heS hY2 hZ2
  generalize (Erdos530Gap103.edgeFreeQuadruples G U).card = qN at heS hc hquads
  generalize P.card = pN at hB hZ1 hY2 hZ2 hPc
  generalize S.card = sN at hA hY2 hZ2 hSc
  generalize (Erdos530Gap103.adjacentPairs G U).card = aN at hPc hedges
  generalize U.card = uN at hSc hn
  have hT : T ≤ A + 8 * qN + 2 * (pN + Y) + (3 * pN + 2 * Z) := by omega
  have hTr : (T : ℝ) ≤ A + 8 * qN + 2 * (pN + Y) + (3 * pN + 2 * Z) := by exact_mod_cast hT
  have hAr0 : (A : ℝ) ^ 2 ≤ sN * R := by exact_mod_cast hA
  have hY2r : (Y : ℝ) ^ 2 ≤ (2 * sN * pN) * (2 * (sN + 3 * eN)) := by exact_mod_cast hY2
  have hZ2r : (Z : ℝ) ^ 2 ≤ (sN * pN) * (2 * eN) := by exact_mod_cast hZ2
  have heSr : (eN : ℝ) ≤ qN := by exact_mod_cast heS
  have hSr : (sN : ℝ) ≤ uN := by exact_mod_cast hSc
  have hPr : (pN : ℝ) ≤ aN := by exact_mod_cast hPc
  have hs0 : (0 : ℝ) ≤ sN := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ pN := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eN := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  clear hc hA hY2 hZ2 heS hSc hPc hT hB hZ1 hY1 hPprop hPdef
  -- pass to `t = m^(1/32)`
  obtain ⟨ht, h32, h69, -, h58, hL⟩ := root_facts hm
  set t := Real.sqrt M ^ (1 / 32 : ℝ)
  set L : ℝ := (level532 (Real.sqrt M) : ℝ)
  rw [h58]
  rw [h69] at h496
  rw [h32] at hn hedges hquads
  have ht0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have ht5 : (2 : ℝ) ^ 5 ≤ t ^ 5 := by
    have : ((2 : ℝ) ^ 8) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht 5
    linarith [show ((2 : ℝ) ^ 8) ^ 5 ≥ 2 ^ 5 by norm_num]
  have ht15 : (2 : ℝ) ^ 10 ≤ t ^ 15 := by
    have : ((2 : ℝ) ^ 8) ^ 15 ≤ t ^ 15 := pow_le_pow_left₀ (by norm_num) ht 15
    linarith [show ((2 : ℝ) ^ 8) ^ 15 ≥ 2 ^ 10 by norm_num]
  have hs : (sN : ℝ) ≤ 2 * t ^ 32 := hSr.trans hn
  have hp : (pN : ℝ) ≤ 4 * t ^ 37 := by
    have h2 : 2 * t ^ 32 * L ≤ 2 * t ^ 32 * (2 * t ^ 5) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have e : 2 * t ^ 32 * (2 * t ^ 5) = 4 * t ^ 37 := by ring
    linarith
  have hq : (qN : ℝ) ≤ 5 * t ^ 47 := by
    have hL3 : L ^ 3 ≤ (2 * t ^ 5) ^ 3 := pow_le_pow_left₀ hL0 hL 3
    have hL2 : L ^ 2 ≤ (2 * t ^ 5) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    have e1 : (2 * t ^ 5) ^ 3 = 8 * t ^ 15 := by ring
    have e2 : (2 * t ^ 5) ^ 2 = 4 * t ^ 10 := by ring
    rw [e1] at hL3
    rw [e2] at hL2
    have h2 : 32 * t ^ 10 ≤ t ^ 15 := by
      have : t ^ 10 * 2 ^ 5 ≤ t ^ 10 * t ^ 5 := mul_le_mul_of_nonneg_left ht5 (by positivity)
      have e : t ^ 15 = t ^ 10 * t ^ 5 := by ring
      linarith
    have h1 : L ^ 3 + 8 * L ^ 2 ≤ 9 * t ^ 15 := by linarith
    have h3 : 2 * t ^ 32 * (L ^ 3 + 8 * L ^ 2) ≤ 2 * t ^ 32 * (9 * t ^ 15) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 2 * t ^ 32 * (9 * t ^ 15) = 18 * t ^ 47 := by ring
    linarith
  have heS : (eN : ℝ) ≤ 5 * t ^ 47 := heSr.trans hq
  -- the three square roots
  have hAr : (A : ℝ) ≤ 1 * t ^ 58 := by
    apply le_of_sq_le_116 (by norm_num)
    have h2 : (sN : ℝ) * R ≤ (2 * t ^ 32) * (496 * t ^ 69) :=
      mul_le_mul hs h496 hR0 (by positivity)
    have h3 : 992 * t ^ 101 ≤ t ^ 15 * t ^ 101 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e1 : (2 * t ^ 32) * (496 * t ^ 69) = 992 * t ^ 101 := by ring
    have e2 : (1 : ℝ) ^ 2 * t ^ 116 = t ^ 15 * t ^ 101 := by ring
    linarith
  have hYr : (Y : ℝ) ≤ 24 * t ^ 58 := by
    apply le_of_sq_le_116 (by norm_num)
    have h2 : (2 * (sN : ℝ) * pN) * (2 * (sN + 3 * eN)) ≤
        (2 * (2 * t ^ 32) * (4 * t ^ 37)) * (2 * (2 * t ^ 32 + 3 * (5 * t ^ 47))) := by
      gcongr
    have h3 : t ^ 101 ≤ t ^ 116 := pow_le_pow_right₀ ht1 (by norm_num)
    have h4 : (2 * (2 * t ^ 32) * (4 * t ^ 37)) * (2 * (2 * t ^ 32 + 3 * (5 * t ^ 47))) =
        64 * t ^ 101 + 480 * t ^ 116 := by ring
    have e : (24 : ℝ) ^ 2 * t ^ 116 = 576 * t ^ 116 := by norm_num
    have h0 : (0 : ℝ) ≤ t ^ 116 := by positivity
    linarith
  have hZr : (Z : ℝ) ≤ 9 * t ^ 58 := by
    apply le_of_sq_le_116 (by norm_num)
    have h2 : ((sN : ℝ) * pN) * (2 * eN) ≤ ((2 * t ^ 32) * (4 * t ^ 37)) * (2 * (5 * t ^ 47)) := by
      gcongr
    have h4 : ((2 * t ^ 32) * (4 * t ^ 37)) * (2 * (5 * t ^ 47)) = 80 * t ^ 116 := by ring
    have e : (9 : ℝ) ^ 2 * t ^ 116 = 81 * t ^ 116 := by norm_num
    have h0 : (0 : ℝ) ≤ t ^ 116 := by positivity
    linarith
  have h47 : t ^ 47 ≤ t ^ 58 := pow_le_pow_right₀ ht1 (by norm_num)
  have h37 : t ^ 37 ≤ t ^ 58 := pow_le_pow_right₀ ht1 (by norm_num)
  linarith

end ErdosSwarm.Erdos530Gap78
