import ErdosSwarm.Erdos530Gap96.Data
import ErdosSwarm.Erdos530Gap103.Data
import Mathlib.Data.Nat.Choose.Cast

/-!
# W1: the representation bounds (3) and (4) of the 24/25 plan (Erdős #530)

`experiments/erdos530/upper-deletion-sharper/NOTES.md` §2, (3) and (4), at the fixed level
`L = level96 = 2^46` of `PLAN.md`. Let `S ⊆ U` be independent in `G`, with `|U| ≤ 401√M` and
`4·e₄ ≤ 401√M(L³ + 8L²)`, where `e₄` counts the edge-free additive quadruples of `U`.

* Every additive quadruple of `S` is edge-free, so `e₄(S) ≤ e₄` (`card_additiveQuadruples_le`).
* (3): the comparison of the accepted `sum_choose_two_differenceStarts_le` gives
  `Σ_{d>0} C(r_S(d), 2) ≤ |S| + 3e₄(S) ≤ V = 4·401·m·L³`, with `m = √M`.
* (4), differences: `C(r_S(d), 2) ≤ V`, so `r_S(d) ≤ J = 64√m L^(3/2)`.
* (4), sums: two unordered off-diagonal pairs with the same sum form an additive quadruple, so
  their number `k` has `C(k, 2) ≤ e₄(S)`, and the ordered count is at most `2k + 1 ≤ J`.

The main statement `rep_bounds` is the statement of `Plan.lean`, unchanged.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)

noncomputable section

set_option exponentiation.threshold 1024

/- ## Counting -/

/-- `r_S(d)` counts the lower endpoints `b ∈ S` with `b + d ∈ S`. -/
theorem diffCount_eq_card_differenceStarts (S : Finset ℕ) (d : ℕ) :
    diffCount S d = (differenceStarts S d).card := by
  rw [diffCount, differenceStarts]
  refine card_nbij' (fun p => p.2) (fun b => (b + d, b)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hp.1.2, hp.2 ▸ hp.1.1⟩
  · intro b hb
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hb ⊢
    exact ⟨⟨hb.2, hb.1⟩, trivial⟩
  · rintro ⟨a, b⟩ hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
    simp [hp.2]
  · intro b _
    rfl

/-- Every additive quadruple of an independent `S ⊆ U` is an edge-free quadruple of `U`. -/
theorem card_additiveQuadruples_le {U S : Finset ℕ} {G : SimpleGraph ℕ} (hS : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) :
    (additiveQuadruples S).card ≤ (edgeFreeQuadruples G U).card := by
  classical
  apply card_le_card
  rintro ⟨a, b, c, f⟩ hq
  rw [mem_additiveQuadruples] at hq
  obtain ⟨ha, hb, hc, hf, h⟩ := hq
  unfold edgeFreeQuadruples
  rw [mem_filter, mem_additiveQuadruples]
  refine ⟨⟨hS ha, hS hb, hS hc, hS hf, h⟩, Set.Pairwise.mono ?_ hind⟩
  intro x hx
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- (3) in `ℕ`: the comparisons of representations of positive differences up to any cutoff. -/
theorem sum_choose_two_diffCount_le (S : Finset ℕ) (D : ℕ) :
    ∑ d ∈ (range (D + 1)).filter (0 < ·), (diffCount S d).choose 2 ≤
      S.card + 3 * (additiveQuadruples S).card := by
  have h : (range (D + 1)).filter (0 < ·) = Icc 1 D := by
    ext d
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [h]
  simpa only [diffCount_eq_card_differenceStarts] using sum_choose_two_differenceStarts_le S D

/-- One positive difference. -/
theorem choose_two_diffCount_le (S : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    (diffCount S d).choose 2 ≤ S.card + 3 * (additiveQuadruples S).card := by
  refine le_trans ?_ (sum_choose_two_diffCount_le S d)
  exact single_le_sum (f := fun d => (diffCount S d).choose 2) (fun _ _ => Nat.zero_le _)
    (by simp [mem_filter, mem_range, hd])

/-- The lower ends `x < j − x` of the off-diagonal pairs of `S` with sum `j`. -/
def sumStarts (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter fun x => x + x < j ∧ j - x ∈ S

/-- The ordered pairs of sum `j`: each off-diagonal pair twice, and at most one diagonal pair. -/
theorem sumCount_le (S : Finset ℕ) (j : ℕ) :
    sumCount S j ≤ 2 * (sumStarts S j).card + 1 := by
  classical
  have hsub : (S ×ˢ S).filter (fun p => p.1 + p.2 = j) ⊆
      ((sumStarts S j).image fun x => (x, j - x)) ∪
        ((sumStarts S j).image fun x => (j - x, x)) ∪ {(j / 2, j / 2)} := by
    rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    simp only [mem_union, mem_image, mem_singleton, sumStarts, mem_filter, Prod.mk.injEq]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl ⟨a, ⟨ha, by omega, by rwa [show j - a = b by omega]⟩, rfl, by omega⟩)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (Or.inr ⟨b, ⟨hb, by omega, by rwa [show j - b = a by omega]⟩, by omega, rfl⟩)
  calc sumCount S j ≤ (((sumStarts S j).image fun x => (x, j - x)) ∪
        ((sumStarts S j).image fun x => (j - x, x)) ∪ {(j / 2, j / 2)}).card := card_le_card hsub
    _ ≤ (sumStarts S j).card + (sumStarts S j).card + 1 := by
      refine (card_union_le _ _).trans ?_
      rw [card_singleton]
      exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add card_image_le
        card_image_le)) 1
    _ = 2 * (sumStarts S j).card + 1 := by ring

/-- Two off-diagonal pairs with the same sum form an additive quadruple. -/
theorem choose_two_sumStarts_le (S : Finset ℕ) (j : ℕ) :
    (sumStarts S j).card.choose 2 ≤ (additiveQuadruples S).card := by
  rw [← card_product_filter_lt]
  apply card_le_card_of_injOn (fun p => (p.1, p.2, j - p.2, j - p.1))
  · rintro ⟨x, y⟩ h
    simp only [coe_filter, mem_product, sumStarts, mem_filter, Set.mem_ofPred_eq] at h
    obtain ⟨⟨⟨hx, hxj, hx'⟩, ⟨hy, hyj, hy'⟩⟩, hxy⟩ := h
    simp only [mem_coe, mem_additiveQuadruples]
    exact ⟨hx, hy, hy', hx', hxy, by omega, by omega, by omega⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    rfl

/- ## Real arithmetic -/

/-- From `C(n, 2) ≤ 1604 X²` and `X ≥ 1`: `n ≤ 64 X`. -/
theorem le_of_choose_two_le_diff {n : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (h : (n.choose 2 : ℝ) ≤ 1604 * X ^ 2) : (n : ℝ) ≤ 64 * X := by
  rw [Nat.cast_choose_two ℝ] at h
  by_contra! hc
  have h1 : (0 : ℝ) < n - 64 * X := by linarith
  have h2 : (0 : ℝ) ≤ 64 * X - 1 := by linarith
  nlinarith [mul_pos h1 (show (0 : ℝ) < n by linarith), mul_nonneg h2 (show (0 : ℝ) ≤ X by linarith)]

/-- From `C(k, 2) ≤ 201 X²` and `X ≥ 1`: `2k + 1 ≤ 64 X`. -/
theorem le_of_choose_two_le_sum {k : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (h : (k.choose 2 : ℝ) ≤ 201 * X ^ 2) : 2 * (k : ℝ) + 1 ≤ 64 * X := by
  rw [Nat.cast_choose_two ℝ] at h
  by_contra! hc
  have h1 : (0 : ℝ) < 2 * k + 1 - 64 * X := by linarith
  have h2 : (0 : ℝ) ≤ 64 * X - 3 := by linarith
  nlinarith [mul_pos h1 (show (0 : ℝ) < 2 * k + 1 + 64 * X - 4 by linarith),
    mul_nonneg h2 (show (0 : ℝ) ≤ X by linarith)]

/-- `multBound m = 64 X` with `X = √m L^(3/2)`, `X² = m L³` and `X ≥ 1` for `m ≥ 1`. -/
theorem multBound_eq {m : ℝ} (hm : 1 ≤ m) :
    multBound m = 64 * (Real.sqrt m * (level96 : ℝ) ^ (3 / 2 : ℝ)) ∧
      (Real.sqrt m * (level96 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = m * (level96 : ℝ) ^ 3 ∧
      1 ≤ Real.sqrt m * (level96 : ℝ) ^ (3 / 2 : ℝ) := by
  have hL : (1 : ℝ) ≤ level96 := by simp [level96]
  refine ⟨by rw [multBound, mul_assoc], ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast ((level96 : ℝ) ^ (3 / 2 : ℝ)),
      ← Real.rpow_mul (by linarith)]
    norm_num
  · have h1 : 1 ≤ Real.sqrt m := by rw [Real.one_le_sqrt]; exact hm
    have h2 : 1 ≤ (level96 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
    nlinarith

/- ## W1 -/

/-- **W1.** (3) and (4): the representation bounds of an independent set of a terminal graph. -/
theorem rep_bounds {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M) (hS : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ))
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2)) :
    (∑ d ∈ (range (M + 1)).filter (0 < ·), ((diffCount S d).choose 2 : ℝ)) ≤
        repBound (Real.sqrt M) ∧
      (∀ d, 0 < d → (diffCount S d : ℝ) ≤ multBound (Real.sqrt M)) ∧
      ∀ j, (sumCount S j : ℝ) ≤ multBound (Real.sqrt M) := by
  -- `hU` is part of the plan's statement; the bounds do not use it.
  have _ := hU
  set m := Real.sqrt M with hm_def
  set L : ℝ := (level96 : ℝ) with hL_def
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ (by norm_num)) hm
  have hL : L = 2 ^ 46 := by simp [hL_def, level96]; norm_num
  -- the quadruples of `S`
  have he : ((additiveQuadruples S).card : ℝ) ≤ (edgeFreeQuadruples G U).card := by
    exact_mod_cast card_additiveQuadruples_le hS hind
  have hSn : (S.card : ℝ) ≤ 401 * m := by
    have : (S.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card hS
    rw [width] at hn
    linarith
  rw [width] at hquads
  -- `|S| + 3e₄(S) ≤ V`
  have hL3 : 401 * m * (1 + 3 / 4 * (L ^ 3 + 8 * L ^ 2)) ≤ 401 * m * (4 * L ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hL]; norm_num
  have hV : (S.card : ℝ) + 3 * (additiveQuadruples S).card ≤ 1604 * m * L ^ 3 := by
    nlinarith
  have hrep : repBound m = 1604 * m * L ^ 3 := by rw [repBound, width]; ring
  obtain ⟨hJ, hX2, hX1⟩ := multBound_eq hm1
  set X := Real.sqrt m * L ^ (3 / 2 : ℝ) with hX_def
  refine ⟨?_, ?_, ?_⟩
  · rw [hrep]
    have h := sum_choose_two_diffCount_le S M
    have h' : (∑ d ∈ (range (M + 1)).filter (0 < ·), ((diffCount S d).choose 2 : ℝ)) ≤
        (S.card : ℝ) + 3 * (additiveQuadruples S).card := by exact_mod_cast h
    linarith
  · intro d hd
    rw [hJ]
    apply le_of_choose_two_le_diff hX1
    have h : (((diffCount S d).choose 2 : ℕ) : ℝ) ≤ (S.card : ℝ) + 3 * (additiveQuadruples S).card := by
      exact_mod_cast choose_two_diffCount_le S hd
    rw [hX2]
    linarith
  · intro j
    rw [hJ]
    have h1 : (sumCount S j : ℝ) ≤ 2 * ((sumStarts S j).card : ℝ) + 1 := by
      exact_mod_cast sumCount_le S j
    refine h1.trans (le_of_choose_two_le_sum hX1 ?_)
    have h2 : (((sumStarts S j).card.choose 2 : ℕ) : ℝ) ≤ (additiveQuadruples S).card := by
      exact_mod_cast choose_two_sumStarts_le S j
    have hL2 : 401 * m * (L ^ 3 + 8 * L ^ 2) ≤ 401 * m * (804 / 401 * L ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hL]; norm_num
    rw [hX2]
    nlinarith

end

end ErdosSwarm.Erdos530Gap96
