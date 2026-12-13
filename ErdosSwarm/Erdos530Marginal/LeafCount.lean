import ErdosSwarm.Erdos530Gap93.FinalRules

/-!
# T4b: the final leaf count and both cover costs (Erdős #530, marginal plan)

Brief T4b of `PLAN.md`. Write `m = √M`, `μ = m^(1/8)` and `A = 24`. Let `C` be a container
with `|C| ≤ 24 m`, and suppose every leaf of Gap93's final refinement of `C`, at any level `L`,
has a record of at most `288 m / μ` sites (`TerminalBudget`'s record conclusion,
`12 · 24 / μ · m`). Replay (`final_rules.replay`) identifies each leaf from its record, a
subset of `C` (`final_rules.path`). The weighted count of `retained_leaf_count` at
`r = 12/μ` then bounds the number of leaves by `exp(288 m/μ · (1 + log μ))`
(`leaf_count_of_records`).

With `x = μ ≥ 2^64` the outer cost of `Plan.lean` (`outerCost`, written out literally here)
is `x⁷ (362 + 450 log x)`, so the total log cost is at most `x⁷ (650 + 738 log x)`.
Since `log x ≤ x / 2^64 + 63`, this plus `log (M + 1) ≤ 1 + 16 log x` stays below the tail
exponent `3/400000000 · m = 3/400000000 · x⁸` (the rate `2 g²/24` at `g = 3/10000`):
`leaf_count_cost`. `upper-push/finite.py` puts the normalized log count below
`1.2·10⁻¹⁵`; the bound here is the cruder `48907 / 2^64 < 2.7·10⁻¹⁵`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open scoped Classical

noncomputable section

/-- The final leaves of `C` at any level, if each record has at most `F` sites: for
`0 < r ≤ 1` with `r |C| ≤ F` there are at most `exp(F (1 − log r))` of them. Replay makes
`Leaf.fixed` injective on the leaves, and every record is a subset of `C`. -/
theorem leaf_count_of_records {C : Finset ℕ} {L : ℕ} {F r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : (C.card : ℝ) * r ≤ F)
    (hrec : ∀ P ∈ leavesT C (Thresholds.final L), (P.fixed.card : ℝ) ≤ F) :
    ((leavesT C (Thresholds.final L)).card : ℝ) ≤ Real.exp (F * (1 - Real.log r)) := by
  set R := leavesT C (Thresholds.final L) with hR
  have hinj : Set.InjOn Leaf.fixed (R : Set Leaf) := fun _ hP _ hQ heq =>
    final_rules.replay hP hQ heq
  have hsub : R.image Leaf.fixed ⊆ C.powerset := by
    intro F' hF
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hF
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hP
    obtain ⟨hI, hsid⟩ := mem_filter.mp hI
    have hIC := mem_powerset.mp hI
    exact mem_powerset.mpr ((final_rules.path (L := L) hIC hsid).1.trans hIC)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr0 F)
  calc
    _ = ∑ _P ∈ R, r ^ F := by simp
    _ ≤ ∑ P ∈ R, r ^ P.fixed.card := by
      refine sum_le_sum fun P hP => ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (hrec P hP)
    _ = ∑ F' ∈ R.image Leaf.fixed, r ^ F'.card :=
      (sum_image (f := fun F' : Finset ℕ => r ^ F'.card) hinj).symm
    _ ≤ ∑ F' ∈ C.powerset, r ^ F'.card :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0.le _
    _ = (1 + r) ^ C.card := by
      simpa using (prod_one_add (f := fun _ : ℕ => r) C).symm
    _ ≤ Real.exp ((C.card : ℝ) * r) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp r) _
    _ ≤ Real.exp F := Real.exp_le_exp.mpr hCr
    _ = Real.exp (F * (1 - Real.log r)) * r ^ F := by
      rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
      congr 1
      ring

/-- The arithmetic of T4b in `x = m^(1/8) ≥ 2^64` and `ℓ = log x`: the log costs
`x⁷ (650 + 738 ℓ)` and `log (M + 1) ≤ 1 + 16 ℓ` stay below `3/400000000 · x⁸`. -/
theorem leaf_cost_arith {x ℓ : ℝ} (hx : (2 : ℝ) ^ 64 ≤ x) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ x / 2 ^ 64 + 63) :
    x ^ 7 * (650 + 738 * ℓ) + (1 + 16 * ℓ) < 3 / 400000000 * x ^ 8 := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hx7 : (1 : ℝ) ≤ x ^ 7 := one_le_pow₀ hx1
  have h1 : 1 + 16 * ℓ ≤ x ^ 7 * (1 + 16 * ℓ) := le_mul_of_one_le_left (by positivity) hx7
  have h2 : 651 + 754 * ℓ < 3 / 400000000 * x := by
    have h3 : (48153 : ℝ) ≤ 48153 * x / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have h4 : x ^ 7 * (651 + 754 * ℓ) < x ^ 7 * (3 / 400000000 * x) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  nlinarith

/-- T4b. For `m = √M ≥ 2^512` and a container `C` with `|C| ≤ 24 m` whose final leaves (at any
level `L`) all have records of at most `12 · 24 / m^(1/8) · m` sites, the outer cost
(`Plan.lean`'s `outerCost M`, written out), the leaf count and the tail at the rate
`3/400000000` multiply to less than `1/(M + 1)`. -/
theorem leaf_count_cost {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ 24 * Real.sqrt M) {L : ℕ}
    (hrec : ∀ P ∈ leavesT C (Thresholds.final L),
      (P.fixed.card : ℝ) ≤ 12 * 24 / Real.sqrt M ^ (1 / 8 : ℝ) * Real.sqrt M) :
    Real.exp (Real.sqrt M ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
        Real.log (Real.sqrt M))) * ((leavesT C (Thresholds.final L)).card : ℝ) *
      Real.exp (-(3 / 400000000 : ℝ) * Real.sqrt M) < 1 / ((M : ℝ) + 1) := by
  set s := Real.sqrt M with hs
  set x := s ^ (1 / 8 : ℝ) with hxdef
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hm
  have hx0 : 0 < x := Real.rpow_pos_of_pos hs0 _
  have hsx : s = x ^ 8 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hs78 : s ^ (7 / 8 : ℝ) = x ^ 7 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hx64 : (2 : ℝ) ^ 64 ≤ x := by
    by_contra h
    have h8 := pow_lt_pow_left₀ (not_le.mp h) hx0.le (by norm_num : (8 : ℕ) ≠ 0)
    rw [← hsx, ← pow_mul] at h8
    exact (not_le.mpr h8) hm
  have hlogs : Real.log s = 8 * Real.log x := by
    rw [hsx, Real.log_pow]
    norm_num
  set ℓ := Real.log x with hℓdef
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (le_trans (by norm_num) hx64)
  have hℓ : ℓ ≤ x / 2 ^ 64 + 63 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 64 by positivity)
    rw [Real.log_div hx0.ne' (by positivity), Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    push_cast at h1
    linarith
  -- The leaf count at `r = 12 / x`.
  have hr0 : (0 : ℝ) < 12 / x := by positivity
  have hr1 : 12 / x ≤ 1 := by
    rw [div_le_one hx0]
    exact le_trans (by norm_num) hx64
  have hF : 12 * 24 / x * s = 288 * x ^ 7 := by
    rw [hsx]
    field_simp
    ring
  have hcount := leaf_count_of_records (L := L) (F := 288 * x ^ 7) hr0 hr1 (by
      rw [← hF]
      calc (C.card : ℝ) * (12 / x) ≤ 24 * s * (12 / x) := mul_le_mul_of_nonneg_right hC hr0.le
        _ = 12 * 24 / x * s := by ring) (fun P hP => hF ▸ hrec P hP)
  have hlogr : Real.log (12 / x) = Real.log 12 - ℓ := Real.log_div (by norm_num) hx0.ne'
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hcount' : ((leavesT C (Thresholds.final L)).card : ℝ) ≤
      Real.exp (288 * x ^ 7 * (1 + ℓ)) := by
    refine hcount.trans (Real.exp_le_exp.mpr ?_)
    rw [hlogr]
    have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 288 * x ^ 7) hlog12
    linarith
  -- `log (M + 1) ≤ 1 + 16 log x`.
  have hM1 : Real.log ((M : ℝ) + 1) ≤ 1 + 16 * ℓ := by
    have hMs : (M : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
    have hx16 : (1 : ℝ) ≤ x ^ 16 := one_le_pow₀ (le_trans (by norm_num) hx64)
    have hle : (M : ℝ) + 1 ≤ 2 * x ^ 16 := by
      rw [hMs, hsx]
      nlinarith
    calc Real.log ((M : ℝ) + 1) ≤ Real.log (2 * x ^ 16) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + 16 * ℓ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ 1 + 16 * ℓ := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  have harith := leaf_cost_arith hx64 hℓ0 hℓ
  rw [hs78, hlogs]
  calc _ ≤ Real.exp (x ^ 7 * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * (8 * ℓ))) *
          Real.exp (288 * x ^ 7 * (1 + ℓ)) * Real.exp (-(3 / 400000000) * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount' (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (x ^ 7 * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * (8 * ℓ)) +
          288 * x ^ 7 * (1 + ℓ) + -(3 / 400000000) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (-Real.log ((M : ℝ) + 1)) := by
        refine Real.exp_lt_exp.mpr ?_
        rw [hsx]
        linarith
    _ = 1 / ((M : ℝ) + 1) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

end

end ErdosSwarm.Erdos530Marginal
