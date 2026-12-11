import ErdosSwarm.Erdos627RamseyThreshold

/-!
# Erdős #627: the 1961 triangle-free bound from an `R(3,t)` lower bound

Formal Conjectures states `erdos_627.variants.erdos_1961`: for some `c > 0` and every large `n`
there is a graph on `Fin n` with clique number `2` and `χ ≥ c √n / log n`. This module derives
that statement from the off-diagonal Ramsey lower bound `R(3,t) ≥ A t² / (log t)²` (eventually),
which stays a hypothesis here, so the result is conditional and `Results.lean` is unchanged.

* `exists_cliqueNum_two_indepNum_lt`: for `n < R(3,t)` and `t ≤ n` some graph on `Fin n` has
  clique number exactly `2` and independence number below `t` (it has an edge because `α < n`).
* `exists_cliqueNum_two_card_le_mul`: the pointwise bound `n ≤ χ · t` for that graph
  (from `n ≤ χ · α`).
* `erdos_1961_of_classicalRamsey_three`: with `D = 1 + 2/A` and `t = ⌈D √n log n⌉₊`, eventually
  `t ≤ n`, so `log t ≤ log n` and `A t² / (log t)² ≥ A D² n ≥ 2n > n`. Then
  `χ ≥ n / t ≥ √n / (2 D log n)`, which is the statement with `c = 1 / (2D)`.
-/

namespace ErdosSwarm.Erdos627

open SimpleGraph RamseyNumbers Filter

/-- Below `R(3,t)` with `t ≤ n`, some graph on `Fin n` has clique number exactly `2` and
independence number below `t`. -/
theorem exists_cliqueNum_two_indepNum_lt {n t : ℕ} (hn : n < classicalRamsey 3 t)
    (ht : t ≤ n) : ∃ G : SimpleGraph (Fin n), G.cliqueNum = 2 ∧ G.indepNum < t := by
  have h := mt (classicalRamsey_le_iff 3 t n).2 (not_le_of_gt hn)
  simp only [not_forall, not_or, not_le] at h
  obtain ⟨G, hω, hα⟩ := h
  refine ⟨G, le_antisymm (by omega) ?_, hα⟩
  by_contra h2
  have hfree : G.CliqueFree 2 := by
    by_contra h'
    exact h2 ((not_cliqueFree_iff_le_cliqueNum G 2).1 h')
  rw [cliqueFree_two] at hfree
  subst hfree
  have hind : (Finset.univ : Finset (Fin n)).card ≤ (⊥ : SimpleGraph (Fin n)).indepNum :=
    IsIndepSet.card_le_indepNum (by
      rw [Finset.coe_univ]
      exact fun _ _ _ _ _ => by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at hind
  omega

/-- The pointwise bound: below `R(3,t)` with `t ≤ n`, some graph on `Fin n` with clique number
`2` has `n ≤ χ · t`. -/
theorem exists_cliqueNum_two_card_le_mul {n t : ℕ} (hn : n < classicalRamsey 3 t)
    (ht : t ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.cliqueNum = 2 ∧ n ≤ G.chromaticNumber.toNat * t := by
  obtain ⟨G, hω, hα⟩ := exists_cliqueNum_two_indepNum_lt hn ht
  refine ⟨G, hω, ?_⟩
  have h := card_le_chromaticNumber_mul_indepNum G
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ hα.le)

/-- Erdős (1961), conditional on `R(3,t) ≥ A t² / (log t)²` eventually: for some `c > 0` and
every large `n` there is a graph on `Fin n` with clique number `2` and
`c √n / log n ≤ χ`. -/
theorem erdos_1961_of_classicalRamsey_three
    (h : ∃ A : ℝ, 0 < A ∧
      ∀ᶠ t : ℕ in atTop, A * (t : ℝ) ^ 2 / (Real.log t) ^ 2 ≤ (classicalRamsey 3 t : ℝ)) :
    type_of% @_root_.Erdos627.erdos_627.variants.erdos_1961 := by
  obtain ⟨A, hA, hR⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.1 hR
  set D : ℝ := 1 + 2 / A with hDdef
  have h2A : 0 < 2 / A := by positivity
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hAD : 2 ≤ A * D ^ 2 := by
    calc (2 : ℝ) = A * (2 / A) * 1 := by field_simp
      _ ≤ A * D * D := by gcongr; linarith
      _ = A * D ^ 2 := by ring
  refine ⟨1 / (2 * D), by positivity, ?_⟩
  have hx_top : Tendsto (fun n : ℕ => D * Real.sqrt n * Real.log n) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h3 := (h1.atTop_mul_atTop₀ h2).const_mul_atTop hD0
    simpa only [mul_assoc] using h3
  have hsmall : ∀ᶠ n : ℕ in atTop, D * Real.sqrt n * Real.log n ≤ n := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < 1 / D by positivity)
    have hlo' := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hlo', eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_eq_rpow] at hn
    have hDlog : D * Real.log n ≤ Real.sqrt n := by
      have h4 := mul_le_mul_of_nonneg_left hn hD0.le
      rwa [← mul_assoc, mul_one_div_cancel hD0.ne', one_mul] at h4
    calc D * Real.sqrt n * Real.log n = Real.sqrt n * (D * Real.log n) := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := by gcongr
      _ = n := Real.mul_self_sqrt hn0
  filter_upwards [hx_top.eventually_ge_atTop (max (T : ℝ) 2), hsmall, eventually_ge_atTop 2]
    with n hxT hxn hn2
  set x := D * Real.sqrt n * Real.log n with hx
  set t := ⌈x⌉₊ with ht
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hxT
  have hxt : x ≤ t := Nat.le_ceil x
  have htx : (t : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have htn : t ≤ n := Nat.ceil_le.2 hxn
  have hTt : T ≤ t := by
    have : (T : ℝ) ≤ t := ((le_max_left _ _).trans hxT).trans hxt
    exact_mod_cast this
  have hRt := hT t hTt
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn_lt : n < classicalRamsey 3 t := by
    have ht1 : (1 : ℝ) < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hlogtn : Real.log t ≤ Real.log n :=
      Real.log_le_log (by linarith) (by exact_mod_cast htn)
    have hx0 : 0 ≤ x := by linarith
    have hxsq : x ^ 2 = D ^ 2 * n * Real.log n ^ 2 := by
      rw [hx, mul_pow, mul_pow, hsq]
    have key : 2 * (n : ℝ) ≤ A * (t : ℝ) ^ 2 / (Real.log t) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (n : ℝ) * Real.log t ^ 2 ≤ A * D ^ 2 * n * Real.log n ^ 2 := by
            have : (2 : ℝ) * n ≤ A * D ^ 2 * n := by
              have := mul_le_mul_of_nonneg_right hAD (Nat.cast_nonneg (α := ℝ) n)
              linarith
            calc 2 * (n : ℝ) * Real.log t ^ 2 ≤ A * D ^ 2 * n * Real.log t ^ 2 := by gcongr
              _ ≤ A * D ^ 2 * n * Real.log n ^ 2 := by gcongr
        _ = A * x ^ 2 := by rw [hxsq]; ring
        _ ≤ A * (t : ℝ) ^ 2 := by gcongr
    have hlt : (n : ℝ) < classicalRamsey 3 t := by
      have hnpos : (0 : ℝ) < n := by linarith
      linarith
    exact_mod_cast hlt
  obtain ⟨G, hω, hχ⟩ := exists_cliqueNum_two_card_le_mul hn_lt htn
  refine ⟨G, hω, ?_⟩
  have hχR : (n : ℝ) ≤ G.chromaticNumber.toNat * (t : ℝ) := by exact_mod_cast hχ
  have ht2x : (t : ℝ) ≤ 2 * x := by linarith
  have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hx0 : 0 < x := by linarith
  have heq : 1 / (2 * D) * Real.sqrt n / Real.log n = n / (2 * x) := by
    have hDinv : 1 / (2 * D) * (2 * D) = 1 := by field_simp
    rw [div_eq_div_iff (by positivity) (by positivity), hx]
    linear_combination (Real.log n) * hsq + (Real.sqrt n ^ 2 * Real.log n) * hDinv
  rw [heq, div_le_iff₀ (by positivity)]
  calc (n : ℝ) ≤ G.chromaticNumber.toNat * (t : ℝ) := hχR
    _ ≤ G.chromaticNumber.toNat * (2 * x) := by gcongr

end ErdosSwarm.Erdos627
