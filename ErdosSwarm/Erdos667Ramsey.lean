import ErdosSwarm.Erdos627RamseyThreshold
import ErdosSwarm.Erdos667Monotone

/-!
# Erdős Problem 667: the lower Ramsey exponent `1/(p-1) ≤ c(p, 1)`

For `q = 1`, a graph is `(p, 1)`-locally dense exactly when it has no independent set of size `p`.
If `H = H(n; p, 1) < n`, then by maximality some `(p, 1)`-locally dense graph on `n` vertices has
no `K_{H+1}`, so its clique number is at most `H` and its independence number is below `p`. The
accepted Erdős–Szekeres bound (`ErdosSwarm.Erdos627.indepNum_ge_of_cliqueNum_le`) then forces
`n < C(H + p - 1, p - 1)`; the case `H = n` is direct. Hence, for `p ≥ 2` and `n ≥ 1`,

  `n < C(H + p - 1, p - 1) ≤ (H + p - 1)^(p - 1) ≤ (p H)^(p - 1)`   (`lt_choose_H`, `lt_pow_H`).

Taking logarithms, `log H / log n ≥ 1/(p-1) - log p / log n` for `n ≥ 2`, and the right side tends
to `1/(p-1)`, so `1/(p-1) ≤ c(p, 1)` (`ramsey_lower`). This is the lower half of FC's
`erdos_667.variants.ramsey_bounds`. With `c(p, q) ≤ 1` (`c_le_one`) it gives `c(2, 1) = 1`
(`c_two_one`). The upper half (random graphs) is not proved here.

* `H_pos`: `1 ≤ H(n; p, q)` for `n ≥ 1`.
* `lt_choose_H`: `n < C(H(n; p, 1) + p - 1, p - 1)` for `p ≥ 2`, `n ≥ 1`.
* `lt_pow_H`: `n < (p H(n; p, 1))^(p - 1)` for `p ≥ 2`, `n ≥ 1`.
* `ramsey_lower`: `1/(p-1) ≤ c(p, 1)` for `p ≥ 2`.
* `c_le_one`, `c_two_one`.
-/

namespace ErdosSwarm.Erdos667

open Filter Topology SimpleGraph _root_.Erdos667

/-- A graph with an independent set of size `p` is not `(p, 1)`-locally dense. -/
theorem not_locallyDense_of_le_indepNum {p n : ℕ} {G : SimpleGraph (Fin n)}
    (hα : p ≤ G.indepNum) : ¬ LocallyDense p 1 G := by
  classical
  intro hG
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨s, hsI, hs⟩ := Finset.exists_subset_card_eq (hα.trans_eq hI.card_eq.symm)
  have hbot : G.induce (s : Set (Fin n)) = ⊥ := by
    ext a b
    simp only [comap_adj, Function.Embedding.subtype_apply, bot_adj, iff_false]
    intro hab
    exact hI.isIndepSet (hsI a.2) (hsI b.2) (G.ne_of_adj hab) hab
  have h := hG s hs
  rw [hbot, edgeSet_bot, Set.ncard_empty] at h
  exact Nat.not_succ_le_zero 0 h

/-- `H(n; p, q) ≥ 1` once there is a vertex: every graph on `n ≥ 1` vertices contains `K₁`. -/
theorem H_pos (p q : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ H p q n := by
  classical
  unfold H
  refine Nat.le_findGreatest hn fun G _ hG => ?_
  have : IsEmpty (Fin n) := cliqueFree_one.1 hG
  exact this.elim ⟨0, hn⟩

/-- The finite Ramsey bound behind the lower exponent: for `p ≥ 2` and `n ≥ 1`,
`n < C(H(n; p, 1) + p - 1, p - 1)`. -/
theorem lt_choose_H {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    n < (H p 1 n + p - 1).choose (p - 1) := by
  classical
  set h := H p 1 n with hh
  have hle : h ≤ n := H_le p 1 n
  rcases hle.lt_or_eq with hlt | heq
  · -- `h + 1 ≤ n` fails the defining property, so some locally dense graph has no `K_{h+1}`.
    have hfail : ¬ ∀ G : SimpleGraph (Fin n), LocallyDense p 1 G → ¬ G.CliqueFree (h + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self h) (Nat.succ_le_of_lt hlt)
    push Not at hfail
    obtain ⟨G, hG, hfree⟩ := hfail
    have hω : G.cliqueNum ≤ h := by
      by_contra! hω
      exact (ErdosSwarm.Erdos627.not_cliqueFree_iff_le_cliqueNum G (h + 1)).2 hω hfree
    by_contra! hc
    have hc' : (h + (p - 1)).choose h ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin, Nat.choose_symm_add, ← Nat.add_sub_assoc (by omega)]
      exact hc
    have hα := ErdosSwarm.Erdos627.indepNum_ge_of_cliqueNum_le G hω hc'
    exact not_locallyDense_of_le_indepNum (by omega) hG
  · rw [heq]
    calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1).choose n := (Nat.choose_succ_self_right n).symm
      _ ≤ (n + p - 1).choose n := Nat.choose_le_choose n (by omega)
      _ = (n + p - 1).choose (p - 1) := by
        rw [show n + p - 1 = n + (p - 1) by omega, Nat.choose_symm_add]

/-- The polynomial form of the finite bound: for `p ≥ 2` and `n ≥ 1`,
`n < (p · H(n; p, 1))^(p - 1)`. -/
theorem lt_pow_H {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    n < (p * H p 1 n) ^ (p - 1) := by
  have h1 : 1 ≤ H p 1 n := H_pos p 1 hn
  calc n < (H p 1 n + p - 1).choose (p - 1) := lt_choose_H hp hn
    _ ≤ (H p 1 n + p - 1) ^ (p - 1) := Nat.choose_le_pow _ _
    _ ≤ (p * H p 1 n) ^ (p - 1) := by
      apply Nat.pow_le_pow_left
      have : p - 1 ≤ (p - 1) * H p 1 n := Nat.le_mul_of_pos_right _ h1
      have hmul : (p - 1) * H p 1 n + H p 1 n = p * H p 1 n := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega

/-- The logarithmic form: for `p ≥ 2` and `n ≥ 2`,
`1/(p-1) - log p / log n ≤ log H(n; p, 1) / log n`. -/
theorem ratio_ge {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) :
    1 / ((p : ℝ) - 1) - Real.log p / Real.log n ≤ Real.log (H p 1 n) / Real.log n := by
  have hH : 1 ≤ H p 1 n := H_pos p 1 (by omega)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hpow := lt_pow_H hp (by omega : 1 ≤ n)
  -- `log n ≤ (p - 1) (log p + log H)`.
  have hlog : Real.log n ≤ ((p : ℝ) - 1) * (Real.log p + Real.log (H p 1 n)) := by
    have hcast : (n : ℝ) ≤ ((p : ℝ) * (H p 1 n : ℝ)) ^ (p - 1) := by exact_mod_cast hpow.le
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hH0 : (0 : ℝ) < H p 1 n := by exact_mod_cast hH
    calc Real.log n ≤ Real.log (((p : ℝ) * (H p 1 n : ℝ)) ^ (p - 1)) :=
          Real.log_le_log hpos hcast
      _ = ((p - 1 : ℕ) : ℝ) * (Real.log p + Real.log (H p 1 n)) := by
          rw [Real.log_pow, Real.log_mul hp0.ne' hH0.ne']
      _ = ((p : ℝ) - 1) * (Real.log p + Real.log (H p 1 n)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [div_sub_div _ _ hp1.ne' hlogn.ne', div_le_div_iff₀ (mul_pos hp1 hlogn) hlogn]
  nlinarith

/-- `c(p, q) ≤ 1`, since `H(n; p, q) ≤ n`. -/
theorem c_le_one (p q : ℕ) : c p q ≤ 1 := by
  unfold c
  refine (liminf_le_liminf (Eventually.of_forall fun n => ratio_le_one p q n)
    (isBoundedUnder_of ⟨0, fun n => ratio_nonneg p q n⟩)
    (isCoboundedUnder_ge_of_le atTop (fun _ => le_rfl))).trans ?_
  rw [liminf_const]

/-- The lower half of FC's `erdos_667.variants.ramsey_bounds`, for every `p ≥ 2`:
`1/(p-1) ≤ c(p, 1)`. -/
theorem ramsey_lower {p : ℕ} (hp : 2 ≤ p) : 1 / ((p : ℝ) - 1) ≤ _root_.Erdos667.c p 1 := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((p : ℝ) - 1) - Real.log p / Real.log n) atTop
      (𝓝 (1 / ((p : ℝ) - 1))) := by
    have h0 : Tendsto (fun n : ℕ => Real.log p / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / ((p : ℝ) - 1))).sub h0
  rw [← hlim.liminf_eq]
  unfold c
  exact liminf_le_liminf ((eventually_ge_atTop 2).mono fun n hn => ratio_ge hp hn)
    hlim.isBoundedUnder_ge (isCoboundedUnder_ge_of_le atTop (fun n => ratio_le_one p 1 n))

/-- `c(2, 1) = 1`: a `(2, 1)`-locally dense graph is complete. -/
theorem c_two_one : _root_.Erdos667.c 2 1 = 1 := by
  refine le_antisymm (c_le_one 2 1) ?_
  have h := ramsey_lower (le_refl 2)
  norm_num at h
  exact h

end ErdosSwarm.Erdos667
