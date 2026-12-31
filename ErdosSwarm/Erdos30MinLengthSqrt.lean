import ErdosSwarm.Erdos30MinLength

/-!
# Erdős Problem 30: `h N ~ √N` in terms of shortest Golomb rulers

`minLength k` is the least `N` such that `[1, N]` contains a Sidon set with `k` elements. Here
`h N ~ √N` is shown to be equivalent to `minLength k ~ k ^ 2`, and `minLength k ≤ k ^ 2` is shown for
infinitely many `k`. `Erdos30MinLength.lean` has the corresponding statement for error terms.

The equivalence is only a reformulation: it gives no new bound for `h`.
-/

namespace ErdosSwarm.Erdos30

open Asymptotics Filter Topology

local notation "h" => _root_.Erdos30.h

private theorem tendsto_minLength : Tendsto minLength atTop atTop :=
  tendsto_atTop_mono (fun _ => (minLength_le_iff.1 le_rfl).trans (h_le_self _)) tendsto_id

/-- `h N ~ √N` holds if and only if `minLength k ~ k ^ 2`. -/
theorem isEquivalent_h_sqrt_iff_minLength :
    ((fun N : ℕ => (h N : ℝ)) ~[atTop] fun N : ℕ => Real.sqrt N) ↔
      (fun k : ℕ => (minLength k : ℝ)) ~[atTop] fun k : ℕ => (k : ℝ) ^ 2 := by
  constructor
  · intro H
    have H1 := (H.comp_tendsto tendsto_minLength).symm
    refine ((H1.mul H1).congr_left ?_).congr_right ?_
    · exact .of_forall fun k => Real.mul_self_sqrt (Nat.cast_nonneg _)
    · exact .of_forall fun k => by simp [h_minLength, sq]
  · intro H
    have h1 : Tendsto (fun k : ℕ => (minLength k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 1) :=
      (isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun k hk => by positivity)).1 H
    have h2 : Tendsto (fun k : ℕ => (minLength (k + 1) : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 1) := by
      have h3 : Tendsto (fun k : ℕ => (1 + 1 / (k : ℝ)) ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.pow 2
      have h4 := (h1.comp (tendsto_add_atTop_nat 1)).mul h3
      rw [one_mul] at h4
      refine h4.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
      have : (0 : ℝ) < k := Nat.cast_pos.2 hk
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      field_simp
    -- `minLength (h N) ≤ N ≤ minLength (h N + 1)`
    have h5 : Tendsto (fun N : ℕ => (N : ℝ) / (h N : ℝ) ^ 2) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h1.comp tendsto_h_atTop)
        (h2.comp tendsto_h_atTop) (fun N => ?_) fun N => ?_
      · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (minLength_le_iff.2 le_rfl)) (sq_nonneg _)
      · refine div_le_div_of_nonneg_right (Nat.cast_le.2 (not_lt.1 fun hN => ?_)) (sq_nonneg _)
        exact absurd (minLength_le_iff.1 hN.le) (by omega)
    refine IsEquivalent.symm ((isEquivalent_iff_tendsto_one
      ((tendsto_h_atTop.eventually_gt_atTop 0).mono fun N hN => ?_)).2 ?_)
    · exact (Nat.cast_pos.2 hN).ne'
    · refine (Real.sqrt_one ▸ h5.sqrt).congr fun N => ?_
      rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), Pi.div_apply]

/-- For infinitely many `k`, `[1, k ^ 2]` contains a Sidon set with `k` elements. -/
theorem frequently_minLength_le_sq : ∃ᶠ k : ℕ in atTop, minLength k ≤ k ^ 2 := by
  refine tendsto_h_atTop.frequently (frequently_sqrt_le_h.mono fun N hN => ?_)
  refine (minLength_le_iff.2 le_rfl).trans ?_
  exact_mod_cast (Real.sqrt_le_left (Nat.cast_nonneg _)).1 hN

end ErdosSwarm.Erdos30
