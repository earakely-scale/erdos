import ErdosSwarm.Erdos30MinLength
import ErdosSwarm.Erdos30Limsup

/-!
# Gaps between shortest Golomb rulers in Erdős Problem 30

`minLength k` is the least `N` such that `[1, N]` contains a Sidon set with `k` elements.
It increases strictly with `k`, and `h` increases at `N + 1` exactly when `N + 1` is a value of
`minLength`. The gap `minLength (k + 1) - minLength k` counts the values of `N` with `h N = k`.

Subadditivity of `h` gives `minLength (j + 1) + minLength (k + 1) ≤ minLength (j + k + 1) + 1`.
For each `c < 2`, infinitely many gaps are at least `c * k`. For each `c > 2`, infinitely many
gaps are at most `c * k`.

The gap estimates follow from `h_div_sqrt_le` and `frequently_sqrt_le_h` by summing inequalities
for consecutive gaps. They give no new bound for `h` and do not show that the gaps are close
to `2 * k` for all large `k`.
-/

namespace ErdosSwarm.Erdos30

open Filter Topology

local notation "h" => _root_.Erdos30.h

/-- `minLength` is strictly increasing. -/
theorem strictMono_minLength : StrictMono minLength := fun j k hjk => by
  by_contra hle
  have := h_mono (not_lt.1 hle)
  rw [h_minLength, h_minLength] at this
  omega

/-- `h` increases from `N` to `N + 1` if and only if `N + 1` is a value of `minLength`. -/
theorem h_succ_eq_iff (N : ℕ) : h (N + 1) = h N + 1 ↔ ∃ k, minLength k = N + 1 := by
  constructor
  · intro H
    refine ⟨h N + 1, le_antisymm (minLength_le_iff.2 H.ge) (Nat.succ_le_of_lt (not_le.1 fun hN => ?_))⟩
    have := minLength_le_iff.1 hN
    omega
  · rintro ⟨k, hk⟩
    have h1 : h (N + 1) = k := by rw [← hk, h_minLength]
    have h2 : ¬ k ≤ h N := fun hN => by
      have := minLength_le_iff.2 hN
      omega
    have := h_succ_le N
    omega

/-- Superadditivity of `minLength`, from the subadditivity of `h`. -/
theorem minLength_add_le (j k : ℕ) :
    minLength (j + 1) + minLength (k + 1) ≤ minLength (j + k + 1) + 1 := by
  have hj : 0 < minLength (j + 1) := (Nat.zero_le _).trans_lt (strictMono_minLength j.lt_succ_self)
  have hk : 0 < minLength (k + 1) := (Nat.zero_le _).trans_lt (strictMono_minLength k.lt_succ_self)
  by_contra! hlt
  have h1 := (minLength_le_iff (k := j + k + 1)
    (N := (minLength (j + 1) - 1) + (minLength (k + 1) - 1))).1 (by omega)
  have h2 := h1.trans (h_add_le _ _)
  have h3 : ¬ j + 1 ≤ h (minLength (j + 1) - 1) := fun hN => by
    have := minLength_le_iff.2 hN
    omega
  have h4 : ¬ k + 1 ≤ h (minLength (k + 1) - 1) := fun hN => by
    have := minLength_le_iff.2 hN
    omega
  omega

private theorem eventually_mul_sq_le_minLength {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    ∀ᶠ k : ℕ in atTop, b * (k : ℝ) ^ 2 ≤ minLength k := by
  have ht : Tendsto (fun N : ℕ => b * (1 + 2 * (N : ℝ) ^ (-(4⁻¹ : ℝ))) ^ 2) atTop (𝓝 b) := by
    have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4⁻¹ by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (((h1.const_mul 2).const_add 1).pow 2).const_mul b
  filter_upwards [strictMono_minLength.tendsto_atTop.eventually (ht.eventually_lt_const hb),
    strictMono_minLength.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k h1 h2
  have h3 := h_div_sqrt_le _ h2
  have hm : (0 : ℝ) < minLength k := by exact_mod_cast h2
  rw [h_minLength, div_le_iff₀ (Real.sqrt_pos.2 hm)] at h3
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg k) h3 2
  rw [mul_pow, Real.sq_sqrt hm.le] at h4
  calc b * (k : ℝ) ^ 2 ≤ b * ((1 + 2 * (minLength k : ℝ) ^ (-(4⁻¹ : ℝ))) ^ 2 * minLength k) :=
        mul_le_mul_of_nonneg_left h4 hb0
    _ = b * (1 + 2 * (minLength k : ℝ) ^ (-(4⁻¹ : ℝ))) ^ 2 * minLength k := by ring
    _ ≤ minLength k := mul_le_of_le_one_left hm.le h1.le

/-- For each `c < 2`, infinitely many gaps `minLength (k + 1) - minLength k` are at least `c * k`. -/
theorem frequently_mul_le_minLength_gap {c : ℝ} (hc : c < 2) :
    ∃ᶠ k : ℕ in atTop, c * k ≤ (minLength (k + 1) : ℝ) - minLength k := by
  obtain ⟨d, hd, hd1⟩ := exists_between (show max (c / 2) 0 < 1 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨b, hb, hb1⟩ := exists_between hd1
  have hd0 : 0 < d := (le_max_right _ _).trans_lt hd
  have hcd : c < 2 * d := by linarith [(le_max_left (c / 2) 0).trans_lt hd]
  by_contra H
  rw [not_frequently, eventually_atTop] at H
  obtain ⟨K, hK⟩ := H
  have hsum : ∀ k ≥ K, (minLength k : ℝ) ≤ minLength K + d * (k : ℝ) ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => nlinarith [sq_nonneg (K : ℝ)]
    | succ k hk ih =>
      have h1 := not_le.1 (hK k hk)
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith
  have hlarge : ∀ᶠ k : ℕ in atTop, (minLength K : ℝ) < (b - d) * (k : ℝ) ^ 2 :=
    (((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (sub_pos.2 hb)).eventually_gt_atTop _
  obtain ⟨k, h1, h2, h3⟩ := ((eventually_mul_sq_le_minLength (hd0.trans hb).le hb1).and
    (hlarge.and (eventually_ge_atTop K))).exists
  linarith [hsum k h3]

/-- For each `c > 2`, infinitely many gaps `minLength (k + 1) - minLength k` are at most `c * k`. -/
theorem frequently_minLength_gap_le_mul {c : ℝ} (hc : 2 < c) :
    ∃ᶠ k : ℕ in atTop, (minLength (k + 1) : ℝ) - minLength k ≤ c * k := by
  by_contra H
  rw [not_frequently, eventually_atTop] at H
  obtain ⟨K, hK⟩ := H
  have hsum : ∀ k ≥ K, c / 2 * ((k : ℝ) ^ 2 - k) ≤ minLength k + c / 2 * (K : ℝ) ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K), (Nat.cast_nonneg _ : (0 : ℝ) ≤ minLength K)]
    | succ k hk ih =>
      have h1 := not_le.1 (hK k hk)
      push_cast
      nlinarith
  have hsq : ∃ᶠ k : ℕ in atTop, (minLength k : ℝ) ≤ (k : ℝ) ^ 2 := by
    refine tendsto_h_atTop.frequently (frequently_sqrt_le_h.mono fun N hN => ?_)
    have h1 : (minLength (h N) : ℝ) ≤ N := Nat.cast_le.2 (minLength_le_iff.2 le_rfl)
    exact h1.trans ((Real.sqrt_le_left (Nat.cast_nonneg _)).1 hN)
  have hlarge : ∀ᶠ k : ℕ in atTop, c / 2 * (K : ℝ) ^ 2 + c / 2 + 1 ≤ (c / 2 - 1) * (k : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by linarith : 0 < c / 2 - 1)).eventually_ge_atTop _
  obtain ⟨k, h1, h2, h3⟩ := (hsq.and_eventually (hlarge.and (eventually_ge_atTop (max K 1)))).exists
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right K 1).trans h3
  have h5 := hsum k ((le_max_left K 1).trans h3)
  have h6 : 0 ≤ c / 2 * (K : ℝ) ^ 2 := by positivity
  nlinarith

end ErdosSwarm.Erdos30
