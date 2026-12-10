import FormalConjectures.ErdosProblems.«287»

/-!
# Erdős Problem 287: the gap bound `≥ 2` (Erdős 1932)

If `1 < n₁ < ⋯ < n_k` (`k ≥ 2`) and `∑ 1/nᵢ = 1`, then some gap `n_{i+1} - nᵢ` is at least `2`;
equivalently `1` is not a sum of reciprocals of `k ≥ 2` consecutive integers.

Proof (Kürschák's 2-adic argument, as for `harmonic_not_int`):
* `exists_unique_max_two_adic`: among the consecutive integers `m, …, m + k - 1` (`m ≥ 1`) there is
  one, `c`, whose 2-adic valuation is strictly larger than that of every other. If `x < c` had the
  same valuation `j`, write `x = 2^j u`, `c = 2^j w` with `u < w` odd; then `2^j (u + 1)` lies
  strictly between them and has valuation `> j`.
* `padicValRat_two_sum_Ico`: so the 2-adic valuation of `∑_{x ∈ [m, m+k)} 1/x` is `-v₂(c)`, by
  `padicValRat.lt_sum_of_lt` and `padicValRat.add_eq_of_lt`.
* For `k ≥ 2` one of `m, m + 1` is even, so `v₂(c) ≥ 1` and the sum is not `1`
  (`sum_Ico_inv_ne_one`).
* `gap_at_least_two`: if every gap were `≤ 1` then, `s` being strictly monotone, `s i = s 0 + i`.
-/

namespace ErdosSwarm.Erdos287

open Finset

/-- Two distinct positive integers with the same 2-adic valuation `j` have a multiple of `2^(j+1)`
strictly between them. -/
theorem exists_between_of_padicValNat_eq {x c : ℕ} (hx : 0 < x) (hxc : x < c)
    (h : padicValNat 2 x = padicValNat 2 c) :
    ∃ y, x < y ∧ y < c ∧ padicValNat 2 c < padicValNat 2 y := by
  set j := padicValNat 2 c with hj
  have hc : 0 < c := hx.trans hxc
  obtain ⟨u, hu⟩ : 2 ^ j ∣ x := h ▸ pow_padicValNat_dvd
  obtain ⟨w, hw⟩ : 2 ^ j ∣ c := pow_padicValNat_dvd
  have hpos : 0 < 2 ^ j := by positivity
  have huw : u < w := by
    rw [hu, hw] at hxc
    exact Nat.lt_of_mul_lt_mul_left hxc
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; omega
  -- `u` and `w` are odd
  have hvu : padicValNat 2 x = j + padicValNat 2 u := by
    rw [hu, padicValNat.mul (by positivity) hu0, padicValNat.prime_pow]
  have hvw : padicValNat 2 c = j + padicValNat 2 w := by
    rw [hw, padicValNat.mul (by positivity) hw0, padicValNat.prime_pow]
  have hu2 : ¬ 2 ∣ u := by
    intro h2
    have : 1 ≤ padicValNat 2 u := one_le_padicValNat_of_dvd hu0 h2
    omega
  have hw2 : ¬ 2 ∣ w := by
    intro h2
    have : 1 ≤ padicValNat 2 w := one_le_padicValNat_of_dvd hw0 h2
    omega
  have hu1 : u + 1 < w := by
    rcases Nat.lt_or_ge (u + 1) w with h' | h'
    · exact h'
    · exfalso
      have : w = u + 1 := by omega
      subst this
      omega
  refine ⟨2 ^ j * (u + 1), ?_, ?_, ?_⟩
  · rw [hu]; exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  · rw [hw]; exact Nat.mul_lt_mul_of_pos_left hu1 hpos
  · have h2 : 2 ∣ u + 1 := by omega
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
    have : 1 ≤ padicValNat 2 (u + 1) := one_le_padicValNat_of_dvd (by omega) h2
    omega

/-- Among `m, …, m + k - 1` (`m ≥ 1`, `k ≥ 1`) one element has strictly the largest 2-adic
valuation. -/
theorem exists_unique_max_two_adic {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ c ∈ Ico m (m + k), ∀ x ∈ Ico m (m + k), x ≠ c → padicValNat 2 x < padicValNat 2 c := by
  have hne : (Ico m (m + k)).Nonempty := ⟨m, by simp; omega⟩
  obtain ⟨c, hc, hmax⟩ := exists_max_image (Ico m (m + k)) (fun x => padicValNat 2 x) hne
  refine ⟨c, hc, fun x hx hxc => ?_⟩
  rcases (hmax x hx).lt_or_eq with h | h
  · exact h
  · exfalso
    simp only [mem_Ico] at hx hc
    rcases Nat.lt_or_gt_of_ne hxc with hlt | hlt
    · obtain ⟨y, hxy, hyc, hv⟩ := exists_between_of_padicValNat_eq (by omega) hlt h
      have := hmax y (by simp; omega)
      omega
    · obtain ⟨y, hcy, hyx, hv⟩ := exists_between_of_padicValNat_eq (by omega) hlt h.symm
      have := hmax y (by simp; omega)
      omega

/-- `1 / x` as a function positive on all of `ℕ` (shifted at `0`), so that
`padicValRat.lt_sum_of_lt` applies. -/
private def F (x : ℕ) : ℚ := if x = 0 then 1 else (x : ℚ)⁻¹

private theorem F_pos (x : ℕ) : 0 < F x := by
  unfold F; split_ifs with h
  · exact one_pos
  · exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h)

private theorem F_of_pos {x : ℕ} (hx : x ≠ 0) : F x = (x : ℚ)⁻¹ := by simp [F, hx]

private theorem padicValRat_F {x : ℕ} (hx : x ≠ 0) :
    padicValRat 2 (F x) = -(padicValNat 2 x : ℤ) := by
  rw [F_of_pos hx, padicValRat.inv, padicValRat.of_nat]

/-- The 2-adic valuation of `∑_{x ∈ [m, m+k)} 1/x` is `-v₂(c)` for the element `c` of strictly
largest valuation. -/
theorem padicValRat_two_sum_Ico {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ c ∈ Ico m (m + k), 1 ≤ padicValNat 2 c ∧
      padicValRat 2 (∑ x ∈ Ico m (m + k), (x : ℚ)⁻¹) = -(padicValNat 2 c : ℤ) := by
  obtain ⟨c, hc, hmax⟩ := exists_unique_max_two_adic hm (by omega : 1 ≤ k)
  have hc0 : c ≠ 0 := by simp at hc; omega
  refine ⟨c, hc, ?_, ?_⟩
  · -- one of `m`, `m + 1` is even
    obtain ⟨e, he, he2⟩ : ∃ e ∈ Ico m (m + k), 2 ∣ e := by
      rcases Nat.even_or_odd m with h | h
      · exact ⟨m, by simp; omega, even_iff_two_dvd.mp h⟩
      · exact ⟨m + 1, by simp; omega, by obtain ⟨r, hr⟩ := h; exact ⟨r + 1, by omega⟩⟩
    have he0 : e ≠ 0 := by simp at he; omega
    have h1 : 1 ≤ padicValNat 2 e := one_le_padicValNat_of_dvd he0 he2
    by_cases hec : e = c
    · exact hec ▸ h1
    · have := hmax e he hec; omega
  · have hsum : ∑ x ∈ Ico m (m + k), (x : ℚ)⁻¹ = ∑ x ∈ Ico m (m + k), F x :=
      sum_congr rfl fun x hx => by
        have : x ≠ 0 := by simp at hx; omega
        rw [F_of_pos this]
    rw [hsum, ← add_sum_erase _ _ hc]
    have hS : ((Ico m (m + k)).erase c).Nonempty := by
      obtain ⟨d, hd⟩ : ∃ d ∈ Ico m (m + k), d ≠ c := by
        by_cases h : c = m
        · exact ⟨m + 1, by simp; omega, by omega⟩
        · exact ⟨m, by simp; omega, fun h' => h h'.symm⟩
      exact ⟨d, mem_erase.mpr ⟨hd.2, hd.1⟩⟩
    have hlt : padicValRat 2 (F c) < padicValRat 2 (∑ x ∈ (Ico m (m + k)).erase c, F x) := by
      refine padicValRat.lt_sum_of_lt hS (fun i hi => ?_) F_pos
      obtain ⟨hic, hi'⟩ := mem_erase.mp hi
      have hi0 : i ≠ 0 := by simp at hi'; omega
      rw [padicValRat_F hc0, padicValRat_F hi0]
      have := hmax i hi' hic
      omega
    rw [padicValRat.add_eq_of_lt (add_pos (F_pos c) (sum_pos (fun i _ => F_pos i) hS)).ne'
      (F_pos c).ne' (sum_pos (fun i _ => F_pos i) hS).ne' hlt, padicValRat_F hc0]

/-- `1` is not the sum of the reciprocals of `k ≥ 2` consecutive positive integers. -/
theorem sum_Ico_inv_ne_one {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∑ x ∈ Ico m (m + k), (x : ℚ)⁻¹ ≠ 1 := by
  intro h
  obtain ⟨c, -, hc1, hv⟩ := padicValRat_two_sum_Ico hm hk
  rw [h, padicValRat.one] at hv
  omega

/-- If a strictly monotone `s : Fin k → ℕ` has all gaps `≤ 1`, it is `s i = s 0 + i`. -/
theorem eq_add_of_max_gap_lt_two {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) (hs : StrictMono s)
    (hg : Erdos287.max_gap k s < 2) (i : Fin k) : s i = s ⟨0, by omega⟩ + i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih (by omega)
    have hgap : s ⟨i + 1, hi⟩ - s ⟨i, by omega⟩ ≤ Erdos287.max_gap k s := by
      unfold Erdos287.max_gap
      exact le_sup (f := fun j : Fin (k - 1) => s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩)
        (mem_univ (⟨i, by omega⟩ : Fin (k - 1)))
    have hlt : s ⟨i, by omega⟩ < s ⟨i + 1, hi⟩ := hs (by simp [Fin.lt_def])
    simp only at h1 ⊢
    omega

/-- **Erdős #287, gap `≥ 2`** (Erdős 1932): FC `erdos_287.variants.gap_at_least_two`. -/
theorem gap_at_least_two :
    ∀ (k : ℕ) (_ : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    2 ≤ Erdos287.max_gap k s := by
  intro k hk s hs h0 hsum
  by_contra hg
  push Not at hg
  have heq := eq_add_of_max_gap_lt_two (by omega) s hs hg
  set m := s ⟨0, by omega⟩ with hm
  have hQ : ∑ x ∈ Ico m (m + k), (x : ℚ)⁻¹ = 1 := by
    have h1 : ∑ i : Fin k, 1 / (s i : ℝ) = ∑ x ∈ Ico m (m + k), 1 / (x : ℝ) := by
      calc ∑ i : Fin k, 1 / (s i : ℝ) = ∑ i : Fin k, 1 / ((m + i : ℕ) : ℝ) :=
            sum_congr rfl fun i _ => by rw [heq i]
        _ = ∑ i ∈ range k, 1 / ((m + i : ℕ) : ℝ) :=
            Fin.sum_univ_eq_sum_range (fun i => 1 / ((m + i : ℕ) : ℝ)) k
        _ = ∑ x ∈ Ico m (m + k), 1 / (x : ℝ) := by
            rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h2 : ((∑ x ∈ Ico m (m + k), (x : ℚ)⁻¹ : ℚ) : ℝ) = 1 := by
      rw [← hsum, h1]; push_cast; simp only [one_div]
    exact_mod_cast h2
  exact sum_Ico_inv_ne_one (by omega) hk hQ

end ErdosSwarm.Erdos287
